#![forbid(unsafe_code)]

#[path = "audit/business.rs"]
mod business;
#[path = "audit/k5.rs"]
mod k5;
#[path = "audit/machine.rs"]
mod machine;
#[path = "audit/replay.rs"]
mod replay;
#[path = "audit/source.rs"]
mod source;

#[cfg(test)]
#[path = "audit/tests.rs"]
mod tests;
#[cfg(test)]
#[path = "audit/meter.rs"]
mod meter;

use omega64lang_core::audit_rules::first_difference;
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::time::Instant;

const ARTIFACT_LIMIT: usize = 16 * 1024 * 1024;

// verus-boundary 5e46859bc0fa22f288456231cb20ff097207a75167ac67e5a4ac784eec1aa813 从文件起始坐标调用首差诊断。
fn compare(subject: &str, expected: &[u8], actual: &[u8]) -> Result<(), String> {
    compare_at(subject, expected, actual, 1, 0)
}

// verus-boundary 762dd577050e799dc97bb8daadb2e6378810863384bdfb08cdbdff8868b35273 调用经 Verus 核验的字节首差判据并格式化完整文件坐标和十六进制或 EOF 诊断。
fn compare_at(
    subject: &str,
    expected: &[u8],
    actual: &[u8],
    start_line: usize,
    offset: usize,
) -> Result<(), String> {
    let Some(first) = first_difference(expected, actual) else {
        return Ok(());
    };
    let line = start_line
        + expected[..first]
            .iter()
            .filter(|&&byte| byte == b'\n')
            .count();
    Err(byte_mismatch(
        subject,
        line,
        offset + first,
        expected.get(first).copied(),
        actual.get(first).copied()
    ))
}

// verus-boundary a2e16cbbb68fed14b4c8090f08dd4a1e3111c6565f1be0c9f6e8c4cf07846dc2 格式化已定位的行号、字节和 EOF 诊断。
fn byte_mismatch(
    subject: &str,
    line: usize,
    offset: usize,
    expected: Option<u8>,
    actual: Option<u8>
) -> String {
    let byte = |value: Option<u8>| {
        value.map_or_else(|| "EOF".into(), |value| format!("0x{value:02x}"))
    };
    let expected = byte(expected);
    let actual = byte(actual);
    format!("{subject}: line {line}, byte {offset}: expected {expected}, got {actual}")
}

// verus-boundary 4d1b229e4bd5273b408ac59b2a5ec6f28a57b18a1cf14d3e689536d60b1612ec 拒绝 v1 前导行，要求非空前缀及独立标记行。将原始源码重新编码的节点和标记起始的用户区与候选逐字节比较。运行时前缀由 audit 中的独立重放全量比对。
fn check_binding(
    program: &[source::Function],
    input: &[u8],
    rust: &[u8],
    nodes: &[u8],
) -> Result<(), String> {
    if rust.starts_with(b"use omega_host::H;\n") {
        return Err("program.rs: legacy v1 prologue".into());
    }
    let marker = source::USER_FUNCTIONS.as_bytes();
    let user_start = rust
        .windows(marker.len())
        .enumerate()
        .find(|&(at, line)| at > 0 && rust[at - 1] == b'\n' && line == marker)
        .map(|(at, _)| at)
        .ok_or("program.rs: missing runtime prefix or standalone user function marker")?;
    let (canonical_rust, canonical_nodes) = source::render(program, input, ARTIFACT_LIMIT)?;
    compare("source -> program.nodes", &canonical_nodes, nodes)?;
    compare(
        "source -> program.rs user functions",
        &canonical_rust,
        &rust[user_start..],
    )
}

// verus-boundary dff59775498748a7780ded8a24a285a2f00c956f2bba4cee17ef09a47f681f6d 从原始 S 解析并以 mode=3 独立重放。按重放所存的字节核对整个 program.rs（含运行时前缀）和 program.nodes。分段闭合结果和错误由重放返回。
fn audit(input: &[u8], rust: &[u8], nodes: &[u8]) -> Result<replay::Run, String> {
    let program = source::parse(input)?;
    check_binding(&program, input, rust, nodes)?;
    let run = replay::replay(&program, input, replay::TICK_LIMIT)?;
    for (name, actual) in [("program.rs", rust), ("program.nodes", nodes)] {
        let replayed = run
            .files
            .get(name)
            .ok_or_else(|| format!("replay did not save {name}"))?;
        compare(&format!("replay -> {name}"), replayed, actual)?;
    }
    Ok(run)
}

// verus-boundary 23e8d996249aa0e19ef9bc693e80644cfd9a4385c91d50cd4dfaf74676f9beed 从操作系统路径读取原始字节，最多读取上限加一字节，超限或打开、读取失败时返回路径和错误。
fn read(path: &Path, limit: usize) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|file| file.take(limit as u64 + 1).read_to_end(&mut bytes))
        .map_err(|error| format!("{}: {error}", path.display()))?;
    if bytes.len() > limit {
        return Err(format!("{}: exceeds {limit} bytes", path.display()));
    }
    Ok(bytes)
}

// verus-boundary 3d9a9de8b70eefad608ca1dd242953fd2b4320d59e5f3d02f743312d4c9224ef 读取有界自举输入和产物，调用重放并报告统计和单调时钟耗时。
fn run_self(input: &Path, dir: &Path) -> Result<(), String> {
    let started = Instant::now();
    let input = read(input, source::SOURCE_LIMIT)?;
    let rust = read(&dir.join("program.rs"), ARTIFACT_LIMIT)?;
    let nodes = read(&dir.join("program.nodes"), ARTIFACT_LIMIT)?;
    let result = audit(&input, &rust, &nodes)?;
    let stats = result.stats;
    let k5 = result.k5;
    println!(
        "self audit OK: {} source bytes, {} Rust bytes, {} node bytes",
        input.len(),
        rust.len(),
        nodes.len()
    );
    println!(
        "replay: {} instructions, {} ticks, peak {} call frames, peak {} words/frame, peak {} combined words, peak {} live buffer cells, {} charged cells, {} buffers",
        stats.instructions, stats.ticks, stats.peak_calls, stats.peak_stack, stats.peak_combined, stats.peak_cells, stats.charged_cells, stats.buffers
    );
    println!(
        "closure: {} checked rows, {} segments, peak {} rows/segment, {} in-segment references, {} invalid raw calls, {} scalar rows in {} segments, {} frozen K5 rows in {} segments; closure checks {:?}, total {:?}",
        k5.rows, k5.segments, k5.peak_rows, k5.edges, k5.raw_invalid,
        k5.scalar_rows, k5.scalar_segments, k5.rows - k5.scalar_rows, k5.segments - k5.scalar_segments,
        k5.elapsed, started.elapsed()
    );
    Ok(())
}

// verus-boundary 7195084cf59f1af3622b889c28ba3613b09ec75061aca5b842b184f05a7c0fd6 读取四份有界文件，将字节传给独立业务审计并报告成功。
fn run_business(source: &Path, goal: &Path, rust: &Path, trusted: &Path) -> Result<(), String> {
    let source = read(source, source::SOURCE_LIMIT)?;
    let goal = read(goal, source::SOURCE_LIMIT)?;
    let rust = read(rust, ARTIFACT_LIMIT)?;
    let trusted = read(trusted, ARTIFACT_LIMIT)
        .map_err(|_| "reference program is unreadable or exceeds 16 MiB")?;
    let prefix = business::check_business(&source, &goal, &rust, &trusted)?;
    business::audit_runtime(prefix)?;
    println!("business structural audit and K5 goal check OK. All 33 word operations bound to Verus source. External print excluded.");
    Ok(())
}

// verus-boundary eafbf593208d4e720e2fc3ac5aef142cf794ca387c309efc02b5dd3cb66fbb9e 从 OS 取得路径参数并分派自举或闭合业务审计。
fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().collect();
    match args.as_slice() {
        [_, mode, source, goal, rust, trusted] if mode == "--business" => run_business(
            Path::new(source),
            Path::new(goal),
            Path::new(rust),
            Path::new(trusted),
        ),
        [_, input, expected_dir] if input != "--business" => {
            run_self(Path::new(input), Path::new(expected_dir))
        }
        _ => Err("usage: audit COMPILER.o64 EXPECTED_DIR | audit --business SOURCE GOAL PROGRAM.rs TRUSTED_PROGRAM.rs".into()),
    }
}

// verus-boundary 11db8e8cc19045a83fe18a285a857e4edacce934292e7955a571ca7ee152ae03 将运行错误写入标准错误并以状态 1 退出，成功时正常返回进程。
fn main() {
    if let Err(error) = run() {
        eprintln!("audit: {error}");
        std::process::exit(1);
    }
}
