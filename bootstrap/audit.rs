#![forbid(unsafe_code)]

#[path = "audit/k5.rs"]
mod k5;
#[path = "audit/replay.rs"]
mod replay;
#[path = "audit/source.rs"]
mod source;

#[cfg(test)]
#[path = "audit/tests.rs"]
mod tests;

use omega64lang_core::audit_rules::first_difference;
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::time::Instant;

const ARTIFACT_LIMIT: usize = 16 * 1024 * 1024;

// verus-boundary e03f93b0c70019074650d589d7dd11c0f8aace9cc93fc81e99f610fd6059d42b 调用经 Verus 核验的首差规则，将差异转换为一基行号、零基字节偏移和十六进制或 EOF 诊断。
fn compare(subject: &str, expected: &[u8], actual: &[u8]) -> Result<(), String> {
    let Some(first) = first_difference(expected, actual) else {
        return Ok(());
    };
    let line = 1 + expected[..first]
        .iter()
        .filter(|&&byte| byte == b'\n')
        .count();
    let expected_byte = expected
        .get(first)
        .map_or_else(|| "EOF".into(), |byte| format!("0x{byte:02x}"));
    let actual_byte = actual
        .get(first)
        .map_or_else(|| "EOF".into(), |byte| format!("0x{byte:02x}"));
    Err(format!(
        "{subject}: line {line}, byte {first}: expected {expected_byte}, got {actual_byte}"
    ))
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

// verus-boundary dff59775498748a7780ded8a24a285a2f00c956f2bba4cee17ef09a47f681f6d 从原始 S 解析并以 mode=3 独立重放。按重放所存的字节核对整个 program.rs（含运行时前缀）和 program.nodes。K5 核验段内字关系，前缀生成和缓冲区语义由 Rust 重放承担。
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

// verus-boundary de018d12614596dd2659148ba8eda285ca62b32ec7ae2908bfe73ad8e3d3dc2c 从进程读取两个 OS 路径参数，按 512 KiB 源码和每个 16 MiB 产物的上限读取固定文件名，委托审计后向标准输出写统计和单调时钟耗时。
fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().collect();
    let [_, input, expected_dir] = args.as_slice() else {
        return Err("usage: audit COMPILER.o64 EXPECTED_DIR".into());
    };
    let started = Instant::now();
    let input = read(Path::new(input), source::SOURCE_LIMIT)?;
    let dir = Path::new(expected_dir);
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
        "replay: {} instructions, {} ticks, peak {} call frames, peak {} words/frame, peak {} live buffer cells, {} charged cells, {} buffers",
        stats.instructions, stats.ticks, stats.peak_calls, stats.peak_stack, stats.peak_cells, stats.charged_cells, stats.buffers
    );
    println!(
        "K5: {} checked rows, {} segments, peak {} rows/segment, {} in-segment references, {} invalid raw calls; check_closed {:?}, total {:?}",
        k5.rows, k5.segments, k5.peak_rows, k5.edges, k5.raw_invalid, k5.elapsed, started.elapsed()
    );
    Ok(())
}

// verus-boundary 11db8e8cc19045a83fe18a285a857e4edacce934292e7955a571ca7ee152ae03 将运行错误写入标准错误并以状态 1 退出，成功时正常返回进程。
fn main() {
    if let Err(error) = run() {
        eprintln!("audit: {error}");
        std::process::exit(1);
    }
}
