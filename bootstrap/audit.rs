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

use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::time::Instant;

const ARTIFACT_LIMIT: usize = 16 * 1024 * 1024;

fn compare(subject: &str, expected: &[u8], actual: &[u8]) -> Result<(), String> {
    if expected == actual {
        return Ok(());
    }
    let first = expected
        .iter()
        .zip(actual)
        .position(|(left, right)| left != right)
        .unwrap_or_else(|| expected.len().min(actual.len()));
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

fn check_binding(
    program: &[source::Function],
    input: &[u8],
    rust: &[u8],
    nodes: &[u8],
) -> Result<(), String> {
    let (canonical_rust, canonical_nodes) = source::render(program, input, ARTIFACT_LIMIT)?;
    compare("source -> program.nodes", &canonical_nodes, nodes)?;
    compare("source -> program.rs", &canonical_rust, rust)
}

fn audit(input: &[u8], rust: &[u8], nodes: &[u8]) -> Result<replay::Run, String> {
    let program = source::parse(input)?;
    check_binding(&program, input, rust, nodes)?;
    let run = replay::replay(&program, input, replay::TICK_LIMIT)?;
    for (name, canonical) in [("program.rs", rust), ("program.nodes", nodes)] {
        let actual = run
            .files
            .get(name)
            .ok_or_else(|| format!("replay did not save {name}"))?;
        compare(&format!("replay -> {name}"), canonical, actual)?;
    }
    Ok(run)
}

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

fn main() {
    if let Err(error) = run() {
        eprintln!("audit: {error}");
        std::process::exit(1);
    }
}
