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
use omega64lang_core::procedure::ARTIFACT_LIMIT;
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::time::Instant;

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

// verus-boundary c02f33ca88984c528d4bff529926c6fd6b26673b71e23eea5440e983a0ae8e74 定位非空运行时前缀后的独立标记行，拒绝旧版前导行。
fn user_offset(rust: &[u8]) -> Result<usize, String> {
    if rust.starts_with(b"use omega_host::H;\n") {
        return Err("program.rs: legacy v1 prologue".into());
    }
    let marker = omega64lang_core::procedure_render::USER_FUNCTIONS;
    rust.windows(marker.len())
        .enumerate()
        .find(|&(at, line)| at > 0 && rust[at - 1] == b'\n' && line == marker)
        .map(|(at, _)| at)
        .ok_or_else(|| "program.rs: missing runtime prefix or standalone user function marker".into())
}

#[cfg(test)]
fn check_binding(program: &[source::Function], input: &[u8], rust: &[u8], nodes: &[u8])
    -> Result<(), String>
{
    let user = &rust[user_offset(rust)?..];
    omega64lang_core::procedure_render::check(program, input, ARTIFACT_LIMIT, user, nodes)
        .map_err(|e| binding_error(e, user, nodes))
}

// verus-boundary 6cdd8df1e42855e6690e4076a0743e13ca294e078783dee54b81a59213c9ccab 将已拒绝的节点、用户区或编码失败转为首差和源位置。错误路径不能改判为成功。
fn binding_error(error: omega64lang_core::procedure_render::BindingFault, user: &[u8], nodes: &[u8])
    -> String
{
    use omega64lang_core::procedure_render::{BindingFault, RenderFault};
    match error {
        BindingFault::Nodes(expected) => compare("source -> program.nodes", &expected, nodes)
            .err().unwrap_or_else(|| "node binding rejected".into()),
        BindingFault::Rust(expected) => compare("source -> program.rs user functions", &expected, user)
            .err().unwrap_or_else(|| "user function binding rejected".into()),
        BindingFault::Render(e) => match e {
            RenderFault::Empty => "empty program".into(),
            RenderFault::ArtifactLimit => "canonical output exceeds artifact size limit".into(),
            RenderFault::RustLimit => "canonical Rust exceeds artifact size limit".into(),
            RenderFault::Text(pos) => format!("source byte {pos}: invalid text range"),
            RenderFault::Frame(pos, kind) => {
                let name = match kind {
                    source::Kind::Else(_) => "if",
                    source::Kind::Break(_) => "loop",
                    _ => "control",
                };
                format!("source byte {pos}: missing {name} frame")
            }
        },
    }
}

// A stopped model returns a fault. Generated code prints the diagnostic
// at the first fault and exits. Only erase complete, single annotations.
// verus-boundary 1ca75fa66ee862269e4cc76377bcf0484a46300a6051afff3dcf60aeee7a15eb 主机按单条注解、首错与两处同目标容量调用的固定语句投影运行时文字。
fn project_methods(
    body: &str, diagnostics: &[(&str, &str)], counts: (usize, usize, usize), shrink_targets: &[&str],
) -> Result<String, String> {
    use omega64lang_core::audit_rules::single_annotation;
    use std::fmt::Write;
    let invalid = "invalid runtime proof projection";
    let mut out = String::with_capacity(body.len());
    let (mut contracts, mut proofs, mut returns) = (0, 0, 0);
    let mut stops = diagnostics.iter();
    let mut shrink = shrink_targets.iter();
    for line in body.lines() {
        if let Some(attr) = line.strip_prefix('#') {
            if !attr.starts_with("[cfg_attr(verus_keep_ghost, verus_spec(")
                || !single_annotation(attr.as_bytes(), b'[', b']') {
                return Err(invalid.into());
            }
            contracts += 1;
        } else if let Some(block) = line.strip_prefix("proof! ") {
            if !single_annotation(block.as_bytes(), b'{', b'}') {
                return Err(invalid.into());
            }
            proofs += 1;
        } else if line == "if self.fault!=0 {return 0;}" || line == "if self.fault!=0 {break;}" {
            returns += 1;
        } else if line.starts_with("let a=s0;#[cfg(") {
            // Verus checks the index. The standard library preserves the elements
            // on return. Require both branches to name the same vector and index.
            let field = shrink.next().ok_or(invalid)?;
            let place = format!("self.{field}[a as usize]");
            let call = format!("{place}.shrink_to_fit();");
            if line != format!("let a=s0;#[cfg(verus_keep_ghost)] {{let _b=&{place};}} #[cfg(not(verus_keep_ghost))] {call}") {
                return Err(invalid.into());
            }
            writeln!(out, "let a=s0;{call}").map_err(|_| invalid)?;
        } else if line.starts_with("{self.fault=") {
            let &(stop, message) = stops.next().ok_or(invalid)?;
            if line != stop { return Err(invalid.into()); }
            out.push_str("eprintln!(\"{}\",String::from_utf8_lossy(&[");
            for b in message.bytes() {
                write!(out, "{b},").map_err(|_| invalid)?;
            }
            out.push_str("]));\nstd::process::exit(1);\n");
        } else {
            if line.contains("self.fault") || line.contains("#[") || line.contains("proof!") {
                return Err(invalid.into());
            }
            out.push_str(line);
            out.push('\n');
        }
    }
    if (contracts, proofs, returns) != counts || stops.next().is_some()
        || shrink.next().is_some() || out.is_empty() {
        return Err(invalid.into());
    }
    Ok(out)
}

// verus-boundary 32de2e8b5e70141ff77f359717a578acb02d2e2635b06aa0e05da81f2565449a 主机按顺序逐行映射文件名转换、文件数、重名判定和入队，核对保存方法的可见性位置。
fn project_save(body: &str) -> Result<String, String> {
    let invalid = "invalid save method projection";
    // Only the model needs visibility from the parent module.
    if body.matches("\npub(super)\nfn save_file(").count() != 1 {
        return Err(invalid.into());
    }
    let methods = project_methods(body, &[
        ("{self.fault=9;return 0;}", "invalid output name"),
        ("{self.fault=9;return 0;}", "invalid output name"),
        ("{self.fault=10;return 0;}", "output exceeds limit"),
        ("{self.fault=13;return 0;}", "output exceeds 48 MiB"),
        ("{self.fault=11;return 0;}", "duplicate output"),
    ], (3, 19, 2), &[])?;
    let calls = [
        ("self.prepare_name(s0);", "let a=s0;self.name=self.heap[a as usize].iter().map(|&v|char::from(v as u8)).collect();\n"),
        ("pub(super)", ""),
        ("let s0=self.count();", "let s0=self.files.len() as u64;\n"),
        ("let s0=self.has_key();", "let s0=u64::from(self.files.contains_key(&self.name));\n"),
        ("self.enqueue();", "self.files.insert(self.name.clone(),std::mem::take(&mut self.pending));\n"),
    ];
    project_host_calls(&methods, &calls)
}

// Each modeled operation must occupy one whole line and occur once, in order.
// verus-boundary edff9aa41422116b52ded617716c9cb102396eb2be0bf059fc1d3b9809c5fd2f 宿主按已知次序将完整的输入或保存语句转换为标准库调用，核对各出现一次。
fn project_host_calls(methods: &str, calls: &[(&str, &str)]) -> Result<String, String> {
    let invalid = "invalid runtime host call projection";
    let mut out = String::with_capacity(methods.len());
    let mut next = 0;
    for line in methods.lines() {
        if let Some(i) = calls.iter().position(|&(model, _)| line.contains(model)) {
            if i != next || line != calls[i].0 { return Err(invalid.into()); }
            out.push_str(calls[i].1);
            next += 1;
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    if next != calls.len() { return Err(invalid.into()); }
    Ok(out)
}

// File access and UTF-8 decoding are host operations. The model consumes
// their status and bytes and records the request for cleanup on failure.
// verus-boundary 1fe5a0f64cb806c13de4262d1364eadaf1eeea2d8f54bab414e25f362b206392 宿主按输入模型投影限长读取、解码结果、清理请求、报错退出与字节扩展，实际库和文件系统效果为外部前提。
fn project_input(src: &str) -> Result<(String, String), String> {
    let invalid = "invalid input method projection";
    let (_, block) = src.split_once("\n// Begin input methods\n").ok_or(invalid)?;
    let (body, after) = block.split_once("// End input methods\n").ok_or(invalid)?;
    if !body.ends_with("\ns0}\n") || after.contains("// Begin input methods") {
        return Err(invalid.into());
    }
    for call in ["let s0=self.io_check(s0,failed,cleanup,);", "let s0=self.charge(s0,);"] {
        if !body.contains(&format!("\n{call}\nif self.fault!=0 {{return 0;}}\n")) {
            return Err(invalid.into());
        }
    }
    let methods = project_host_calls(body, &[
        ("fn io_check(&mut self,mut r0:u64,failed:bool,cleanup:&mut bool,)->u64{",
         "fn io_check(&mut self,mut r0:u64,)->u64{\n"),
        ("let s0=if failed {1u64}else{0u64};", "let s0=u64::from(self.io.is_err());\n"),
        ("*cleanup=true;", "drop(std::fs::remove_dir_all(&self.stage).or_else(|_|std::fs::remove_dir(&self.stage)));\n"),
        ("{self.fault=15;return 0;}", "eprintln!(\"{}\",self.io.as_ref().unwrap_err());\nstd::process::exit(1);\n"),
        ("fn read_into(&mut self,mut r0:u64,mut r1:u64,failed:bool,bytes:&[u8],cleanup:&mut bool,)->u64{",
         "fn read_into(&mut self,mut r0:u64,mut r1:u64,)->u64{\n"),
        ("let mut input:&[u8]=&[];", "self.input.clear();\n"),
        ("let a=s0;let b=s1;input=bytes;",
         "let a=s0;let b=s1;self.io=std::fs::File::open(&self.args[a as usize]).and_then(|f|f.take(b).read_to_string(&mut self.input)).map(drop);\n"),
        ("let s0=self.io_check(s0,failed,cleanup,);", "let s0=self.io_check(s0,);\n"),
        ("let s1=input.len() as u64;", "let s1=self.input.len() as u64;\n"),
        ("let s0=input.len() as u64;", "let s0=self.input.len() as u64;\n"),
        ("let s0=self.charge(s0,);", "let s0=self.charge(s0,);\n"),
        ("let a=s0;crate::buffer_rules::append_bytes(&mut self.heap[a as usize],input);",
         "let a=s0;self.heap[a as usize].extend(self.input.bytes().map(u64::from));\n"),
    ])?;
    let mut io = project_methods(&methods, &[
        ("{self.fault=16;return 0;}", "input exceeds 512 KiB"),
    ], (2, 1, 2), &[])?;
    let read = io.split_off(io.find("\nfn read_into(").ok_or(invalid)? + 1);
    Ok((io, read))
}

// verus-boundary 413abc8129cf192098ab3b42f6e847e093a6e7fb11f8f093a9cd50e9f0bd3c6d 主机按已证循环的同一目标和字节序恢复标准库文本复制，投影分派、表调用和首错原文。
fn runtime_methods() -> Result<[String; 14], String> {
    let invalid = "missing runtime proof boundary";
    let numeric = include_str!("../crates/omega64lang-core/src/procedure_render/binary.rs");
    let (_, body) = numeric.rsplit_once("\nimpl H {\n").ok_or(invalid)?;
    // Remove only the impl brace. Keep the final return and brace of op.
    let body = body.strip_suffix("}\n").ok_or(invalid)?;
    if !body.ends_with("\nlet s0=0u64;\ns0}\n") { return Err(invalid.into()); }
    // With table == 0 the load is unreachable. Keep the exact call in the
    // generated text and require the proof of unreachability at that call.
    let load = concat!(
        "\n#[cfg(verus_keep_ghost)] let s0={proof!{assert(false);}0u64};",
        "#[cfg(not(verus_keep_ghost))] let s0=self.read_into(s0,s1,);\n",
    );
    let (before, after) = body.split_once(load).ok_or(invalid)?;
    // Verus checks the bytes up to the first fault. On complete packing,
    // the generated program decodes them, writes the diagnostic and exits.
    let (through_pack, end) = after.split_once("\n{self.fault=23;return 0;}\n").ok_or(invalid)?;
    let diagnostic = concat!(
        "let s0=u64::from(std::str::from_utf8(&self.pending).is_ok());\n",
        "if s0!=0{\n",
        "eprintln!(\"{}\",String::from_utf8_lossy(&self.pending));\n",
        "}else{\n",
        "eprintln!(\"{}\",String::from_utf8_lossy(&[105,110,118,97,108,105,100,32,116,101,120,116,]));\n",
        "}\nstd::process::exit(1);\n",
    );
    let dispatch = format!("{before}\nlet s0=self.read_into(s0,s1,);\n{through_pack}\n{diagnostic}{end}");
    let mut stack = project_methods(&dispatch, &[
        ("{self.fault=1;return 0;}", "step limit"),
        ("{self.fault=2;return 0;}", "stack limit"),
        ("{self.fault=3;return 0;}", "stack underflow"),
        ("{self.fault=4;return 0;}", "division by zero"),
        ("{self.fault=7;return 0;}", "buffer limit"),
        ("{self.fault=8;return 0;}", "invalid buffer"),
        ("{self.fault=9;return 0;}", "invalid offset"),
        ("{self.fault=11;return 0;}", "byte stream requires a byte destination"),
        ("{self.fault=12;return 0;}", "invalid range"),
        ("{self.fault=14;return 0;}", "unknown operation"),
    ], (8, 13, 40), &[])?;
    let mut binary = stack.split_off(stack.find("\nfn binary(").ok_or(invalid)? + 1);
    let mut fresh = binary.split_off(binary.find("\nfn fresh(").ok_or(invalid)? + 1);
    let mut handle = fresh.split_off(fresh.find("\nfn handle(").ok_or(invalid)? + 1);
    let text = fresh.split_off(fresh.find("\nfn text(").ok_or(invalid)? + 1);
    // The proved loop widens each byte in order. The generated method
    // relies on the standard iterator and Vec::extend for this same copy.
    let copy = "\nlet a=s0;crate::buffer_rules::append_bytes(&mut self.heap[a as usize],l);\n";
    let (before_copy, after_copy) = text.split_once(copy).ok_or(invalid)?;
    if after_copy.contains("crate::buffer_rules::append_bytes") { return Err(invalid.into()); }
    let text = format!("{before_copy}\nlet a=s0;self.heap[a as usize].extend(l.iter().copied().map(u64::from));\n{after_copy}");
    let arm = handle.split_off(handle.find("\nfn op(").ok_or(invalid)? + 1);

    let buffers = include_str!("../crates/omega64lang-core/src/procedure_render/buffers.rs");
    let (io, read) = project_input(buffers)?;
    let (_, body) = buffers.rsplit_once("\nimpl H {\n").ok_or(invalid)?;
    let body = body.strip_suffix("}\n").ok_or(invalid)?;
    let mut cells = project_methods(body, &[
        ("{self.fault=5;return 0;}", "invalid byte"),
        ("{self.fault=6;return 0;}", "memory limit"),
        ("{self.fault=5;return 0;}", "invalid byte"),
        ("{self.fault=10;return 0;}", "invalid cut"),
        ("{self.fault=5;return 0;}", "invalid byte"),
    ], (23, 17, 5), &["bytes", "heap"])?;
    let mut charge = cells.split_off(cells.find("\nfn charge(").ok_or(invalid)? + 1);
    let mut append = charge.split_off(charge.find("\nfn append(").ok_or(invalid)? + 1);
    let mut formatting = append.split_off(append.find("\nfn cut_data(").ok_or(invalid)? + 1);
    let packing = formatting.split_off(formatting.find("\nfn pack(").ok_or(invalid)? + 1);

    let saving = include_str!("../crates/omega64lang-core/src/procedure_render/save.rs");
    let (_, body) = saving.rsplit_once("\nimpl H {\n").ok_or(invalid)?;
    let save = project_save(body.strip_suffix("}\n").ok_or(invalid)?)?;
    Ok([stack, charge, fresh, text, io, read, handle, cells, append, formatting, packing, save, binary, arm])
}

// Recognize the generator's standalone boundary lines, not arbitrary Rust.
// verus-boundary 9c586c6ad82e7a105ad8e43ecc6a68ea082fc5a664285ab49e28ed6296ddc4b3 主机比较数值前缀和运行时各段，文本、输入错误与读入核对到 handle，分派核对到 publish 声明。
fn check_runtime(prefix: &[u8]) -> Result<(), String> {
    // The bootstrap shares the numeric methods up to the business-only row wrapper.
    let proved = omega64lang_core::business_runtime::proved_prefix()?;
    let end = proved.find("\nfn m_row(").ok_or("missing numeric runtime boundary")? + 1;
    compare("program.rs numeric", &proved.as_bytes()[..end], &prefix[..end.min(prefix.len())])?;

    let invalid = |offset| format!("program.rs: byte {offset}: missing or ambiguous runtime method boundaries");
    let labels: [&[u8]; 19] = [
        b"impl H{\n", b"fn tick(", b"fn p(", b"fn take(", b"fn charge(",
        b"fn fresh(", b"fn text(", b"fn io_check(", b"fn read_into(", b"fn handle(", b"fn stream_slot(", b"fn append(", b"fn cut_data(",
        b"fn pack(", b"fn filename(", b"fn save_file(", b"fn binary(", b"fn op(", b"fn publish(",
    ];
    // With a missing publish, diagnose a truncated op at EOF before rejecting the boundary.
    let mut positions = [(0, prefix.len()); 19];
    let mut next = 0;
    let mut offset = 0;
    for (row, line) in prefix.split_inclusive(|&b| b == b'\n').enumerate() {
        if let Some(i) = labels.iter().position(|label| line.starts_with(label)) {
            if i != next { return Err(invalid(offset)); }
            positions[i] = (row + 1, offset);
            next += 1;
        }
        offset += line.len();
    }
    if next < labels.len() - 1 { return Err(invalid(offset)); }
    let [stack, fee, allocation, literal, status, input, lookup, cells, copying, formatting, packing, save, binary, arm] = runtime_methods()?;
    let [owner, tick, _, _, charge, fresh, text, io, read, handle, stream, append, cut, pack, filename, _, start, op, publish] = positions;
    if tick.1 != owner.1 + labels[0].len() { return Err(invalid(tick.1)); }
    compare_at("program.rs H::tick/p/take", stack.as_bytes(), &prefix[tick.1..charge.1], tick.0, tick.1)?;
    compare_at("program.rs H::charge", fee.as_bytes(), &prefix[charge.1..fresh.1], charge.0, charge.1)?;
    compare_at("program.rs H::fresh", allocation.as_bytes(), &prefix[fresh.1..text.1], fresh.0, fresh.1)?;
    compare_at("program.rs H::text", literal.as_bytes(), &prefix[text.1..io.1], text.0, text.1)?;
    compare_at("program.rs H::io_check", status.as_bytes(), &prefix[io.1..read.1], io.0, io.1)?;
    compare_at("program.rs H::read_into", input.as_bytes(), &prefix[read.1..handle.1], read.0, read.1)?;
    compare_at("program.rs H::handle", lookup.as_bytes(), &prefix[handle.1..stream.1], handle.0, handle.1)?;
    compare_at("program.rs H::buffers", cells.as_bytes(), &prefix[stream.1..append.1], stream.0, stream.1)?;
    compare_at("program.rs H::append/copy", copying.as_bytes(), &prefix[append.1..cut.1], append.0, append.1)?;
    compare_at("program.rs H::cut/decimal", formatting.as_bytes(), &prefix[cut.1..pack.1], cut.0, cut.1)?;
    compare_at("program.rs H::pack", packing.as_bytes(), &prefix[pack.1..filename.1], pack.0, pack.1)?;
    compare_at("program.rs H::save", save.as_bytes(), &prefix[filename.1..start.1], filename.0, filename.1)?;
    compare_at("program.rs H::binary", binary.as_bytes(), &prefix[start.1..op.1], start.0, start.1)?;
    compare_at("program.rs H::op", arm.as_bytes(), &prefix[op.1..publish.1], op.0, op.1)?;
    if !prefix[publish.1..].starts_with(b"fn publish(&mut self,)->u64{\n") { return Err(invalid(publish.1)); }
    Ok(())
}

// verus-boundary ed902d1c393a66d67bff4505188289ee85402972a87f2b3f23425b0214617829 对同一输入和源图检查节点、用户区及整件重放，随后核对同一前缀中的独立运行时片段。
fn audit(input: &[u8], rust: &[u8], nodes: &[u8]) -> Result<replay::Run, String> {
    let program = source::parse(input)?;
    let start = user_offset(rust)?;
    let run = replay::audit(&program, input, rust, start, nodes)?;
    check_runtime(&rust[..start])?;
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

// verus-boundary af5f47b202981f5cdf7db215d57ab4fa9c07180dd385c35447d75d1590715016 在已解析函数图上定位唯一调用、外层循环与读行位置，交给分派检查器，返回已检查的循环头、调用点和回边或源码错误。
fn clock_call(program:&[source::Function],parent:usize,clock:usize)
    -> Result<(usize,usize,usize), &'static str> {
    use omega64lang_core::{control::Local,front_guard::check_clock_dispatch};
    use source::Kind;
    let unique = "expected one clock_board call in sel_column_proofs";
    let invalid = "clock_board must use the checked tick dispatch and resolved row fields";
    let mut sites = program.iter().enumerate().flat_map(|(id, f)| {
        f.code.iter().enumerate().filter_map(move |(pc, ins)| {
            (ins.kind == Kind::Call(clock)).then_some((id, pc))
        })
    });
    let (caller,call) = sites.next().ok_or(unique)?;
    if caller != parent || sites.next().is_some() { return Err(unique); }
    let c = &program[caller].code;
    let head = c.iter().position(|ins| ins.kind == Kind::Loop).ok_or(invalid)?;
    let end = c.iter().position(|ins| ins.kind == Kind::End(Some(head))).ok_or(invalid)?;
    let read = c.iter().position(|ins| ins.kind == Kind::Local(Local::Set(7)))
        .and_then(|store| store.checked_sub(3)).ok_or(invalid)?;
    if !check_clock_dispatch(program,parent,clock,head,end,read,call) { return Err(invalid); }
    Ok((head,call,end))
}

// Check the staged compiler once, before the seed runs. Generic mode-3
// replay still accepts other programs. The parser rejects duplicate names.
// verus-boundary d4829bede1f1124003ef399ce88463fdeceb5fb764bf32fffcffee5b7ebb9db9 从同一份源码解析函数名与调用位置，交给分段发布、运行时入口、行参数、tick 分派、选择器计价、试减图、操作数读取及整行、扫描字节与物理行预算检查器，返回首项协议错误。
fn check_compiler_entry(input: &[u8]) -> Result<(), String> {
    use omega64lang_core::front_guard::{
        check_clock_graph, check_operand_graph, check_ordered_publication, check_render_rows, check_render_runtime,
        check_selector_prices, outside_input_call, outside_row_charges, RowPaths, SelectorPriceFault,
    };
    let program = source::parse(input)?;
    let names = program.iter()
        .map(|function| source::function_name(input, function))
        .collect::<Result<Vec<_>, _>>()?;
    let id = |name: &str| names.iter().position(|&n| n == name)
        .ok_or_else(|| format!("compiler source: missing function {name}"));
    let render = id("render")?;
    if !check_ordered_publication(&program, input, id("main")?, id("op_names")?, id("ordered")?, render) {
        return Err("compiler source: invalid main or ordered render arguments".into());
    }
    let parent = id("sel_column_proofs")?;
    let mut sites = program[render].code.iter().enumerate().filter_map(|(pc, ins)| {
        (ins.kind == source::Kind::Call(parent)).then_some(pc)
    });
    let Some(pc) = sites.next() else {
        return Err("compiler source: render must call sel_column_proofs".into());
    };
    let parse = id("parse")?;
    if sites.next().is_some() || !check_render_rows(&program, parse, render, parent, pc) {
        return Err("compiler source: invalid parse or column proof arguments".into());
    }
    if !check_render_runtime(&program, input, render, id("machine")?) {
        return Err("compiler source: invalid render runtime initialization".into());
    }
    let clock = id("clock_board")?;
    let (head,call,end) = clock_call(&program,parent,clock)
        .map_err(|e| format!("compiler source: {e}"))?;
    let (before,after) = check_selector_prices(&program,parent,id("node_fields")?,head,call,end)
        .map_err(|fault| match fault {
            SelectorPriceFault::Unpriced => "compiler source: unpriced tick selector or invalid field loop",
            SelectorPriceFault::OverBudget => "compiler source: tick selector exceeds row budget",
        })?;
    if !check_clock_graph(&program,clock,id("not")?,id("append_word")?,id("clock_trials")?,
        id("guard_set")?,id("increments")?,id("sum_digits")?,id("div_board")?,
        id("div_used")?,id("clock_slots")?,id("clock_hard")?) {
        return Err("compiler source: invalid clock board or trial graph".into());
    }
    // Preserve the operand check's left-to-right diagnostics while retaining
    // the same declaration IDs for the row price.
    let line_end = id("line_end")?;
    let fields = id("fields_of")?;
    let row = id("parse_row")?;
    let not = id("not")?;
    let number = id("number")?;
    let width = id("width")?;
    let accepts = id("accepts")?;
    let on_line = id("on_line")?;
    let layout = id("layout")?;
    if !check_operand_graph(&program,parse,line_end,fields,row,
        not,number,width,accepts,input,on_line,layout) {
        return Err("compiler source: invalid operand scan or row arguments".into());
    }
    let unpriced = "compiler source: unpriced tick row parsing or rendering";
    let paths = RowPaths {
        operation: outside_input_call(&program[row].code,false).ok_or(unpriced)?.0,
        compatible: outside_input_call(&program[layout].code,true).ok_or(unpriced)?.0,
        width, accepts,
    };
    let (charges,scan) = outside_row_charges(&program,fields,number,row,layout,render,paths,line_end,parse)
        .ok_or(unpriced)?;
    charges.checked_rest(before,after).ok_or("compiler source: tick row exceeds row budget")?;
    let (byte,line) = scan.ok_or("compiler source: unpriced source scan")?.within_limits(charges);
    if !byte { return Err("compiler source: scan exceeds source byte budget".into()); }
    if !line { return Err("compiler source: scan exceeds physical line budget".into()); }
    Ok(())
}

// verus-boundary d1a4aa9825edbe4ef699a13340f3acbe8a24d0818c77522d8b740e46bf6aba46 读取有界自举输入和产物，调用重放并报告统计和单调时钟耗时。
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
        "closure: {} checked rows, {} segments, peak {} rows/segment, {} in-segment references, {} invalid raw calls, {} scalar rows in {} segments, {} mixed rows in {} segments; closure checks {:?}, total {:?}",
        k5.rows, k5.segments, k5.peak_rows, k5.edges, k5.raw_invalid,
        k5.scalar_rows, k5.scalar_segments, k5.rows - k5.scalar_rows, k5.segments - k5.scalar_segments,
        k5.elapsed, started.elapsed()
    );
    Ok(())
}

// verus-boundary f71e05235168d72553e90989bd6d5d3fea29b135c20983b7c3860f91f54ffdbc 读取四份有界文件，将字节传给独立业务审计并报告成功。
fn run_business(source: &Path, goal: &Path, rust: &Path, trusted: &Path) -> Result<(), String> {
    let source = read(source, source::SOURCE_LIMIT)?;
    let goal = read(goal, source::SOURCE_LIMIT)?;
    let rust = read(rust, ARTIFACT_LIMIT)?;
    let trusted = read(trusted, ARTIFACT_LIMIT)
        .map_err(|_| "reference program is unreadable or exceeds 16 MiB")?;
    let prefix = business::check_business(&source, &goal, &rust, &trusted)?;
    business::audit_runtime(prefix)?;
    println!("business structural audit and goal closure OK. All 33 word operations bound to Verus source. External print excluded.");
    Ok(())
}

// The price and graph checks accept equivalent rewrites of the parser. The
// proofs that parse returns on every text and accepts every legal text do
// not: they start from exactly these instructions.
// verus-boundary 0003693a867c4ca1b5e4e55d84d4117c9ea1a0916a2d85fda7c9e54bc2acc8bd 从编译器源码解析函数名，把整个解析器的函数编号交给已证明的指令核对，不同时返回错误。
fn check_proved_parser(input: &[u8]) -> Result<(), String> {
    use omega64lang_core::front_guard::{check_parser, Parser};
    let program = source::parse(input)?;
    let names = program.iter()
        .map(|function| source::function_name(input, function))
        .collect::<Result<Vec<_>, _>>()?;
    let id = |name: &str| names.iter().position(|&n| n == name)
        .ok_or_else(|| format!("compiler source: missing function {name}"));
    let parser = Parser {
        neg: id("not")?, between: id("between")?, digit: id("digit")?, number: id("number")?,
        table: id("operation_index")?, lookup: id("operation_id")?, width: id("width")?,
        accepts: id("accepts")?, fits: id("compatible")?, message: id("on_line")?, layout: id("layout")?,
        row: id("parse_row")?, line: id("line_end")?, fields: id("fields_of")?, parse: id("parse")?,
    };
    if !check_parser(&program, input, &parser) {
        return Err("compiler source: parser instructions differ from the proved parser".into());
    }
    Ok(())
}

// verus-boundary b9457647816b52a1a72b8419490d0b163a8960fffd1bc6e1837cd55c2fb16f3e 从 OS 取得路径参数，分派编译器源码与解析器指令检查、自举重放和闭合业务审计。
fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().collect();
    match args.as_slice() {
        [_, mode, source, goal, rust, trusted] if mode == "--business" => run_business(
            Path::new(source),
            Path::new(goal),
            Path::new(rust),
            Path::new(trusted),
        ),
        [_, mode, input] if mode == "--compiler-source" => {
            let input = read(Path::new(input), source::SOURCE_LIMIT)?;
            check_compiler_entry(&input)?;
            check_proved_parser(&input)
        }
        [_, input, expected_dir] if input != "--business" => {
            run_self(Path::new(input), Path::new(expected_dir))
        }
        _ => Err("usage: audit COMPILER.o64 EXPECTED_DIR | audit --compiler-source COMPILER.o64 | audit --business SOURCE GOAL PROGRAM.rs TRUSTED_PROGRAM.rs".into()),
    }
}

// verus-boundary 11db8e8cc19045a83fe18a285a857e4edacce934292e7955a571ca7ee152ae03 将运行错误写入标准错误并以状态 1 退出，成功时正常返回进程。
fn main() {
    if let Err(error) = run() {
        eprintln!("audit: {error}");
        std::process::exit(1);
    }
}
