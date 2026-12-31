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

use omega64lang_core::audit_rules::{
    compare_next, first_difference, LaunchSectionFault, RuntimeMark, RuntimeMethodFault,
    ENTRY_CALL, LAUNCH_HEAD, RUNTIME_MARKERS,
};
use omega64lang_core::procedure::ARTIFACT_LIMIT;
use omega64lang_core::procedure_render::{self, RuntimePreparationFault, RuntimeRun, RuntimeSectionFault};
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::time::Instant;

// verus-boundary f168cd4dbc54239966a48632436a2fe536074b308b46020e596e98bccab5fbfc 从文件起始坐标调用首差诊断。
fn compare(subject: &str, expected: &[u8], actual: &[u8]) -> Result<(), String> {
    let mut cursor = 0;
    compare_at(subject, expected, actual, 1, &mut cursor, actual.len())
}

// verus-boundary ad17276dc3691b2dfe42de1193c89b063080bc56666d93b4e19acf7ed7549d26 调用同一首差判据，匹配后推进游标，拒绝时保留分段 EOF 和完整文件坐标。
fn compare_at(
    subject: &str,
    expected: &[u8],
    actual: &[u8],
    start_line: usize,
    cursor: &mut usize,
    end: usize,
) -> Result<(), String> {
    let offset = *cursor;
    let first = match compare_next(actual, offset, end, expected) {
        Ok(next) => {
            *cursor = next;
            return Ok(());
        },
        Err(first) => first,
    };
    Err(comparison_error(subject, expected, actual, start_line, offset, end, first))
}

// verus-boundary a820196c473e16c4624f9c32f5cc2968008524d059142a8c4ea6fc5c7e86532f 将核心定位的首差转换为原行号、文件坐标和 EOF 文本。
fn comparison_error(
    subject: &str, expected: &[u8], actual: &[u8], start_line: usize,
    offset: usize, end: usize, first: usize,
) -> String {
    let line = start_line
        + expected[..first]
            .iter()
            .filter(|&&byte| byte == b'\n')
            .count();
    byte_mismatch(
        subject,
        line,
        offset + first,
        expected.get(first).copied(),
        actual[offset..end].get(first).copied(),
    )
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
// verus-boundary e976d9e49a236361fe9c7344c0890bd6bd37b98949d1a4a22b9ced4c02f62f5f 宿主按既有顺序选择规则，复用整行比较后写入原替换文本。
fn project_host_calls(methods: &str, calls: &[(&str, &str)]) -> Result<String, String> {
    let invalid = "invalid runtime host call projection";
    let mut out = String::with_capacity(methods.len());
    let mut next = 0;
    for line in methods.lines() {
        if let Some(i) = calls.iter().position(|&(model, _)| line.contains(model)) {
            if i != next { return Err(invalid.into()); }
            let (model, replacement) = calls[i];
            let replacement = omega64lang_core::business_runtime::project_host_line(
                line.as_bytes(), model.as_bytes(), replacement,
            ).ok_or(invalid)?;
            out.push_str(replacement);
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

// verus-boundary e4375de4647a87c2f7ec1b59c30cc946c1aa9faddfdafd757c4a487d46174479 主机核对 tick 和 fresh 的验证可见性，按已证循环的目标及字节序恢复复制，投影分派、表调用和首错。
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
    // Sibling proofs call just tick and fresh. Rust emits both as private
    // methods. Strip the visibility only in those two exact positions.
    let tick = "pub(super)\nfn tick(";
    let fresh = "pub(super)\nfn fresh(";
    if dispatch.matches("pub(super)").count() != 2
        || !dispatch.contains(&format!("\n{tick}")) || !dispatch.contains(&format!("\n{fresh}")) {
        return Err(invalid.into());
    }
    let dispatch = dispatch.replace(tick, "fn tick(").replace(fresh, "fn fresh(");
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

// System-only fields are supplied by the host. Bind both their declarations
// and the conversion from the verified constructor at the call to launch.
const STATE: &str = concat!(
    "use std::{io::Read,ffi::{CString,c_char},os::unix::ffi::OsStrExt};\n",
    "extern \"C\"{fn renameat2(fd:i32,old:*const c_char,to:i32,new:*const c_char,flags:u32)->i32;}\n",
    "struct H{\nmode:u64,\nfuel:u64,\nmemory:u64,\nbudget:u64,\ntable:u64,\n",
    "stack:Vec<u64>,\nheap:Vec<Vec<u64>>,\nbytes:[Vec<u8>;2],\n",
    "args:Vec<String>,\ninput:String,\npending:Vec<u8>,\nname:String,\n",
    "keys:Vec<String>,\nfiles:std::collections::BTreeMap<String,Vec<u8>>,\n",
    "dest:std::path::PathBuf,\nstage:std::path::PathBuf,\nio:std::io::Result<()>,\n}\n",
);

// verus-boundary 04463a232e475790cc5a96d49812347121f1ab8b299586871d16de0481a84b18 选取构造器源码、剥离注解和外壳，交给原字节对齐的字段投影或原规范化路径。
fn project_run(src: &str) -> Result<Vec<u8>, String> {
    use omega64lang_core::business_runtime::{
        project_run_fields, project_run_from_source, run_constructor_span,
        RUN_CONSTRUCTOR_HEAD, RUN_CONSTRUCTOR_TAIL,
    };
    let invalid = "invalid run constructor";
    let (begin, end) = run_constructor_span(src.as_bytes()).ok_or(invalid)?;
    let model = src.get(begin..end).ok_or(invalid)?;
    let body = project_methods(model, &[], (1, 0, 0), &[])?;
    let body = body.strip_prefix(RUN_CONSTRUCTOR_HEAD)
        .and_then(|s| s.strip_suffix(RUN_CONSTRUCTOR_TAIL)).ok_or(invalid)?;
    let run = match project_run_from_source(src.as_bytes(), begin, end, body.as_bytes()) {
        Some(result) => result,
        None => project_run_fields(body.as_bytes()),
    };
    Ok(run?)
}

// The two halves of the launch contract meet at the user entry. No claim
// about the user code or the host filesystem is inferred from this splice.
// verus-boundary 9f1f70c1ab0d2058b8741304c474b60978636e275903cfa0d35cfbc7709260e7 按实参和输入顺序恢复入口前后的标准库调用、用户函数调用、首错和发布请求。
fn project_launch(src: &str) -> Result<String, String> {
    let invalid = "invalid launch method projection";
    let (_, rest) = src.split_once("\n// Begin launch methods\n").ok_or(invalid)?;
    let (body, tail) = rest.split_once("// End launch methods\n").ok_or(invalid)?;
    if !body.ends_with("\ns0}\n") || tail.contains("// Begin launch methods") {
        return Err(invalid.into());
    }
    let methods = project_host_calls(body, &[
        ("fn launch_before(&mut self,args:&Arguments,)->u64{", LAUNCH_HEAD),
        ("let mut cleanup=false;", "self.args=std::env::args().collect();\n"),
        ("let s0=args.count as u64;", "let s0=self.args.len() as u64;\n"),
        ("let s0=if args.tag==3 {1u64}else{0u64};", "let s0=u64::from(self.args[1]==\"--self\");\n"),
        ("let s0=args.count;", "let s0=self.args.len() as u64;\n"),
        ("let s0=if args.tag==1 {1u64}else{0u64};", "let s0=u64::from(self.args[1]==\"--selectors\");\n"),
        ("let s0=if args.tag==2 {1u64}else{0u64};", "let s0=u64::from(self.args[1]==\"--ordered\");\n"),
        ("let s0=self.read_into(s0,s1,args.src_error,&args.source,&mut cleanup,);", "let s0=self.read_into(s0,s1,);\n"),
        ("let s0=self.read_into(s0,s1,args.aux_error,&args.extra,&mut cleanup,);", "let s0=self.read_into(s0,s1,);\n"),
        ("return 0u64;}", ""),
        ("fn launch_after(&mut self,count:u64,publish:&mut bool,)->u64{", ENTRY_CALL),
        ("let s1=count;", "let s1=self.files.len() as u64;\n"),
        ("let s0={*publish=true;0u64};", "let s0=self.publish();\n"),
    ])?;
    check_stops(&methods, &["let s0=self.read_into(s0,s1,);"])?;
    project_methods(&methods, &[
        ("{self.fault=24;return 0;}", "usage: omega64lang-cli [--ordered] INPUT genesis.mm0 NEW_DIR | --selectors INPUT genesis.mm0 NEW_DIR"),
        ("{self.fault=25;return 0;}", "invalid program result"),
        ("{self.fault=25;return 0;}", "invalid program result"),
    ], (2, 5, 2), &[])
}

// The caller passes a result for each requested host operation, in order.
// The indexed key is scratch space in the host, separate from saved output.
// verus-boundary d8148a80392bc342e3ad7eea43665b30cdcd5a08bd413e242dd7013b105ad3a3 将暂存、文件键序、写入和提交的逐项观察映射为原宿主语句，保留首错。
fn project_publish(src: &str) -> Result<String, String> {
    let invalid = "invalid publish method projection";
    let (_, rest) = src.split_once("\n// Begin publish methods\n").ok_or(invalid)?;
    let (body, tail) = rest.split_once("// End publish methods\n").ok_or(invalid)?;
    if !body.ends_with("\ns0}\n") || tail.contains("// Begin publish methods") {
        return Err(invalid.into());
    }
    let methods = project_host_calls(body, &[
        ("fn publish(&mut self,host:&Host,req:&mut Requests,)->u64{", "fn publish(&mut self,)->u64{\n"),
        ("let s0=host.argc;", "let s0=self.args.len() as u64;\n"),
        ("let a=s0;req.dest=a;", "let a=s0;self.dest=std::path::PathBuf::from(&self.args[a as usize]);\n"),
        ("let s0=if host.no_leaf {1u64}else{0u64};", "let s0=u64::from(self.dest.file_name().is_none());\n"),
        ("let s1=if host.occupied {1u64}else{0u64};", "let s1=u64::from(self.dest.symlink_metadata().is_ok());\n"),
        ("let a=s0;req.stage=a;", "let a=s0;self.stage=self.dest.with_file_name(format!(\".omega64lang-{}-{}.tmp\",std::process::id(),a));\n"),
        ("let s0=if host.stages[req.stage as usize].same {1u64}else{0u64};", "let s0=u64::from(self.stage==self.dest);\n"),
        ("let created=&host.stages[req.stage as usize];", "self.io=std::fs::create_dir(&self.stage);\n"),
        ("let s0=if created.exists {1u64}else{0u64};", "let s0=u64::from(self.io.as_ref().is_err_and(|e|e.kind()==std::io::ErrorKind::AlreadyExists));\n"),
        ("let s0=self.io_check(s0,host.stages[req.stage as usize].failed,&mut req.cleanup,);", "let s0=self.io_check(s0,);\n"),
        ("let keys=&host.writes;", "self.keys=self.files.keys().cloned().collect();\n"),
        ("let s1=host.writes.len() as u64;", "let s1=self.files.len() as u64;\n"),
        ("let a=s0;req.writes.push(a);", "let a=s0;self.name=self.keys[a as usize].clone();\n"),
        ("let failed=keys[a as usize];", "self.io=std::fs::write(self.stage.join(&self.name),&self.files[&self.name]);\n"),
        ("let s0=self.io_check(s0,failed,&mut req.cleanup,);", "let s0=self.io_check(s0,);\n"),
        ("req.commit=true;let s0=if host.rename_failed {1u64}else{0u64};", "let s0=u64::from(unsafe{renameat2(-100,CString::new(self.stage.as_os_str().as_bytes()).unwrap().as_ptr(),-100,CString::new(self.dest.as_os_str().as_bytes()).unwrap().as_ptr(),1)}!=0);\n"),
        ("let rename_error=true;", "self.io=Err(std::io::Error::last_os_error());\n"),
        ("let s0=self.io_check(s0,rename_error,&mut req.cleanup,);", "let s0=self.io_check(s0,);\n"),
    ])?;
    check_stops(&methods, &["let s0=self.tick();", "let s0=self.io_check(s0,);"])?;
    project_methods(&methods, &[
        ("{self.fault=17;return 0;}", "output must be a fresh path"),
    ], (3, 1, 4), &[])
}

// verus-boundary 4c8d54a86d0844c00dc0c963ac5df16e423a829b2eb601c63e6118a6ffa0bdfc 转换宿主调用时核对可省略的首错返回语句是否紧邻目标行。
fn check_stops(methods: &str, calls: &[&str]) -> Result<(), String> {
    let mut lines = methods.lines().peekable();
    while let Some(line) = lines.next() {
        if calls.contains(&line) && lines.peek() != Some(&"if self.fault!=0 {return 0;}") {
            return Err("misplaced runtime stop".into());
        }
    }
    Ok(())
}

// verus-boundary de58f40c6d9cd7ae105795ab233f74e6f21a913d2971dd9e5154aadf7ce246d3 核对数值前缀并交回原边界与后续状态起始行。
fn read_runtime_reference(prefix: &[u8]) -> Result<(usize, usize), String> {
    // The bootstrap shares the numeric methods up to the business-only row wrapper.
    let proved = omega64lang_core::business_runtime::proved_prefix()?;
    let numeric = omega64lang_core::business_runtime::bootstrap_numeric_prefix(proved.as_bytes())
        .ok_or("missing numeric runtime boundary")?;
    let end = numeric.len();
    let mut at = 0;
    compare_at("program.rs numeric", numeric, prefix, 1, &mut at, end.min(prefix.len()))?;
    Ok((end, proved[..end].lines().count() + 1))
}

// verus-boundary bbaeedda8e6ce97159e905846669c04c7302460195c5dbb6382a8e92b56c1f43 将核心判定的标记拒绝位置格式化。
fn invalid_runtime_boundary(offset: usize) -> String {
    format!("program.rs: byte {offset}: missing or ambiguous runtime method boundaries")
}

// verus-boundary 5c8d4c32eaa45b8c41e17c3bd43f4facac490335a2ead27d914a2066ae157656 供应固定源码的方法投影并核对标记前的宿主状态布局。
fn approve_runtime_methods(
    prefix: &[u8], (end, line): (usize, usize), marks: &[RuntimeMark],
) -> Result<[String; 14], String> {
    let methods = runtime_methods()?;
    let owner = marks[0].start;
    let tick = marks[1].start;
    if tick != owner + RUNTIME_MARKERS[0].len() { return Err(invalid_runtime_boundary(tick)); }
    if owner < end { return Err(invalid_runtime_boundary(owner)); }
    let mut at = end;
    compare_at("program.rs H::state", STATE.as_bytes(), prefix, line, &mut at, owner)?;
    Ok(methods)
}

// verus-boundary d1105611734eee847ca9fd1895769e1f760fad8fde0e53ecb5922547f6cc48de 从同一固定模型读发布与启动投影，保留原次序。
fn project_startup() -> Result<(String, String), String> {
    let buffers = include_str!("../crates/omega64lang-core/src/procedure_render/buffers.rs");
    Ok((project_publish(buffers)?, project_launch(buffers)?))
}

// verus-boundary ef0535a4aea66ecbc8452cae83fd25f0734d4c15131b06cfe0363096be86e46b 产生固定 run 的投影，并计算该投影在原文件中的起始行。
fn project_runtime_run(line: usize, publication: &str, launch: &str) -> Result<(usize, Vec<u8>), String> {
    let binary = include_str!("../crates/omega64lang-core/src/procedure_render/binary.rs");
    Ok((line + publication.lines().count() + launch.lines().count(), project_run(binary)?))
}

// verus-boundary 5ace79262a1539fb9da7999e6a83f3fb8af2bd783757fbe755cf18929483f2a5 保留联合核心产生的首个宿主拒绝并还原其原诊断文本。
fn runtime_preparation_error(prefix: &[u8], failure: RuntimePreparationFault<String>) -> String {
    let (fault, marks, methods) = match failure {
        RuntimePreparationFault::Reference(error) | RuntimePreparationFault::Approval(error) => return error,
        RuntimePreparationFault::Markers(offset) => return invalid_runtime_boundary(offset),
        RuntimePreparationFault::Sections(fault, marks, methods) => (fault, marks, methods),
    };
    match fault {
        RuntimeSectionFault::Method(RuntimeMethodFault::Boundary(offset))
        | RuntimeSectionFault::PublishBoundary(offset) => invalid_runtime_boundary(offset),
        RuntimeSectionFault::Method(RuntimeMethodFault::Bytes { method, line, start, end, first }) => {
            let subject = [
                "program.rs H::tick/p/take", "program.rs H::charge",
                "program.rs H::fresh", "program.rs H::text",
                "program.rs H::io_check", "program.rs H::read_into",
                "program.rs H::handle", "program.rs H::buffers",
                "program.rs H::append/copy", "program.rs H::cut/decimal",
                "program.rs H::pack", "program.rs H::save",
                "program.rs H::binary", "program.rs H::op",
            ][method];
            comparison_error(subject, methods[method].as_bytes(), prefix, line, start, end, first)
        },
        RuntimeSectionFault::Launch { publish, publication, launch, error } => match error {
            LaunchSectionFault::Publish { end, first } => comparison_error(
                "program.rs H::publish", publication.as_bytes(), prefix, marks[18].line, publish, end, first,
            ),
            LaunchSectionFault::Launch { start, end, first } => comparison_error(
                "program.rs H::launch", launch.as_bytes(), prefix,
                marks[18].line + publication.lines().count(), start, end, first,
            ),
        },
        RuntimeSectionFault::Projection(error) => error,
        RuntimeSectionFault::EntryProjection => "invalid runtime entry projection".into(),
        RuntimeSectionFault::Run(run, first) => runtime_run_error(prefix, &run, first),
    }
}

#[cfg(test)]
fn prepare_runtime(prefix: &[u8]) -> Result<RuntimeRun, String> {
    procedure_render::prepare_runtime(
        prefix, read_runtime_reference, approve_runtime_methods, project_startup, project_runtime_run,
    ).map_err(|error| runtime_preparation_error(prefix, error))
}

// verus-boundary 81f9339b7fa7f76103d6b64b9bcfd89f0e5749a7ee2ecb64c14b8d529b6b3741 用末段原比较位置格式化宿主首错。
fn runtime_run_error(prefix: &[u8], run: &RuntimeRun, first: usize) -> String {
    if run.start > prefix.len() {
        return format!("program.rs: byte {}: missing or ambiguous runtime method boundaries", run.start);
    }
    comparison_error("program.rs H::run", &run.bytes, prefix, run.line, run.start, prefix.len(), first)
}

#[cfg(test)]
fn check_runtime(prefix: &[u8]) -> Result<(), String> {
    let run = prepare_runtime(prefix)?;
    omega64lang_core::procedure_render::compare_runtime_run(prefix, &run)
        .map_err(|first| runtime_run_error(prefix, &run, first))
}

// verus-boundary 740fd9730144c2267ef86d4f94d87e06e47a8d7a78f6da5f01143204e08209aa 解析同一源码并定位用户区，把完整文件和分割位置交给联合审计。
fn audit(input: &[u8], rust: &[u8], nodes: &[u8]) -> Result<replay::Run, String> {
    let program = source::parse(input)?;
    let start = user_offset(rust)?;
    replay::audit(&program, input, rust, start, nodes)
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
