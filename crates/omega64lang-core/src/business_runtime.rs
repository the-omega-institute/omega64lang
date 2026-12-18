//! Host boundary for extracting the executable prefix from the verified runtime.

use crate::audit_rules::single_annotation;
use alloc::string::String;

/// Reconstruct the standalone Rust runtime prefix from the embedded proof source.
/// Extraction and the fixed output statement are host boundaries.
// verus-boundary 9cec3b80410a61395d03378c6e92cc4b0dc0315bf10174b0cff4131f3542f773 读取 Verus 已登记模块的文本，识别单行注解、固定外部打印语句和行守卫。字符串解析及注解提取需独立复核。
pub fn proved_prefix() -> Result<String, &'static str> {
    extract_prefix(include_str!("native_proof.rs"))
}

// verus-boundary f349eaaa0bbad7cc9d55a4b5d13940524414c5a3f05aa69d3690c5398c0ff9d8 解析证明模块的标记和行格式，核对固定打印与守卫。单行注解边界由已证 single_annotation 检查，源码切分仍为外部前提。
fn extract_prefix(proof: &str) -> Result<String, &'static str> {
    const START: &str = "// Generated runtime starts here.\n";
    const END: &str = "// End of generated runtime.\n";
    let (before, rest) = proof.split_once(START).ok_or("missing runtime start")?;
    let (body, after) = rest.split_once(END).ok_or("missing runtime end")?;
    if (!before.is_empty() && !before.ends_with('\n')) || !body.ends_with('\n')
        || before.contains(END) || rest.contains(START) || after.contains(END)
    {
        return Err("ambiguous runtime markers");
    }
    let mut prefix =
        String::from("#![allow(unused_mut,unused_variables,unused_assignments,dead_code)]\n");
    let mut lines = body.lines();
    let mut printed = false;
    while let Some(line) = lines.next() {
        if line.starts_with("#[cfg_attr(verus_keep_ghost, verus_spec(") && line.ends_with("))]")
            && single_annotation(&line.as_bytes()[1..], b'[', b']')
        {
            continue;
        }
        if line == "#[cfg(verus_keep_ghost)]" {
            let ghost = lines.next().ok_or("missing proof")?;
            // Only the standalone program prints. Preserve the entire row
            // function when stripping its no_std receiver build guard.
            if ghost == "fn m_row(label:&str,mut r0:u64,mut r1:u64,mut r2:u64,mut r3:u64,mut r4:u64,)->u64{" {
                prefix.push_str(ghost);
                prefix.push('\n');
                continue;
            }
            if !ghost.starts_with("proof! {") || !single_annotation(&ghost.as_bytes()[7..], b'{', b'}') {
                return Err("unrecognized proof annotation");
            }
            continue;
        }
        if line == "#[cfg(not(verus_keep_ghost))]" {
            let print = lines.next().ok_or("missing print")?;
            if printed || print != "{let a=s0;let b=s1;let c=s2;let d=s3;println!(\"{label} {a} {b} {c} {d}\");}" {
                return Err("unrecognized external statement");
            }
            printed = true;
            prefix.push_str(&print[1..print.len() - 1]);
        } else if line.starts_with('#') || line.starts_with("proof!") {
            return Err("unknown annotation");
        } else {
            prefix.push_str(line);
        }
        prefix.push('\n');
    }
    if !printed {
        return Err("no external print");
    }
    let (_, gate) = proof.split_once("fn row_gate(").ok_or("missing gate")?;
    let (_, gate) = gate.split_once(" -> u64 {\n").ok_or("missing gate body")?;
    let (gate, _) = gate.split_once("\ns0}\n").ok_or("missing gate end")?;
    let (_, row) = prefix.split_once("fn m_row(").ok_or("missing row")?;
    let (_, row) = row.split_once(")->u64{\n").ok_or("missing row body")?;
    let (guard, _) = row
        .split_once("\nlet a=s0;let b=s1;assert!(a!=0,\"row {b} {label}\");\n")
        .ok_or("missing row assertion")?;
    if gate != guard {
        return Err("row gate differs from proof");
    }
    Ok(prefix)
}

#[cfg(test)]
mod tests {
    use super::extract_prefix;

    #[test]
    fn annotation_erasure_cannot_discard_a_second_statement() {
        let proof = include_str!("native_proof.rs");
        for (before, after) in [
            ("// Generated runtime starts here.\n", "// Generated runtime starts here.\n// Generated runtime starts here.\n"),
            ("// End of generated runtime.\n", "// End of generated runtime.\n// End of generated runtime.\n"),
            ("#[cfg(verus_keep_ghost)]\nfn m_row(", "#[cfg(verus_keep_ghost)]\nfn other() {} fn m_row("),
            ("proof! { snapshot initial = r0 }", "proof! { snapshot initial = r0 } let r0=0u64; {}"),
            (", ))]\nfn not(", ", ))] fn extra() {} #[cfg_attr(verus_keep_ghost, verus_spec())]\nfn not("),
        ] {
            let changed = proof.replacen(before, after, 1);
            assert_ne!(proof, changed);
            assert!(extract_prefix(&changed).is_err(), "{after}");
        }
    }
}
