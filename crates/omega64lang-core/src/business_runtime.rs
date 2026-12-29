//! Host boundary for extracting the executable prefix from the verified runtime.

use crate::audit_rules::first_difference;
#[cfg(not(verus_keep_ghost))]
use crate::audit_rules::single_annotation;
#[cfg(not(verus_keep_ghost))]
use alloc::string::String;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const START: [u8; 34] = *b"// Generated runtime starts here.\n";
const END: [u8; 29] = *b"// End of generated runtime.\n";

#[cfg(verus_keep_ghost)]
verus! {
spec fn marker_at(source: Seq<u8>, marker: Seq<u8>, at: int, limit: int) -> bool {
    &&& 0 <= at
    &&& at + marker.len() <= limit <= source.len()
    &&& source.subrange(at, at + marker.len()) == marker
}

spec fn first_marker_at(
    source: Seq<u8>, marker: Seq<u8>, start: int, limit: int, at: int,
) -> bool {
    &&& start <= at
    &&& marker_at(source, marker, at, limit)
    &&& forall |i: int| start <= i < at ==> !#[trigger] marker_at(source, marker, i, limit)
}

spec fn marked_region(source: Seq<u8>, begin: int, end: int) -> bool {
    let open = begin - START@.len();
    let close = end + END@.len();
    &&& 0 <= open < begin < end < close <= source.len()
    &&& first_marker_at(source, START@, 0, source.len() as int, open)
    &&& first_marker_at(source, END@, begin, source.len() as int, end)
    &&& open == 0 || source[open - 1] == b'\n'
    &&& source[end - 1] == b'\n'
    &&& forall |i: int| 0 <= i ==> !#[trigger] marker_at(source, END@, i, open)
    &&& forall |i: int| begin <= i ==> !#[trigger] marker_at(source, START@, i, source.len() as int)
    &&& forall |i: int| close <= i ==> !#[trigger] marker_at(source, END@, i, source.len() as int)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    requires start <= limit <= source.len(), marker.len() > 0,
    ensures
        match found {
            Some(i) => first_marker_at(source@, marker@, start as int, limit as int, i as int),
            None => forall |i: int| start <= i ==> !#[trigger] marker_at(source@, marker@, i, limit as int),
        },
))]
fn first_marker(source: &[u8], marker: &[u8], start: usize, limit: usize) -> Option<usize> {
    if marker.len() > limit - start {
        return None;
    }
    let last = limit - marker.len();
    let mut at = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= at <= last + 1,
            last + marker.len() == limit,
            limit <= source.len(), marker.len() > 0,
            forall |i: int| start <= i < at ==> !#[trigger] marker_at(source@, marker@, i, limit as int),
        decreases last + 1 - at,
    ))]
    while at <= last {
        let end = at + marker.len();
        if first_difference(marker, &source[at..end]).is_none() {
            return Some(at);
        }
        at += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_ok() ==> {
            let (begin, end) = result.unwrap();
            marked_region(source@, begin as int, end as int)
        },
        result.is_err() ==> forall |begin: int, end: int|
            !#[trigger] marked_region(source@, begin, end),
))]
fn runtime_region(source: &[u8]) -> Result<(usize, usize), &'static str> {
    let Some(open) = first_marker(source, &START, 0, source.len()) else {
        return Err("missing runtime start");
    };
    let begin = open + START.len();
    let Some(end) = first_marker(source, &END, begin, source.len()) else {
        return Err("missing runtime end");
    };
    if (open != 0 && source[open - 1] != b'\n')
        || begin == end
        || source[end - 1] != b'\n'
        || first_marker(source, &END, 0, open).is_some()
        || first_marker(source, &START, begin, source.len()).is_some()
        || first_marker(source, &END, end + END.len(), source.len()).is_some()
    {
        return Err("ambiguous runtime markers");
    }
    Ok((begin, end))
}

/// Reconstruct the standalone Rust runtime prefix from the embedded proof source.
/// Extraction and the fixed output statement are host boundaries.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ba2265a452fe273fdb19024c46786a41e8035fe04c6aa9b9931263a09c606e7d 读取已登记证明模块的文本并调用运行时提取器。
pub fn proved_prefix() -> Result<String, &'static str> {
    extract_prefix(include_str!("native_proof.rs"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 348d735c992df51f8bad37ec19927354129654aa794c3316ca58eba0c8ee2117 将已证明的区间用于原源码切片。行注解擦除、固定打印与守卫仍由宿主检查。
fn extract_prefix(proof: &str) -> Result<String, &'static str> {
    let (begin, end) = runtime_region(proof.as_bytes())?;
    // Both bounds are adjacent to ASCII marker lines in the same source.
    let body = &proof[begin..end];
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
    use super::{extract_prefix, runtime_region};

    #[test]
    fn runtime_region_preserves_original_marker_selection() {
        let start = "// Generated runtime starts here.\n";
        let end = "// End of generated runtime.\n";
        let body = "let label = \"λ\";\n";
        let source = alloc::format!("正文\n{start}{body}{end}尾注");
        let (begin, close) = runtime_region(source.as_bytes()).unwrap();
        assert_eq!(&source[..begin], alloc::format!("正文\n{start}"));
        assert_eq!(&source[begin..close], body);
        assert_eq!(&source[close..], alloc::format!("{end}尾注"));

        for (source, reason) in [
            (alloc::format!("{end}{body}"), "missing runtime start"),
            (alloc::format!("x{start}{start}{body}"), "missing runtime end"),
            (alloc::format!("正文{start}{body}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{start}{start}{body}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{end}{start}{body}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{start}{body}{end}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{start}{end}"), "ambiguous runtime markers"),
            (alloc::format!("{start}x{end}"), "ambiguous runtime markers"),
        ] {
            assert_eq!(runtime_region(source.as_bytes()), Err(reason), "{source:?}");
        }

        let proof = include_str!("native_proof.rs");
        let original = proof.split_once(start).unwrap().1.split_once(end).unwrap().0;
        let (begin, close) = runtime_region(proof.as_bytes()).unwrap();
        assert_eq!(&proof[begin..close], original);
    }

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
