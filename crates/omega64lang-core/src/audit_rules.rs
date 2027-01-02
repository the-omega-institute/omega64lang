use alloc::{string::String, vec::Vec};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub const K5_ROWS: usize = 4096;

#[cfg(verus_keep_ghost)]
verus! {
pub proof fn k5_row_limit()
    ensures K5_ROWS == 4096,
{}
}

/// A length mismatch is reported at the end of the common prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_none() <==> expected@ =~= actual@,
        result.is_some() ==> {
            let first = result.unwrap() as int;
            &&& 0 <= first <= expected.len()
            &&& 0 <= first <= actual.len()
            &&& forall |i: int| 0 <= i < first ==> #[trigger] expected@[i] == actual@[i]
            &&& if first < expected.len() && first < actual.len() {
                expected@[first] != actual@[first]
            } else {
                expected.len() != actual.len()
            }
        },
))]
pub fn first_difference(expected: &[u8], actual: &[u8]) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= expected.len(), i <= actual.len(),
            forall |k: int| 0 <= k < i ==> #[trigger] expected@[k] == actual@[k],
        decreases expected.len() - i,
    ))]
    while i < expected.len() && i < actual.len() {
        if expected[i] != actual[i] {
            return Some(i);
        }
        i += 1;
    }
    if expected.len() == actual.len() {
        None
    } else {
        Some(i)
    }
}

/// Compare the next range and advance only when all its bytes match.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires start <= end <= actual.len(),
    ensures
        result.is_ok() ==> result.unwrap() == end
            && actual@.subrange(start as int, end as int) == expected@,
        result.is_err() ==> {
            let first = result.unwrap_err() as int;
            &&& 0 <= first <= expected.len() && first <= end - start
            &&& forall |i: int| 0 <= i < first ==> #[trigger] expected@[i] == actual@[start + i]
            &&& if first < expected.len() && first < end - start {
                expected@[first] != actual@[start + first]
            } else {
                expected.len() != end - start
            }
        },
))]
pub fn compare_next(
    actual: &[u8], start: usize, end: usize, expected: &[u8],
) -> Result<usize, usize> {
    if let Some(first) = first_difference(expected, &actual[start..end]) {
        return Err(first);
    }
    Ok(end)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result <==> depth == expected,
))]
pub fn stack_matches(depth: usize, expected: usize) -> bool {
    depth == expected
}

/// Consume the operands and check that every pushed word fits the stack.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() <==> take <= depth && depth as int - take as int + give as int <= limit,
        result.is_some() ==> result.unwrap() as int == depth as int - take as int + give as int,
))]
pub fn stack_after(depth: usize, take: usize, give: usize, limit: usize) -> Option<usize> {
    let base = crate::charge(depth, take)?;
    let free = crate::charge(limit, base)?;
    crate::charge(free, give)?;
    Some(base + give)
}

/// Report the used quota after a successful charge.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() <==> used as int + added as int <= limit,
        result.is_some() ==> result.unwrap() as int == used as int + added as int,
))]
pub fn charge_used(limit: usize, used: usize, added: usize) -> Option<usize> {
    let free = crate::charge(limit, used)?;
    let remaining = crate::charge(free, added)?;
    Some(limit - remaining)
}

#[cfg_attr(verus_keep_ghost, verus_spec(fits =>
    ensures fits <==> rows as int + next as int <= K5_ROWS,
))]
pub fn segment_fits(rows: usize, next: usize) -> bool {
    charge_used(K5_ROWS, rows, next).is_some()
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid =>
    ensures valid <==> 0 < index < buffers,
))]
pub fn valid_handle(index: usize, buffers: usize) -> bool {
    index != 0 && index < buffers
}

#[cfg_attr(verus_keep_ghost, verus_spec(space =>
    ensures space <==> byte == 9 || byte == 10 || byte == 13 || byte == 32,
))]
pub fn space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\r' | b'\n')
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == if word == 0 { 0u64 } else { 1u64 },
))]
pub fn nonzero(word: u64) -> u64 {
    if word == 0 {
        0
    } else {
        1
    }
}

/// Classify the first and subsequent bytes of a procedure identifier.
#[cfg_attr(verus_keep_ghost, verus_spec(valid =>
    ensures valid <==> (97 <= byte <= 122) || (!first && (48 <= byte <= 57 || byte == 95)),
))]
pub fn identifier_byte(byte: u8, first: bool) -> bool {
    matches!(byte, b'a'..=b'z') || (!first && matches!(byte, b'0'..=b'9' | b'_'))
}

/// The replay evaluator and audited Rust spelling come from the same tokens.
macro_rules! word_rules {
    ($use:ident, $index:ident, $a:ident, $b:ident) => {
        $use! {
            $index;
            0, "plus"  => [$a.wrapping_add($b)],
            1, "minus" => [$a.wrapping_sub($b)],
            2, "times" => [$a.wrapping_mul($b)],
            3, "div"   => [$a / $b],
            4, "rem"   => [$a % $b],
            5, "shl"   => [if $b < 64 { $a << ($b as u32) } else { 0 }],
            6, "shr"   => [if $b < 64 { $a >> ($b as u32) } else { 0 }],
            7, "meet"  => [$a & $b],
            8, "or"    => [$a | $b],
            9, "xor"   => [$a ^ $b],
            10, "eq"   => [if $a == $b { 1u64 } else { 0u64 }],
            11, "lt"   => [if $a < $b { 1u64 } else { 0u64 }],
        }
    };
}

macro_rules! execute_word_rule {
    ($index:ident; $($id:literal, $name:literal => [$($body:tt)+],)*) => {
        match $index {
            $($id => $($body)+,)*
            _ => return None,
        }
    };
}

// Print the restricted expression grammar in the production byte format.
macro_rules! word_rust {
    ($a:ident . $method:ident ($b:ident)) => {
        concat!(
            stringify!($a),
            ".",
            stringify!($method),
            "(",
            stringify!($b),
            ")"
        )
    };
    ($a:ident $op:tt $b:ident) => {
        concat!(stringify!($a), stringify!($op), stringify!($b))
    };
    (if $left:ident $test:tt $bound:literal { $a:ident $op:tt ($b:ident as $ty:ident) } else { $fallback:literal }) => {
        concat!(
            "if ",
            stringify!($left),
            stringify!($test),
            stringify!($bound),
            " {",
            stringify!($a),
            stringify!($op),
            "(",
            stringify!($b),
            " as ",
            stringify!($ty),
            ")}else{",
            stringify!($fallback),
            "}"
        )
    };
    (if $a:ident $test:tt $b:ident { $yes:literal } else { $no:literal }) => {
        concat!(
            "if ",
            stringify!($a),
            stringify!($test),
            stringify!($b),
            " {",
            stringify!($yes),
            "}else{",
            stringify!($no),
            "}"
        )
    };
}

macro_rules! ordered_word_indices {
    (0 1 2 3 4 5 6 7 8 9 10 11) => {};
}

macro_rules! rust_word_rules {
    ($_index:ident; $($id:tt, $name:literal => [$($body:tt)+],)*) => {
        { ordered_word_indices!($($id)*);
        [$(($name, word_rust!($($body)+))),*]
        }
    };
}

macro_rules! replay_primitives {
    ($_index:ident; $($id:tt, $name:literal => [$($body:tt)+],)*) => {
        [$(($name, 2, 1)),*,
            ("buf", 0, 1),
            ("len", 1, 1),
            ("get", 2, 1),
            ("put", 3, 0),
            ("push", 2, 0),
            ("cat", 2, 0),
            ("cut", 2, 0),
            ("slice", 3, 1),
            ("same", 2, 1),
            ("num", 2, 0),
            ("drop", 1, 0),
            ("fail", 1, 0),
            ("save", 2, 0),
            ("eval", 4, 1),
            ("valid", 4, 1),
            ("mode", 0, 1),
        ]
    };
}

/// Shared by the parser, control checker, meter and production replay.
pub const PRIMITIVES: [(&str, usize, usize); 28] = word_rules!(replay_primitives, index, a, b);

pub const WORD_RULES: [(&str, &str); 12] = word_rules!(rust_word_rules, index, a, b);

#[cfg(verus_keep_ghost)]
verus! {
use vstd::string::StringSliceAdditionalSpecFns;

proof fn ascii_len(s: &str)
    requires forall |j: int| 0 <= j < s@.len() ==> ((#[trigger] s@[j]) as int) < 128,
    ensures s.spec_bytes().len() == s@.len(),
        s@.len() > 0 ==> s.spec_bytes()[0] == s@[0] as u8,
        s@.len() > 1 ==> s.spec_bytes()[1] == s@[1] as u8,
        forall |j:int| 0 <= j < s@.len() ==> #[trigger] s.spec_bytes()[j] == s@[j] as u8,
{
    assert(vstd::string::is_ascii(s));
    vstd::string::is_ascii_spec_bytes(s);
    if s@.len() > 0 { assert(s.spec_bytes()[0] == s@[0] as u8); }
    if s@.len() > 1 { assert(s.spec_bytes()[1] == s@[1] as u8); }
}

pub(crate) proof fn rule_width(i: int)
    requires 0 <= i < 12,
    ensures WORD_RULES@[i].0.spec_bytes().len() + WORD_RULES@[i].1.spec_bytes().len() ==
        seq![21int,22,22,6,6,33,33,7,5,6,26,25][i],
        WORD_RULES@[i].0.spec_bytes().len() > 1, WORD_RULES@[i].0.spec_bytes()[0] != 110,
        97 <= WORD_RULES@[i].0.spec_bytes()[0] <= 122,
        (WORD_RULES@[i].0.spec_bytes()[0] == 101 <==> i == 10),
        i == 10 ==> WORD_RULES@[i].0.spec_bytes().len() == 2 && WORD_RULES@[i].0.spec_bytes()[1] == 113,
        ({
            let w = WORD_RULES@[i].0.spec_bytes();
            &&& w.len() <= 5 && w[0] != b'h'
            &&& w[0] != b'c'
            &&& (i == 0 ==> w == seq![b'p',b'l',b'u',b's'])
            &&& (i == 1 ==> w == seq![b'm',b'i',b'n',b'u',b's'])
            &&& (w[0] == b'l' <==> i == 11)
            &&& (w[0] == b'm' && w[1] == b'e' <==> i == 7)
            &&& (i == 11 ==> w == seq![b'l',b't'])
            &&& (i == 7 ==> w == seq![b'm',b'e',b'e',b't'])
            &&& w[0] != b'w' && (w[0] == b's' ==> w.len() == 3)
            &&& (w[0] == b'm' ==> w[1] != b'a') && (w[0] == b'd' ==> w[1] != b'e')
            &&& (w == seq![b's',b'h',b'l'] <==> i == 5)
            &&& (w == seq![b's',b'h',b'r'] <==> i == 6)
            &&& (w == seq![b'x',b'o',b'r'] <==> i == 9)
        }),
{
    let (name, expr) = WORD_RULES@[i];
    if i == 0 { reveal_strlit("plus"); reveal_strlit("a.wrapping_add(b)"); ascii_len(name); ascii_len(expr); }
    else if i == 1 { reveal_strlit("minus"); reveal_strlit("a.wrapping_sub(b)"); ascii_len(name); ascii_len(expr); }
    else if i == 2 { reveal_strlit("times"); reveal_strlit("a.wrapping_mul(b)"); ascii_len(name); ascii_len(expr); }
    else if i == 3 { reveal_strlit("div"); reveal_strlit("a/b"); ascii_len(name); ascii_len(expr); }
    else if i == 4 { reveal_strlit("rem"); reveal_strlit("a%b"); ascii_len(name); ascii_len(expr); }
    else if i == 5 { reveal_strlit("shl"); reveal_strlit("if b<64 {a<<(b as u32)}else{0}"); ascii_len(name); ascii_len(expr); }
    else if i == 6 { reveal_strlit("shr"); reveal_strlit("if b<64 {a>>(b as u32)}else{0}"); ascii_len(name); ascii_len(expr); }
    else if i == 7 { reveal_strlit("meet"); reveal_strlit("a&b"); ascii_len(name); ascii_len(expr); }
    else if i == 8 { reveal_strlit("or"); reveal_strlit("a|b"); ascii_len(name); ascii_len(expr); }
    else if i == 9 { reveal_strlit("xor"); reveal_strlit("a^b"); ascii_len(name); ascii_len(expr); }
    else if i == 10 { reveal_strlit("eq"); reveal_strlit("if a==b {1u64}else{0u64}"); ascii_len(name); ascii_len(expr); }
    else { reveal_strlit("lt"); reveal_strlit("if a<b {1u64}else{0u64}"); ascii_len(name); ascii_len(expr); }
    if i == 0 { assert(ext_equal(name.spec_bytes(),seq![b'p',b'l',b'u',b's'])); }
    if i == 1 { assert(ext_equal(name.spec_bytes(),seq![b'm',b'i',b'n',b'u',b's'])); }
    if i == 5 { assert(ext_equal(name.spec_bytes(),seq![b's',b'h',b'l'])); }
    if i == 6 { assert(ext_equal(name.spec_bytes(),seq![b's',b'h',b'r'])); }
    if i == 9 { assert(ext_equal(name.spec_bytes(),seq![b'x',b'o',b'r'])); }
    if i == 7 { assert(ext_equal(name.spec_bytes(),seq![b'm',b'e',b'e',b't'])); }
    if i == 11 { assert(ext_equal(name.spec_bytes(),seq![b'l',b't'])); }
}

pub proof fn numeric_row(i: usize)
    requires i <= 11,
    ensures PRIMITIVES@.len() == 28,
        PRIMITIVES@[i as int].1 == 2 && PRIMITIVES@[i as int].2 == 1,
{
    assert(0 <= i < 12);
}

pub proof fn drop_row()
    ensures PRIMITIVES@.len() == 28, PRIMITIVES@[22].1 == 1 && PRIMITIVES@[22].2 == 0,
{}

pub proof fn fail_row()
    ensures PRIMITIVES@.len() == 28, PRIMITIVES@[23].1 == 1 && PRIMITIVES@[23].2 == 0,
{}

pub proof fn save_row()
    ensures PRIMITIVES@.len() == 28, PRIMITIVES@[24].1 == 2 && PRIMITIVES@[24].2 == 0,
{}

pub proof fn mode_row()
    ensures PRIMITIVES@.len() == 28, PRIMITIVES@[27].1 == 0 && PRIMITIVES@[27].2 == 1,
{}

pub proof fn raw_rows()
    ensures
        PRIMITIVES@.len() == 28,
        PRIMITIVES@[25].1 == 4 && PRIMITIVES@[25].2 == 1,
        PRIMITIVES@[26].1 == 4 && PRIMITIVES@[26].2 == 1,
{}

pub proof fn buffer_rows()
    ensures
        PRIMITIVES@.len() == 28,
        PRIMITIVES@[12].1 == 0 && PRIMITIVES@[12].2 == 1,
        PRIMITIVES@[13].1 == 1 && PRIMITIVES@[13].2 == 1,
        PRIMITIVES@[14].1 == 2 && PRIMITIVES@[14].2 == 1,
        PRIMITIVES@[15].1 == 3 && PRIMITIVES@[15].2 == 0,
        PRIMITIVES@[16].1 == 2 && PRIMITIVES@[16].2 == 0,
        PRIMITIVES@[17].1 == 2 && PRIMITIVES@[17].2 == 0,
        PRIMITIVES@[18].1 == 2 && PRIMITIVES@[18].2 == 0,
        PRIMITIVES@[19].1 == 3 && PRIMITIVES@[19].2 == 1,
        PRIMITIVES@[20].1 == 2 && PRIMITIVES@[20].2 == 1,
        PRIMITIVES@[21].1 == 2 && PRIMITIVES@[21].2 == 0,
{}

/// Exact historical scalar expression for each binary postfix primitive.
pub open spec fn word_spelling(op: usize) -> &'static str {
    match op {
        0 => "a.wrapping_add(b)",
        1 => "a.wrapping_sub(b)",
        2 => "a.wrapping_mul(b)",
        3 => "a/b",
        4 => "a%b",
        5 => "if b<64 {a<<(b as u32)}else{0}",
        6 => "if b<64 {a>>(b as u32)}else{0}",
        7 => "a&b",
        8 => "a|b",
        9 => "a^b",
        10 => "if a==b {1u64}else{0u64}",
        11 => "if a<b {1u64}else{0u64}",
        _ => "",
    }
}
}

pub struct WordLowering {
    pub left: usize,
    pub right: usize,
    pub expression: &'static str,
}

/// The stack's penultimate word is a, its last word is b, and the result
/// replaces a. The pair of input and output slots is independent of the values.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() <==> op < WORD_RULES.len() && depth >= 2,
        out.is_some() ==> {
            let rule = out.unwrap();
            &&& rule.left as int + 2 == depth
            &&& rule.right as int + 1 == depth
            &&& rule.expression == word_spelling(op)
        },
))]
pub fn word_lowering(op: usize, depth: usize) -> Option<WordLowering> {
    if op >= WORD_RULES.len() || depth < 2 {
        return None;
    }
    Some(WordLowering {
        left: depth - 2,
        right: depth - 1,
        expression: WORD_RULES[op].1,
    })
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn word_result(op: usize, a: u64, b: u64, out: u64) -> bool {
    &&& op <= 11 && ((op != 3 && op != 4) || b != 0)
    &&& op == 0 ==> out as int == (a as int + b as int) % 0x10000000000000000
    &&& op == 1 ==> out as int == (a as int - b as int) % 0x10000000000000000
    &&& op == 2 ==> out as int == (a as int * b as int) % 0x10000000000000000
    &&& op == 3 ==> out == a / b
    &&& op == 4 ==> out == a % b
    &&& op == 5 ==> out == if b < 64 { a << b } else { 0u64 }
    &&& op == 6 ==> out == if b < 64 { a >> b } else { 0u64 }
    &&& op == 7 ==> out == a & b
    &&& op == 8 ==> out == a | b
    &&& op == 9 ==> out == a ^ b
    &&& op == 10 ==> out == if a == b { 1u64 } else { 0u64 }
    &&& op == 11 ==> out == if a < b { 1u64 } else { 0u64 }
}
}

/// Compute the procedure word result before constructing the K5 witness.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() <==> op <= 11 && ((op != 3 && op != 4) || b != 0),
        r.is_some() ==> word_result(op, a, b, r.unwrap()),
))]
pub fn word_binary(op: usize, a: u64, b: u64) -> Option<u64> {
    if (op == 3 || op == 4) && b == 0 {
        return None;
    }
    Some(word_rules!(execute_word_rule, op, a, b))
}

/// The value stack is shared by all active calls. A suspended caller must
/// leave room for its one return word after transferring its arguments.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() <==> (1 <= depth < 128
        && prefix as int <= (depth as int - 1) * 127
        && args <= local <= 128 && local as int - args < 128),
        out.is_some() ==> {
            &&& out.unwrap() as int + args == prefix as int + local
            &&& out.unwrap() as int <= depth as int * 127
            &&& out.unwrap() as int + 128 <= 16384
            &&& out.unwrap() as int + 1 <= prefix as int + 128
        },
))]
pub fn call_prefix(depth: usize, prefix: usize, local: usize, args: usize) -> Option<usize> {
    if depth == 0 || depth >= 128 || prefix > (depth - 1) * 127 || local > 128 {
        return None;
    }
    let kept = crate::charge(local, args)?;
    if kept >= 128 {
        return None;
    }
    Some(prefix + kept)
}

pub const LET_A: &[u8; 7] = b"let a=s";
pub const LET_B: &[u8; 8] = b";let b=s";
pub const LET_RESULT: &[u8; 6] = b";let s";

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn machine_local_is_set(op: crate::control::Local) -> bool {
    match op {
        crate::control::Local::Set(_) => true,
        _ => false,
    }
}

pub open spec fn machine_local_bytes(op: crate::control::Local, depth: usize, next: usize) -> Seq<u8> {
    use crate::business_render::decimal;
    match op {
        crate::control::Local::Push(word) =>
            b"let s"@ + decimal(depth as u64) + b"="@ + decimal(word) + b"u64;\n"@,
        crate::control::Local::Get(slot) =>
            b"let s"@ + decimal(depth as u64) + b"=r"@
                + decimal(slot as u64) + b";\n"@,
        crate::control::Local::Set(slot) =>
            b"r"@ + decimal(slot as u64) + b"=s"@ + decimal(next as u64) + b";\n"@,
    }
}
}

/// Render one scalar instruction with the parser's operand stack convention.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() <==> depth <= limit
            && (if machine_local_is_set(op) { depth > 0 } else { depth < limit }),
        result.is_some() ==> result.unwrap() as int ==
            if machine_local_is_set(op) { depth as int - 1 } else { depth as int + 1 },
        ext_equal(final(out)@, match result {
            Some(next) => old(out)@ + machine_local_bytes(op, depth, next),
            None => old(out)@,
        }),
))]
pub fn append_machine_local(
    out: &mut alloc::vec::Vec<u8>, op: crate::control::Local, depth: usize, limit: usize,
) -> Option<usize> {
    use crate::business_render::{append, write_decimal};
    use crate::control::{local_effect, Local};
    if depth > limit {
        return None;
    }
    let (take, give) = local_effect(op);
    let next = stack_after(depth, take, give, limit)?;
    match op {
        Local::Push(value) => {
            append(out, b"let s");
            write_decimal(out, depth as u64);
            append(out, b"=");
            write_decimal(out, value);
            append(out, b"u64;\n");
        }
        Local::Get(slot) => {
            append(out, b"let s");
            write_decimal(out, depth as u64);
            append(out, b"=r");
            write_decimal(out, slot as u64);
            append(out, b";\n");
        }
        Local::Set(slot) => {
            append(out, b"r");
            write_decimal(out, slot as u64);
            append(out, b"=s");
            write_decimal(out, next as u64);
            append(out, b";\n");
        }
    }
    Some(next)
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn machine_arguments(start: int, end: int) -> Seq<u8>
    decreases end - start,
{
    if start >= end {
        Seq::empty()
    } else {
        machine_arguments(start, end - 1)
            + b"s"@ + crate::business_render::decimal((end - 1) as u64) + b","@
    }
}

pub open spec fn machine_call_head(name: Seq<u8>, start: usize) -> Seq<u8> {
    b"let s"@ + crate::business_render::decimal(start as u64) + b"="@ + name + b"("@
}
}

/// Render the parser-selected function and the contiguous argument slots it consumes.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() <==> args <= depth <= limit && depth as int - args < limit,
        result.is_some() ==> result.unwrap() as int == depth as int - args + 1,
        ext_equal(final(out)@, match result {
            Some(next) => old(out)@ + machine_call_head(name@, (next - 1) as usize)
                + machine_arguments(next as int - 1, depth as int) + b");\n"@,
            None => old(out)@,
        }),
))]
pub fn append_machine_call(
    out: &mut alloc::vec::Vec<u8>,
    name: &[u8],
    depth: usize,
    args: usize,
    limit: usize,
) -> Option<usize> {
    use crate::business_render::{append, write_decimal};
    if depth > limit {
        return None;
    }
    let next = stack_after(depth, args, 1, limit)?;
    let start = next - 1;
    append(out, b"let s");
    write_decimal(out, start as u64);
    append(out, b"=");
    append(out, name);
    append(out, b"(");
    let mut slot = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start <= slot <= depth,
            out@ == old(out)@ + machine_call_head(name@, start)
                + machine_arguments(start as int, slot as int),
        decreases depth - slot,
    ))]
    while slot < depth {
        append(out, b"s");
        write_decimal(out, slot as u64);
        append(out, b",");
        slot += 1;
    }
    append(out, b");\n");
    Some(next)
}

/// Append one binary instruction to the exact byte stream later compared with
/// the generated prefix. Both reading a and writing the result use left.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(out)@ == old(out)@
        + LET_A@ + crate::business_render::decimal(left as u64)
        + LET_B@ + crate::business_render::decimal(right as u64)
        + LET_RESULT@ + crate::business_render::decimal(left as u64)
        + seq![b'='] + expression@ + seq![b';', b'\n'],
))]
pub fn append_word_instruction(
    out: &mut alloc::vec::Vec<u8>,
    left: usize,
    right: usize,
    expression: &[u8],
) {
    use crate::business_render::{append, write_decimal};
    append(out, LET_A);
    write_decimal(out, left as u64);
    append(out, LET_B);
    write_decimal(out, right as u64);
    append(out, LET_RESULT);
    write_decimal(out, left as u64);
    out.push(b'=');
    append(out, expression);
    out.push(b';');
    out.push(b'\n');
}

// Only the single-line annotation syntax used by the pinned runtime is erased.
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn nesting(bytes: Seq<u8>, n: nat, open: u8, close: u8) -> int
    decreases n,
{
    if n == 0 { 0 } else {
        nesting(bytes, (n - 1) as nat, open, close)
        + if bytes[n - 1] == open { 1int } else if bytes[n - 1] == close { -1int } else { 0int }
    }
}

pub open spec fn plain_token(b: u8) -> bool {
    32 <= b <= 126 && b != 34 && b != 39 && b != 47 && b != 92 && b != 35
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> {
        &&& bytes.len() >= 2
        &&& bytes[0] == open && bytes[bytes.len() - 1] == close
        &&& nesting(bytes@, bytes@.len(), open, close) == 0
        &&& forall |j: int| 0 < j < bytes.len() ==>
            #[trigger] nesting(bytes@, j as nat, open, close) > 0
        &&& forall |j: int| 0 <= j < bytes.len() ==> plain_token(#[trigger] bytes@[j])
    },
))]
pub fn single_annotation(bytes: &[u8], open: u8, close: u8) -> bool {
    if bytes.len() < 2 || open == close || bytes[0] != open || bytes[bytes.len() - 1] != close {
        return false;
    }
    let mut depth = 0usize;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), depth <= i, open != close,
            depth == nesting(bytes@, i as nat, open, close),
            forall |j: int| 0 < j < i ==> #[trigger] nesting(bytes@, j as nat, open, close) > 0,
            forall |j: int| 0 <= j < i ==> plain_token(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if i > 0 && depth == 0 {
            return false;
        }
        let b = bytes[i];
        if b < 32 || b > 126 || matches!(b, b'"' | b'\'' | b'/' | b'\\' | b'#') {
            return false;
        }
        if b == open {
            depth += 1;
        } else if b == close {
            if depth == 0 {
                return false;
            }
            depth -= 1;
        }
        i += 1;
    }
    depth == 0
}

#[derive(Clone, Copy, Debug)]
pub struct RuntimeMark {
    pub line: usize,
    pub start: usize,
}

pub const RUNTIME_MARKERS: [&str; 19] = [
    "impl H{\n", "fn tick(", "fn p(", "fn take(", "fn charge(",
    "fn fresh(", "fn text(", "fn io_check(", "fn read_into(", "fn handle(",
    "fn stream_slot(", "fn append(", "fn cut_data(", "fn pack(",
    "fn filename(", "fn save_file(", "fn binary(", "fn op(", "fn publish(",
];

#[cfg(verus_keep_ghost)]
verus! {
spec fn starts_at(input: Seq<u8>, at: int, end: int, word: Seq<u8>) -> bool {
    &&& 0 <= at <= at + word.len() <= end <= input.len()
    &&& input.subrange(at, at + word.len()) == word
}

pub closed spec fn checked_marks(prefix: Seq<u8>, marks: Seq<RuntimeMark>) -> bool {
    &&& 18 <= marks.len() <= 19
    &&& forall |i: int| 0 <= i < marks.len() ==> {
        let mark = #[trigger] marks[i];
        &&& 0 < mark.line <= mark.start + 1
        &&& 0 <= mark.start < prefix.len()
        &&& mark.start > 0 ==> prefix[mark.start - 1] == b'\n'
        &&& starts_at(prefix, mark.start as int, prefix.len() as int, RUNTIME_MARKERS@[i].spec_bytes())
    }
}

proof fn extend_mark(prefix: Seq<u8>, old: Seq<RuntimeMark>, new: Seq<RuntimeMark>, offset: int, row: int)
    requires 0 <= offset < prefix.len(), 0 < row <= offset + 1,
        offset > 0 ==> prefix[offset - 1] == b'\n',
        old.len() < 19, new.len() == old.len() + 1,
        new.take(old.len() as int) == old,
        new.last().start == offset && new.last().line == row,
        starts_at(prefix, offset, prefix.len() as int, RUNTIME_MARKERS@[old.len() as int].spec_bytes()),
        forall |i: int| 0 <= i < old.len() ==> {
            let mark = #[trigger] old[i];
            &&& 0 < mark.line <= mark.start + 1
            &&& 0 <= mark.start < prefix.len()
            &&& mark.start > 0 ==> prefix[mark.start - 1] == b'\n'
            &&& starts_at(prefix, mark.start as int, prefix.len() as int, RUNTIME_MARKERS@[i].spec_bytes())
        },
    ensures forall |i: int| 0 <= i < new.len() ==> {
        let mark = #[trigger] new[i];
        &&& 0 < mark.line <= mark.start + 1
        &&& 0 <= mark.start < prefix.len()
        &&& mark.start > 0 ==> prefix[mark.start - 1] == b'\n'
        &&& starts_at(prefix, mark.start as int, prefix.len() as int, RUNTIME_MARKERS@[i].spec_bytes())
    },
{
    assert forall |i: int| 0 <= i < new.len() implies {
        let mark = #[trigger] new[i];
        &&& 0 < mark.line <= mark.start + 1
        &&& 0 <= mark.start < prefix.len()
        &&& mark.start > 0 ==> prefix[mark.start - 1] == b'\n'
        &&& starts_at(prefix, mark.start as int, prefix.len() as int, RUNTIME_MARKERS@[i].spec_bytes())
    } by {
        if i < old.len() { assert(new[i] == old[i]); }
        else { assert(new[i] == new.last()); }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires from < prefix.len(),
    ensures from < result <= prefix.len(),
        result < prefix.len() ==> prefix@[result - 1] == b'\n',
        forall |i: int| from <= i < result - 1 ==> #[trigger] prefix@[i] != b'\n',
))]
fn line_end(prefix: &[u8], from: usize) -> usize {
    let mut pos = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant from <= pos <= prefix.len(), from < prefix.len(),
            forall |i: int| from <= i < pos ==> #[trigger] prefix@[i] != b'\n',
        decreases prefix.len() - pos,
    ))]
    while pos < prefix.len() && prefix[pos] != b'\n' {
        pos += 1;
    }
    if pos < prefix.len() { pos + 1 } else { pos }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires from < end <= prefix.len(),
    ensures result.is_some() ==> {
        let i = result.unwrap();
        &&& i < 19
        &&& starts_at(prefix@, from as int, end as int, RUNTIME_MARKERS@[i as int].spec_bytes())
    },
))]
fn marker_on_line(prefix: &[u8], from: usize, end: usize) -> Option<usize> {
    let mut index = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant index <= 19, from < end <= prefix.len(),
        decreases 19 - index,
    ))]
    while index < 19 {
        let label = RUNTIME_MARKERS[index].as_bytes();
        if label.len() <= end - from
            && first_difference(label, &prefix[from..from + label.len()]).is_none() {
            return Some(index);
        }
        index += 1;
    }
    None
}

/// The error is the byte of the first unexpected marker, or EOF if required markers are missing.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> checked_marks(prefix@, result.unwrap()@),
        result.is_err() ==> result.unwrap_err() <= prefix.len(),
))]
pub fn scan_runtime_markers(prefix: &[u8]) -> Result<Vec<RuntimeMark>, usize> {
    let mut positions = Vec::new();
    let mut offset = 0;
    let mut row = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant offset <= prefix.len(), row <= offset, positions.len() <= 19,
            0 < offset < prefix.len() ==> prefix@[offset - 1] == b'\n',
            forall |i: int| 0 <= i < positions.len() ==> {
                let mark = #[trigger] positions@[i];
                &&& 0 < mark.line <= mark.start + 1
                &&& 0 <= mark.start < prefix.len()
                &&& mark.start > 0 ==> prefix@[mark.start - 1] == b'\n'
                &&& starts_at(prefix@, mark.start as int, prefix.len() as int, RUNTIME_MARKERS@[i].spec_bytes())
            },
        decreases prefix.len() - offset,
    ))]
    while offset < prefix.len() {
        let end = line_end(prefix, offset);
        if let Some(index) = marker_on_line(prefix, offset, end) {
            if index != positions.len() { return Err(offset); }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before = positions@; }
            positions.push(RuntimeMark { line: row + 1, start: offset });
            #[cfg(verus_keep_ghost)]
            vstd::prelude::proof! {
                assert(prefix@.subrange(offset as int, offset + RUNTIME_MARKERS@[index as int].spec_bytes().len())
                    == RUNTIME_MARKERS@[index as int].spec_bytes());
                assert(positions@.take(before.len() as int) == before);
                extend_mark(prefix@, before, positions@, offset as int, row + 1);
            }
        }
        row += 1;
        offset = end;
    }
    if positions.len() < 18 { return Err(offset); }
    Ok(positions)
}

pub enum LaunchSectionFault {
    Publish { end: usize, first: usize },
    Launch { start: usize, end: usize, first: usize },
}

pub const LAUNCH_HEAD: &str = "fn launch(&mut self,entry:fn(&mut H),)->u64{\n";
pub const ENTRY_CALL: &str = "entry(self);\n";
pub const LAUNCH_CALL: &str = "h.launch(entry);\n";

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn runtime_line_at(text: Seq<u8>, line: Seq<u8>, at: int) -> bool {
    &&& 0 <= at <= at + line.len() <= text.len()
    &&& (at == 0 || text[at - 1] == b'\n')
    &&& text.subrange(at, at + line.len()) == line
}

pub open spec fn sole_runtime_line(text: Seq<u8>, line: Seq<u8>, at: int) -> bool {
    &&& runtime_line_at(text, line, at)
    &&& forall |i: int| #[trigger] runtime_line_at(text, line, i) ==> i == at
}

/// The two spellings each occupy a unique line in the approved text.
/// The relation describes bytes and offsets, with Rust binding checked separately.
pub open spec fn native_entry_shape(
    launch: Seq<u8>, run: Seq<u8>, entry_call: int, launch_call: int,
) -> bool {
    let head = crate::business_runtime::RUN_HEAD.spec_bytes();
    let tail = crate::business_runtime::RUN_TAIL.spec_bytes();
    let launch_head = LAUNCH_HEAD.spec_bytes();
    &&& launch_head.len() <= launch.len()
    &&& launch.take(launch_head.len() as int) == launch_head
    &&& head.len() + tail.len() <= run.len()
    &&& run.take(head.len() as int) == head
    &&& run.skip(run.len() - tail.len()) == tail
    &&& launch_call == run.len() - tail.len() + 3
    &&& sole_runtime_line(launch, ENTRY_CALL.spec_bytes(), entry_call)
    &&& sole_runtime_line(run, LAUNCH_CALL.spec_bytes(), launch_call)
}

pub open spec fn native_entry_projected(launch: Seq<u8>, run: Seq<u8>) -> bool {
    exists |entry: (usize, usize)| #[trigger]
        native_entry_shape(launch, run, entry.0 as int, entry.1 as int)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_some() ==> sole_runtime_line(text@, line@, result.unwrap() as int),
))]
fn unique_runtime_line(text: &[u8], line: &[u8]) -> Option<usize> {
    if line.is_empty() || line.len() > text.len() {
        return None;
    }
    let mut at = 0;
    let mut found: Option<usize> = None;
    let last = text.len() - line.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant line.len() > 0, at <= last + 1, last + line.len() == text.len(),
            found.is_some() ==> found.unwrap() < at
                && runtime_line_at(text@, line@, found.unwrap() as int),
            forall |i: int| i < at && #[trigger] runtime_line_at(text@, line@, i) ==>
                found.is_some() && i == found.unwrap(),
        decreases last + 1 - at,
    ))]
    while at <= last {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost previous = found; }
        if (at == 0 || text[at - 1] == b'\n')
            && first_difference(line, &text[at..at + line.len()]).is_none()
        {
            if found.is_some() {
                return None;
            }
            found = Some(at);
        }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(runtime_line_at(text@, line@, at as int) <==> found == Some(at));
            assert forall |i: int| i <= at && #[trigger] runtime_line_at(text@, line@, i)
                implies found.is_some() && i == found.unwrap() by {
                if i < at {
                    assert(previous.is_some());
                    assert(found == previous);
                }
            }
        }
        at += 1;
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof! {
        if let Some(candidate) = found {
            assert forall |i: int| #[trigger] runtime_line_at(text@, line@, i)
                implies i == candidate by {
                assert(i <= last);
            }
        }
    }
    found
}

/// Recognize the original entry and constructor calls in the approved text.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() ==> native_entry_shape(launch@, run@,
        out.unwrap().0 as int, out.unwrap().1 as int),
))]
pub(crate) fn native_entry_offsets(launch: &[u8], run: &[u8]) -> Option<(usize, usize)> {
    let launch_head = LAUNCH_HEAD.as_bytes();
    let run_head = crate::business_runtime::RUN_HEAD.as_bytes();
    let run_tail = crate::business_runtime::RUN_TAIL.as_bytes();
    if launch.len() < launch_head.len() || run.len() < run_head.len()
        || run.len() - run_head.len() < run_tail.len()
    {
        return None;
    }
    let tail = run.len() - run_tail.len();
    if first_difference(launch_head, &launch[..launch_head.len()]).is_some()
        || first_difference(run_head, &run[..run_head.len()]).is_some()
        || first_difference(run_tail, &run[tail..]).is_some()
    {
        return None;
    }
    let entry_call = unique_runtime_line(launch, ENTRY_CALL.as_bytes())?;
    let launch_call = unique_runtime_line(run, LAUNCH_CALL.as_bytes())?;
    if launch_call.checked_sub(tail) != Some(3) {
        return None;
    }
    Some((entry_call, launch_call))
}

/// Compare publication and launch in their original order on the same prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires start <= prefix.len(),
    ensures match result {
        Ok(run) => {
            &&& start <= start + publish.len() <= run <= prefix.len()
            &&& prefix@.subrange(start as int, start + publish.len() as int) == publish@
            &&& prefix@.subrange(start + publish.len() as int, run as int) == launch@
        },
        Err(LaunchSectionFault::Publish { end, first }) => {
            &&& start <= end <= prefix.len()
            &&& first <= publish.len() && first <= end - start
        },
        Err(LaunchSectionFault::Launch { start: launch_start, end, first }) => {
            &&& start <= launch_start <= end <= prefix.len()
            &&& prefix@.subrange(start as int, launch_start as int) == publish@
            &&& first <= launch.len() && first <= end - launch_start
        },
    },
))]
pub fn compare_launch_sections(
    prefix: &[u8], start: usize, publish: &[u8], launch: &[u8],
) -> Result<usize, LaunchSectionFault> {
    let publish_end = start + publish.len().min(prefix.len() - start);
    let launch_start = match compare_next(prefix, start, publish_end, publish) {
        Ok(next) => next,
        Err(first) => return Err(LaunchSectionFault::Publish { end: publish_end, first }),
    };

    let launch_end = launch_start + launch.len().min(prefix.len() - launch_start);
    let run = match compare_next(prefix, launch_start, launch_end, launch) {
        Ok(next) => next,
        Err(first) => return Err(LaunchSectionFault::Launch {
            start: launch_start, end: launch_end, first,
        }),
    };
    Ok(run)
}

/// Marker indices at the beginning of each modeled method and of publication.
pub const RUNTIME_METHOD_MARKERS: [usize; 15] = [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18];

pub enum RuntimeMethodFault {
    Boundary(usize),
    Bytes { method: usize, line: usize, start: usize, end: usize, first: usize },
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn runtime_method_boundary(prefix: Seq<u8>, marks: Seq<RuntimeMark>, method: int) -> int {
    let index = RUNTIME_METHOD_MARKERS@[method] as int;
    if index < marks.len() { marks[index].start as int } else { prefix.len() as int }
}

/// Each successful comparison binds the checked bytes to the expected
/// projection supplied for that method.
pub open spec fn runtime_method_matched(
    prefix: Seq<u8>, marks: Seq<RuntimeMark>, expected: Seq<String>, method: int,
) -> bool {
    let start = runtime_method_boundary(prefix, marks, method);
    let end = runtime_method_boundary(prefix, marks, method + 1);
    &&& 0 <= start <= end <= prefix.len()
    &&& prefix.subrange(start, end) == vstd::utf8::encode_utf8(expected[method]@)
}
}

/// Check the fourteen modeled methods in their original order. If publication
/// has no marker, use EOF as the end of the preceding method.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires checked_marks(prefix@, marks@),
    ensures match out {
        Ok(end) => end <= prefix.len()
            && end as int == runtime_method_boundary(prefix@, marks@, 14)
            && (forall |i: int| 0 <= i < 14 ==>
                #[trigger] runtime_method_matched(prefix@, marks@, expected@, i)),
        Err(RuntimeMethodFault::Boundary(at)) => at <= prefix.len(),
        Err(RuntimeMethodFault::Bytes { method, line, start, end, first }) => {
            &&& method < 14 && start <= end <= prefix.len()
            &&& line == marks[RUNTIME_METHOD_MARKERS@[method as int] as int].line
            &&& start as int == runtime_method_boundary(prefix@, marks@, method as int)
            &&& end as int == runtime_method_boundary(prefix@, marks@, method as int + 1)
            &&& first <= vstd::utf8::encode_utf8(expected@[method as int]@).len()
                && first <= end - start
            &&& forall |i: int| 0 <= i < method ==>
                #[trigger] runtime_method_matched(prefix@, marks@, expected@, i)
        },
    }
))]
pub fn compare_runtime_methods(
    prefix: &[u8], marks: &[RuntimeMark], expected: &[String; 14],
) -> Result<usize, RuntimeMethodFault> {
    let mut start = marks[RUNTIME_METHOD_MARKERS[0]].start;
    let mut method = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant method <= 14,
            checked_marks(prefix@, marks@),
            start <= prefix.len(),
            start as int == runtime_method_boundary(prefix@, marks@, method as int),
            forall |i: int| 0 <= i < method ==>
                #[trigger] runtime_method_matched(prefix@, marks@, expected@, i),
        decreases 14 - method,
    ))]
    while method < 14 {
        let index = RUNTIME_METHOD_MARKERS[method + 1];
        let end = if index < marks.len() { marks[index].start } else { prefix.len() };
        if end < start {
            return Err(RuntimeMethodFault::Boundary(end));
        }
        let body = expected[method].as_str().as_bytes();
        let next = match compare_next(prefix, start, end, body) {
            Ok(next) => next,
            Err(first) => return Err(RuntimeMethodFault::Bytes {
                method, line: marks[RUNTIME_METHOD_MARKERS[method]].line, start, end, first,
            }),
        };
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! {
            assert(next == end);
            assert(runtime_method_boundary(prefix@, marks@, method as int + 1) == end);
            assert(runtime_method_matched(prefix@, marks@, expected@, method as int));
            assert forall |i: int| 0 <= i <= method implies
                #[trigger] runtime_method_matched(prefix@, marks@, expected@, i) by {
                if i < method {
                    assert(runtime_method_matched(prefix@, marks@, expected@, i));
                }
            }
        }
        start = next;
        method += 1;
    }
    Ok(start)
}
