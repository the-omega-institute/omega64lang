use vstd::prelude::*;

verus! {

pub open spec fn digit(b: u8) -> bool {
    48 <= b <= 57 || 97 <= b <= 102
}

pub fn checkout_oid(bytes: &[u8]) -> (ok: bool)
    ensures ok == ((bytes.len() == 40 || bytes.len() == 64)
        && forall|i: int| 0 <= i < bytes.len() ==> digit(#[trigger] bytes@[i])),
{
    if bytes.len() != 40 && bytes.len() != 64 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==> digit(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    {
        if hex(bytes[i]).is_none() { return false; }
        i += 1;
    }
    true
}

pub open spec fn nibble(b: u8) -> int {
    if b <= 57 { b as int - 48 } else { b as int - 87 }
}

fn hex(b: u8) -> (r: Option<u8>)
    ensures r.is_some() == digit(b),
        r.is_some() ==> r.unwrap() == nibble(b) && r.unwrap() <= 15,
{
    if b >= 48 && b <= 57 { Some(b - 48) }
    else if b >= 97 && b <= 102 { Some(b - 87) }
    else { None }
}

pub fn escaped_byte(slash: u8, x: u8, hi: u8, lo: u8) -> (r: Option<u8>)
    ensures r.is_some() == (slash == 92 && x == 120 && digit(hi) && digit(lo)),
        r.is_some() ==> r.unwrap() == nibble(hi) * 16 + nibble(lo),
{
    if slash != 92 || x != 120 { return None; }
    match (hex(hi), hex(lo)) {
        (Some(h), Some(l)) => Some(h * 16 + l),
        _ => None,
    }
}

pub open spec fn valid_escape(bytes: Seq<u8>, i: int) -> bool {
    bytes[i] == 92 && bytes[i+1] == 120 && digit(bytes[i+2]) && digit(bytes[i+3])
}

pub fn decode_escapes(bytes: &[u8]) -> (r: Option<Vec<u8>>)
    ensures r.is_some() == (bytes.len() % 4 == 0 && forall|j: int| 0 <= j < bytes.len()/4
        ==> #[trigger] valid_escape(bytes@, 4*j)),
        r.is_some() ==> r.unwrap().len() == bytes.len()/4,
        r.is_some() ==> forall|j: int| 0 <= j < r.unwrap().len()
          ==> #[trigger] r.unwrap()@[j] == nibble(bytes@[4*j+2])*16 + nibble(bytes@[4*j+3]),
{
    if bytes.len() % 4 != 0 { return None; }
    let mut result = Vec::new();
    let mut j: usize = 0;
    while j < bytes.len()/4
        invariant j <= bytes.len()/4, result.len() == j, bytes.len() % 4 == 0,
            forall|k: int| 0 <= k < j ==> #[trigger] valid_escape(bytes@, 4*k),
            forall|k: int| 0 <= k < j ==> #[trigger] result@[k] ==
                nibble(bytes@[4*k+2])*16 + nibble(bytes@[4*k+3]),
        decreases bytes.len()/4 - j,
    {
        let i = 4*j;
        match escaped_byte(bytes[i], bytes[i+1], bytes[i+2], bytes[i+3]) {
            Some(b) => {
                assert(valid_escape(bytes@, 4*j as int));
                result.push(b);
            }
            None => {
                assert(!valid_escape(bytes@, 4*j as int));
                return None;
            }
        }
        j += 1;
    }
    Some(result)
}

pub fn descriptor(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len()
        ==> 48 <= #[trigger] bytes@[i] <= 57),
{
    let mut index = 0;
    while index < bytes.len()
        invariant index <= bytes.len(),
            forall|i: int| 0 <= i < index ==> 48 <= #[trigger] bytes@[i] <= 57,
        decreases bytes.len() - index,
    {
        let b = bytes[index];
        if b < 48 || b > 57 { return false; }
        index += 1;
    }
    bytes.len() > 0
}

#[derive(Debug, PartialEq, Eq)]
pub enum Role { Ignore, Driver, Launcher, Linker }

pub fn execution_role(zero: bool, wrapped: bool, raw: bool, helper: bool) -> (role: Role)
    ensures (role is Driver) == (zero && wrapped),
        (role is Launcher) == (zero && !wrapped && raw && helper),
        (role is Linker) == (zero && !wrapped && raw && !helper),
        (role is Ignore) == (!zero || (!wrapped && !raw)),
{
    if !zero { Role::Ignore }
    else if wrapped { Role::Driver }
    else if !raw { Role::Ignore }
    else if helper { Role::Launcher }
    else { Role::Linker }
}

pub fn exactly_one(observed: usize) -> (accepted: bool)
    ensures accepted == (observed == 1),
{
    observed == 1
}

pub fn retained_missing(not_found: bool, in_stage: bool) -> (ok: bool)
    ensures ok == (not_found && in_stage),
{
    not_found && in_stage
}

pub fn replacement_digit(first: u8) -> (other: u8)
    ensures other != first, other == if first == 48 { 49int } else { 48int },
{
    if first == 48 { 49 } else { 48 }
}

}
