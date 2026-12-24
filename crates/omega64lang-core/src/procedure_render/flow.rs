//! Reachability and Rust emission for one audit rendering instruction.

use crate::control::{close_reach, BlockKind, Reach};
use crate::procedure::Kind;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use crate::control::fall_code;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// No loop remains in the suffix starting at this stack index.
pub open spec fn no_loop_from(blocks: Seq<Reach>, start: int) -> bool {
    forall |i: int| start <= i < blocks.len() ==> (#[trigger] blocks[i]).kind != BlockKind::Loop
}

/// The three frame errors of the audit renderer.
pub open spec fn missing_frame(blocks: Seq<Reach>, live: bool, kind: Kind) -> bool {
    match kind {
        Kind::Else(_) | Kind::End(_) => blocks.len() == 0,
        Kind::Break(_) => live && no_loop_from(blocks, 0),
        _ => false,
    }
}

/// One transition of the audit renderer, with the top of the stack last.
pub open spec fn step(
    before: Seq<Reach>, live: bool, kind: Kind, after: Seq<Reach>, emit: bool, next: bool,
) -> bool {
    match kind {
        Kind::If(_) | Kind::Loop => {
            let block_kind = if matches!(kind, Kind::Loop) { BlockKind::Loop } else { BlockKind::If };
            after == before.push(Reach { kind: block_kind, entry: live, fallthrough: false })
                && emit == live && next == live
        }
        Kind::Else(_) => {
            let top = before.last();
            before.len() > 0
                && after == before.update(before.len() - 1, Reach {
                    kind: BlockKind::Else, entry: top.entry, fallthrough: live,
                })
                && emit == top.entry && next == top.entry
        }
        Kind::End(_) => {
            let top = before.last();
            before.len() > 0 && after == before.drop_last()
                && emit == top.entry && next == (top.entry && fall_code(top, live))
        }
        Kind::Break(_) => {
            emit == live && !next && if live {
                exists |i: int| 0 <= i < before.len() && (#[trigger] before[i]).kind == BlockKind::Loop
                    && no_loop_from(before, i + 1)
                    && after == before.update(i, Reach {
                        kind: BlockKind::Loop, entry: before[i].entry, fallthrough: true,
                    })
            } else {
                after == before
            }
        }
        Kind::Return => after == before && emit == live && !next,
        Kind::Finish => after == before && emit && next == live,
        Kind::Local(_) | Kind::Call(_) | Kind::Op(_) | Kind::Text { .. } =>
            after == before && emit == live && next == live,
    }
}

}

/// Return whether to emit Rust for this instruction and the live bit for the next.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none() == missing_frame(old(blocks)@, live, kind),
        match out {
            Some((emit, next)) => step(old(blocks)@, live, kind, final(blocks)@, emit, next),
            None => final(blocks)@ == old(blocks)@,
        },
))]
pub fn advance(blocks: &mut Vec<Reach>, live: bool, kind: Kind) -> Option<(bool, bool)> {
    match kind {
        Kind::If(_) | Kind::Loop => {
            let block_kind = if matches!(kind, Kind::Loop) { BlockKind::Loop } else { BlockKind::If };
            blocks.push(Reach { kind: block_kind, entry: live, fallthrough: false });
            Some((live, live))
        }
        Kind::Else(_) => {
            let len = blocks.len();
            if len == 0 {
                return None;
            }
            // The host requires a frame here. The parser checks its kind.
            let top = blocks[len - 1];
            blocks[len - 1] = Reach { kind: BlockKind::Else, entry: top.entry, fallthrough: live };
            Some((top.entry, top.entry))
        }
        Kind::End(_) => {
            let Some(top) = blocks.pop() else { return None; };
            Some((top.entry, close_reach(top, live)))
        }
        Kind::Break(_) => {
            if !live {
                return Some((false, false));
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before = blocks@; }
            // Only the first loop found from the top receives the break.
            let mut i = blocks.len();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    live, matches!(kind, Kind::Break(_)), before == old(blocks)@,
                    blocks@ == before, i <= before.len(), no_loop_from(before, i as int),
                decreases i,
            ))]
            while i > 0 {
                i -= 1;
                let block = blocks[i];
                if let BlockKind::Loop = block.kind {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(before[i as int].kind == BlockKind::Loop);
                        assert(no_loop_from(before, i + 1));
                        assert(!no_loop_from(before, 0)) by {
                            if no_loop_from(before, 0) {
                                assert(before[i as int].kind != BlockKind::Loop);
                            }
                        }
                    }
                    blocks[i] = Reach { fallthrough: true, ..block };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(blocks@ == before.update(i as int, Reach {
                            kind: BlockKind::Loop, entry: before[i as int].entry, fallthrough: true,
                        }));
                        assert(step(before, live, kind, blocks@, true, false));
                    }
                    return Some((true, false));
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(no_loop_from(before, i as int));
                }
            }
            None
        }
        Kind::Return => Some((live, false)),
        Kind::Finish => Some((true, live)),
        Kind::Local(_) | Kind::Call(_) | Kind::Op(_) | Kind::Text { .. } => Some((live, live)),
    }
}
