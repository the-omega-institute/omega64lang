use vstd::prelude::*;

verus! {
#[derive(Clone, Copy)]
pub enum PublicCase { LinkTrace, Checkout, MissingAlias, DigestDrift, Selection, ProofFailure, Dependency }

pub(crate) fn same_bytes(a: &[u8], b: &[u8]) -> (equal: bool)
    ensures equal == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn same_text(a: &str, b: &str) -> (equal: bool)
    ensures equal == (a@ == b@),
{
    proof {
        vstd::utf8::encode_utf8_decode_utf8(a@);
        vstd::utf8::encode_utf8_decode_utf8(b@);
    }
    same_bytes(a.as_bytes(), b.as_bytes())
}

pub fn select(name: &str) -> (selected: Option<PublicCase>)
    ensures selected == if name@ == "test_observes_executed_linker_and_preserves_raw_outputs"@ { Some(PublicCase::LinkTrace) }
        else if name@ == "test_commit_comes_from_the_checkout_and_must_match_a_release_request"@ { Some(PublicCase::Checkout) }
        else if name@ == "test_records_when_the_release_has_no_compiler_alias"@ { Some(PublicCase::MissingAlias) }
        else if name@ == "test_checks_compiler_digest_drift_on_a_copy_of_the_declaration"@ { Some(PublicCase::DigestDrift) }
        else if name@ == "test_rejects_a_different_mise_selection_before_running_verus"@ { Some(PublicCase::Selection) }
        else if name@ == "test_retains_failed_proof_status_and_stderr"@ { Some(PublicCase::ProofFailure) }
        else if name@ == "test_disappearing_non_temporary_dependency_fails_observation"@ { Some(PublicCase::Dependency) }
        else { None },
{
    if same_text(name, "test_observes_executed_linker_and_preserves_raw_outputs") { Some(PublicCase::LinkTrace) }
    else if same_text(name, "test_commit_comes_from_the_checkout_and_must_match_a_release_request") { Some(PublicCase::Checkout) }
    else if same_text(name, "test_records_when_the_release_has_no_compiler_alias") { Some(PublicCase::MissingAlias) }
    else if same_text(name, "test_checks_compiler_digest_drift_on_a_copy_of_the_declaration") { Some(PublicCase::DigestDrift) }
    else if same_text(name, "test_rejects_a_different_mise_selection_before_running_verus") { Some(PublicCase::Selection) }
    else if same_text(name, "test_retains_failed_proof_status_and_stderr") { Some(PublicCase::ProofFailure) }
    else if same_text(name, "test_disappearing_non_temporary_dependency_fails_observation") { Some(PublicCase::Dependency) }
    else { None }
}
}
