use omega64lang_core::{changes, number};
#[test]
fn limits() {
    assert_eq!(number(b"18446744073709551615", 10), Some(u64::MAX));
    assert_eq!(number(b"18446744073709551616", 10), None);
    assert_eq!(number(b"fffFFFFFFFFFFFFF", 16), Some(u64::MAX));
    assert_eq!(number(b"10000000000000000", 16), None);
    for t in ["", "-1", "+1", " 1", "A", "_"] {
        assert_eq!(number(t.as_bytes(), 10), None);
    }
}
#[test]
fn columns() {
    for x in [0, 1, !0, 1 << 63] {
        for y in [0, 1, !0, 1 << 63] {
            assert_eq!(changes(x, y) ^ x, y);
        }
    }
}
