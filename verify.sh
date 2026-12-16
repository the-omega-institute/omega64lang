#!/bin/sh
set -eu
case "$#:${1-}" in
    1:--version) echo 'omega-verify 1'; exit 0 ;;
    0:|1:--verify-only) ;;
    *) exit 2 ;;
esac
cargo test --locked --workspace -- --show-output
cargo build --release --locked --workspace
