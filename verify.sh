#!/bin/sh
set -eu
case "$#:${1-}" in
    1:--version) echo 'omega-verify 1'; exit 0 ;;
    2:--bootstrap) exec sh bootstrap/build.sh "$2" ;;
    0:|1:--verify-only) ;;
    *) exit 2 ;;
esac
cargo test --locked --workspace -- --show-output
cargo build --release --locked --workspace
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
sh bootstrap/build.sh "$work/verified"
