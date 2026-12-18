#!/bin/sh
set -eu
case "$#:${1-}" in
    1:--version) echo 'omega-verify 1'; exit 0 ;;
    2:--bootstrap) exec sh bootstrap/build.sh "$2" ;;
    0:|1:--verify-only) ;;
    *) exit 2 ;;
esac
cargo test --locked --workspace -- --show-output
cargo test --locked --manifest-path tests/oracle/Cargo.toml --target-dir "${CARGO_TARGET_DIR:-target}/oracle" -- --show-output
cargo build --release --locked --workspace
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
sh bootstrap/build.sh "$work/verified"
release=${CARGO_TARGET_DIR:-target}/release
install_dir=$(mktemp -d "$release/.omega-cli.XXXXXXXX")
trap 'rm -rf -- "$work" "$install_dir"' EXIT
cp "$work/verified/C/compiler" "$install_dir/omega64lang-cli"
mv -T -- "$install_dir/omega64lang-cli" "$release/omega64lang-cli"
