#!/bin/sh
# Invoked by verify.sh. Build with the locked audit dependency before any candidate runs.
set -eu
case $1 in /*) out=$1 ;; *) echo 'expected absolute output directory' >&2; exit 2 ;; esac
fresh() {
    if [ -e "$out" ] || [ -L "$out" ]; then echo 'expected new output directory' >&2; exit 1; fi
}
fresh
scratch=$(mktemp -d "$(dirname "$out")/.omega-bootstrap.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 1' INT TERM HUP
stage=$scratch/result
mkdir "$stage"
kernel=beb259655fe3ecd7259184fc938723ee43d8bd7c
tag=285211a729b2eb6c3c6dc62510348105273ae7ab
grep -Fx "source = \"git+https://github.com/the-omega-institute/omega64mm0?rev=$kernel#$kernel\"" Cargo.lock
digest() {
    hash=$(sha256sum -- "$1") || return 1
    printf '%s\n' "${hash%% *}"
}
version=$(rustc --version)
cargo build --locked --release --target-dir "$scratch/check" --bin omega64-audit
audit=$scratch/check/release/omega64-audit
rustc --edition=2021 -O bootstrap/seed.rs -o "$scratch/A"
source_file=$stage/compiler.o64
cat bootstrap/words.o64 bootstrap/self.o64 bootstrap/front.o64 bootstrap/selectors.o64 \
    bootstrap/render.o64 bootstrap/ordered.o64 > "$source_file"
source_hash=$(digest "$source_file")
seed_hash=$(digest "$scratch/A")
printf 'kernel %s\ntag %s\nsource %s\nseed %s\nrustc %s\n' \
    "$kernel" "$tag" "$source_hash" "$seed_hash" "$version" > "$stage/provenance"
sha256sum "$audit" "$scratch/A" bootstrap/host.rs crates/omega64lang-core/src/execute.rs
for gen in B C D; do
    case $gen in
        B) producer=$scratch/A ;;
        C) producer=$stage/B/compiler ;;
        D) producer=$stage/C/compiler ;;
    esac
    dir=$stage/$gen
    printf '%s builds %s from %s\n' "$producer" "$gen" "$source_hash"
    (cd "$scratch" && env -i LC_ALL=C PATH= "$producer" --self "$source_file" "$dir")
    if [ "$gen" = B ]; then rm "$scratch/A"; fi
    [ "$(digest "$source_file")" = "$source_hash" ]
    "$audit" "$source_file" "$dir"
    if [ "$gen" != B ]; then
        cmp "$stage/B/program.rs" "$dir/program.rs"
        cmp "$stage/B/program.nodes" "$dir/program.nodes"
    fi
    if [ "$gen" != D ]; then
        lib=$scratch/$gen/libomega_host.rlib
        mkdir "$scratch/$gen"
        rustc --edition=2021 -O --crate-name omega_host --crate-type rlib bootstrap/host.rs -o "$lib"
        rustc --edition=2021 -O -A unused_mut -A unused_variables -A unused_assignments \
            --remap-path-prefix "$dir=compiler" --extern "omega_host=$lib" \
            "$dir/program.rs" -o "$dir/compiler"
        sha256sum "$lib" "$dir/compiler"
    fi
done
cmp "$scratch/B/libomega_host.rlib" "$scratch/C/libomega_host.rlib"
cmp "$stage/B/compiler" "$stage/C/compiler"
[ "$(rustc --version)" = "$version" ]
(cd "$stage" && sha256sum B/compiler B/program.rs B/program.nodes C/compiler C/program.rs \
    C/program.nodes D/program.rs D/program.nodes compiler.o64 > SHA256SUMS && sha256sum -c SHA256SUMS)
fresh
mv -T -n -- "$stage" "$out"
[ ! -e "$stage" ]
