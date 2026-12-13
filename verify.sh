#!/bin/sh
# Run from the checkout root. Only publish certificates accepted by mm0-c.
set -eu
case "$#:${1-}" in
  1:--version) echo 'omega-verify 1'; exit 0 ;;
  0:) build=yes ;;
  1:--verify-only) build=no ;;
  *) echo "usage: sh verify.sh [--verify-only]" >&2; exit 2 ;;
esac

spec=spec/omega_core.mm0.draft
revision=f5e4a27485eb932f4321b7d71fed8462958ebe7c
digest=2be833469879688ffff787477dc9c373ad28040511205726aa972f8d90c6ea6b
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
curl -fsSL "https://codeload.github.com/the-omega-institute/mm0/tar.gz/$revision" -o "$work/mm0.tar.gz"
printf '%s  %s\n' "$digest" "$work/mm0.tar.gz" | sha256sum -c -
tar -xzf "$work/mm0.tar.gz" -C "$work"
src="$work/mm0-$revision"
gcc -O2 "$src/mm0-c/main.c" -o "$work/mm0-c"

if [ "$build" = no ]; then
  "$work/mm0-c" omega_core.mmb < "$spec"
else
  CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_DEV_DEBUG=0 cargo build \
    --locked --quiet --manifest-path "$src/mm0-rs/Cargo.toml" \
    --target-dir "$work/target" --no-default-features --bin mm0-rs
  "$work/target/debug/mm0-rs" compile -W omega_core.mm1 "$work/omega_core.mmb"
  "$work/mm0-c" "$work/omega_core.mmb" < "$spec"
  sh tests/cross_check_mm0c.sh "$work" "$work/target/debug/mm0-rs" "$work/mm0-c"
  mv "$work/omega_core.mmb" omega_core.mmb
  mkdir -p .chrono-harness/state/rust-proof-policy
  cp omega_core.mmb "$spec" .chrono-harness/state/rust-proof-policy/
fi
sha256sum omega_core.mmb "$spec"
