#!/bin/sh
# Registered verification stage. A valid corpus and a tool failure must
# never count as the same verdict.
set -eu
work=$1
compiler=$2
checker=$3
export CARGO_TARGET_DIR="$work/omega-target"
mkdir "$work/mutants"
"$compiler" compile -W -s tests/smoke.mm1 "$work/smoke.mmb"
cmp tests/poison_pills/smoke.mmb "$work/smoke.mmb"
"$checker" "$work/smoke.mmb" < tests/smoke.mm0
cargo build --workspace --release --locked
"$CARGO_TARGET_DIR/release/omegamm0-cli" verify --genesis spec/genesis.mm0 \
  --target tests/smoke.mm0 --proof "$work/smoke.mmb" --require-witness
OMEGA_MUTATION_DIR="$work/mutants" cargo test --workspace --release --locked -- --nocapture
i=0
while [ "$i" -lt 10000 ]; do
  code=0
  "$checker" "$work/mutants/$i.mmb" < tests/smoke.mm0 >"$work/verdict" 2>&1 || code=$?
  if [ "$code" != 255 ]; then
    cat "$work/verdict" >&2
    echo "mm0-c case $i returned $code, expected rejection (255)" >&2
    exit 1
  fi
  i=$((i+1))
done
echo "mm0-c and Rust rejected $i invalid references"
