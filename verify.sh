#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

thms=(
  good_iff cap_factorial smooth_iff smooth_factorial test_iff
  noCarry exponentCut liftResidue sieve_sound cleared
  reduction bounded_n transfer examples pair190
  bound201 bound202 bound203 bound204 bound205
  bound206 bound207 bound208 bound209 bound210
  bound211 bound212 bound213 bound214 bound215
  bound216 bound217 bound218 bound219 bound220
  bounded exclusion excludedPositions
)
args=()
for t in "${thms[@]}"; do
  args+=(--theorem "Local1093.$t")
done

echo "== running Lean 4 gate (build, leanchecker kernel replay, 38-declaration axiom audit)"
python3 gate/lean_gate.py \
  --root "$PWD" \
  --module Bounded \
  --module Bounded.Defs \
  --module Bounded.Core \
  --module Bounded.Range \
  "${args[@]}"

echo "== verifying Bounded/Range.lean regeneration from range.py"
tmp_range="$(mktemp)"
trap 'rm -f "$tmp_range"' EXIT
python3 -B range.py 201 220 1000000000 > "$tmp_range"
cmp -s "$tmp_range" Bounded/Range.lean
echo "PASS: range.py reproduces Bounded/Range.lean byte-for-byte"

echo "== verifying dual-C++ record tables and check.py self-tests"
python3 -B -O records.py
