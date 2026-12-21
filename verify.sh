#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

echo "== checking that Challenge.lean copies the definitions word for word and states what Solution.lean proves (check_statements.py)"
python3 -I -B check_statements.py

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== elaborating Challenge.lean (exactly six deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
cat "$tmp/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmp/challenge.log" || true)"
[ "$n_sorry" -eq 6 ] || { echo "FAIL: expected 6 sorry warnings in Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmp/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the six statement holes"

echo "== building the proof modules and Solution (single-threaded)"
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Bounded
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Solution

# The 38 theorems and lemmas of the proof modules (the six compared ones under their *_thm backing
# names) and the six public theorems that Solution.lean declares from them.
thms=(
  good_iff cap_factorial smooth_iff smooth_factorial test_iff
  noCarry exponentCut liftResidue sieve_sound cleared
  reduction bounded_n transfer_thm examples_thm pair190_thm
  bound201 bound202 bound203 bound204 bound205
  bound206 bound207 bound208 bound209 bound210
  bound211 bound212 bound213 bound214 bound215
  bound216 bound217 bound218 bound219 bound220
  bounded_thm exclusion_thm excludedPositions_thm
  transfer examples pair190
  bounded exclusion excludedPositions
)
args=()
for t in "${thms[@]}"; do
  args+=(--theorem "Local1093.$t")
done

echo "== running Lean 4 gate (source scan, build, leanchecker kernel replay, 44-declaration axiom audit)"
python3 gate/lean_gate.py \
  --root "$PWD" \
  --module Bounded \
  --module Bounded.Defs \
  --module Bounded.Core \
  --module Bounded.Range \
  --module Solution \
  "${args[@]}"

echo "== verifying Bounded/Range.lean regeneration from range.py"
python3 -B range.py 201 220 1000000000 > "$tmp/range.lean"
cmp -s "$tmp/range.lean" Bounded/Range.lean
echo "PASS: range.py reproduces Bounded/Range.lean byte-for-byte"

echo "== verifying dual-C++ record tables and check.py self-tests"
python3 -B -O records.py

echo "RESULT: PASS"
