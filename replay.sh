#!/bin/bash
# Linux, GCC/libstdc++, AVX-512F, Python 3.9+. Run from this directory.
set -euo pipefail
out=${1:-work}
mkdir -p "$out"
g++ --version
python3 --version
for x in search recount; do
  g++ -Wall -march=native -mprefer-vector-width=512 -O3 -std=c++17 "$x.cpp" -o "$out/$x"
done
test_range() {
  local l=$1 h=$2
  for x in search recount; do
    time "$out/$x" "$l" "$h" | tee "$out/$x-$l-$h.txt"
  done
  python3 -O check.py "${MODE:-check}" "$l" "$h" "$out/search-$l-$h.txt" "$out/recount-$l-$h.txt" "$l-$h.json"
}
test_range 1 20
test_range 190 190
test_range 201 201
test_range 202 209
