#!/usr/bin/env bash
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
plantri_bin="${PLANTRI:-plantri}"
cc="${CC:-cc}"
tmp="$(mktemp -d)"
trap 'rm -f "$tmp/filter"; rmdir "$tmp"' EXIT

"$cc" -std=c11 -O3 "$here/filter.c" -o "$tmp/filter"

# A 3-connected triangulation with t vertices has a dual cubic graph with
# 2t - 4 vertices. plantri's default triangulation generator is 3-connected.
for pair in "14 24" "15 26" "16 28"; do
  read -r triangulation_order cubic_order <<< "$pair"
  printf 'cubic order %s (triangulation order %s):\n' "$cubic_order" "$triangulation_order"
  "$plantri_bin" -d -g "$triangulation_order" | "$tmp/filter" /dev/stdin
done
