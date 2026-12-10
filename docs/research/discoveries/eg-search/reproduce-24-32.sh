#!/usr/bin/env bash
# Reproduce the 3-connected cubic planar 4/8/16-free search.
# Requires: plantri 5.8 (PLANTRI env or plantri in PATH), gcc, bash.
# Usage: ./reproduce-24-32.sh [n ...]
set -euo pipefail
PLANTRI="${PLANTRI:-plantri}"
HERE="$(cd "$(dirname "$0")" && pwd)"
FILTER="${FILTER:-$HERE/filter}"
if [ ! -x "$FILTER" ]; then gcc -O2 -o "$FILTER" "$HERE/filter.c"; fi
NS="${*:-24 26 28 30 32}"
printf "%-4s %12s %10s %8s %6s\n" n total c4free c8free hits
for n in $NS; do
  m=$(( n / 2 + 2 ))
  if [ "$n" -le 30 ]; then
    out=$( { "$PLANTRI" -d -g "$m" 0/2; "$PLANTRI" -d -g "$m" 1/2; } | "$FILTER" /dev/stdin | tail -1 )
  else
    out=$( for i in $(seq 0 63); do "$PLANTRI" -d -g "$m" "$i/64"; done | "$FILTER" /dev/stdin | tail -1 )
  fi
  echo "$n $out" | awk '{printf "%-4s %12s %10s %8s %6s\n", $1, $3, $5, $7, $9}'
done
