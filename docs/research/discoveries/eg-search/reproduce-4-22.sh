#!/usr/bin/env bash
# Reproduce all 3-connected cubic planar graphs on even orders 4 through 22.
# Usage: PLANTRI=/path/to/plantri ./reproduce-4-22.sh /path/to/output
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "usage: $0 OUTPUT_DIR" >&2
  exit 2
fi

HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$1"
PLANTRI="${PLANTRI:-plantri}"
mkdir -p "$OUT"
if compgen -G "$OUT/filter-*.out" >/dev/null; then
  echo "output directory already contains shard outputs: $OUT" >&2
  exit 2
fi

FILTER="$OUT/filter"
gcc -std=c11 -O3 -Wall -Wextra -Wconversion -Werror -o "$FILTER" "$HERE/filter.c"
sha256sum "$HERE/filter.c" "$FILTER" "$PLANTRI" > "$OUT/sha256.txt"
date -u +'%Y-%m-%dT%H:%M:%SZ' > "$OUT/started-utc.txt"

for n in 4 6 8 10 12 14 16 18 20 22; do
  m=$(( n / 2 + 2 ))
  for residue in 0 1; do
    {
      time "$PLANTRI" -d -g "$m" "$residue/2" \
        2>"$OUT/plantri-$n-$residue.stderr" \
        | "$FILTER" /dev/stdin >"$OUT/filter-$n-$residue.out"
    } 2>"$OUT/time-$n-$residue.txt"
  done
done

date -u +'%Y-%m-%dT%H:%M:%SZ' > "$OUT/finished-utc.txt"
python3 "$HERE/verify_4_22.py" "$OUT" "$OUT/small-orders-summary.json" --plantri "$PLANTRI"
