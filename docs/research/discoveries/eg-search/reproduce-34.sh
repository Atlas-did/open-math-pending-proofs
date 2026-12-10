#!/usr/bin/env bash
# Exhaustively search 3-connected cubic planar graphs on 34 vertices for
# cycles of lengths 4, 8, and 16. Results are split into plantri residues.
# Usage: PLANTRI=/path/to/plantri JOBS=4 ./reproduce-34.sh /path/to/output
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "usage: $0 OUTPUT_DIR" >&2
  exit 2
fi

HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$1"
PLANTRI="${PLANTRI:-plantri}"
JOBS="${JOBS:-4}"
START="${START:-0}"
END="${END:-255}"

if (( START < 0 || END > 255 || START > END || JOBS < 1 )); then
  echo "invalid shard range or job count" >&2
  exit 2
fi

mkdir -p "$OUT"
if compgen -G "$OUT/filter-*.out" >/dev/null; then
  echo "output directory already contains shard outputs: $OUT" >&2
  exit 2
fi

FILTER="$OUT/filter"
gcc -std=c11 -O3 -Wall -Wextra -Wconversion -Werror -o "$FILTER" "$HERE/filter.c"
sha256sum "$HERE/filter.c" "$FILTER" "$PLANTRI" > "$OUT/sha256.txt"
printf '%s\n' "plantri=$PLANTRI" "jobs=$JOBS" "range=$START..$END" > "$OUT/run-parameters.txt"
date -u +'%Y-%m-%dT%H:%M:%SZ' > "$OUT/started-utc.txt"

export OUT PLANTRI FILTER
seq "$START" "$END" | xargs -P "$JOBS" -I{} bash -c '
  set -euo pipefail
  shard="$1"
  {
    time "$PLANTRI" -d -g 19 "$shard/256" \
      2>"$OUT/plantri-$shard.stderr" \
      | "$FILTER" /dev/stdin >"$OUT/filter-$shard.out"
  } 2>"$OUT/time-$shard.txt"
  printf "%s\n" "$shard" >"$OUT/done-$shard"
' _ {}

date -u +'%Y-%m-%dT%H:%M:%SZ' > "$OUT/finished-utc.txt"
if (( START == 0 && END == 255 )); then
  python3 "$HERE/verify_n34_shards.py" "$OUT" "$OUT/n34-summary.json" --plantri "$PLANTRI"
fi
