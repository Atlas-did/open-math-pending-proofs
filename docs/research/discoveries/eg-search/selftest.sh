#!/usr/bin/env bash
# Smoke tests for the EG search evidence. Requires gcc + python3/networkx.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
G="$HERE/graphs"
F="$HERE/filter"
[ -x "$F" ] || gcc -O2 -o "$F" "$HERE/filter.c"
echo "== filter controls =="
$F "$G/cube8.g6" | tail -1
$F "$G/petersen.g6" | tail -1
$F "$G/markstrom24.g6" | tail -1
echo "== cycle-count cross-check =="
python3 "$HERE/check_counts.py" "$G/markstrom24.g6" "$G/devallibus104.g6" "$G/c24_h7_168.g6"
