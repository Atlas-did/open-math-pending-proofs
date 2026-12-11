#!/usr/bin/env python3
"""Use Miklós Lemma 4.3/4.5 to lift every n=17 class to n=18 when possible.

For each n=17 catalogue matrix, add a column with one 1 and four 2s and raise
one degree >=3 in the same row. This enumerates exactly the reductions
guaranteed by Lemma 4.3 for non-path n=18 matrices. A candidate succeeds when
the saved n=17 realization has a four-color rainbow matching in the paths
specified by Lemma 4.5, avoiding the selected degree-increment vertex.

This is an explicit finite check of the lemma's hypothesis and construction,
not a Lean formalization. All target orbits and successful witnesses are saved
in SQLite and exported as a compressed JSON receipt with source SHA256.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import sqlite3
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "results_k5_17_milp.json.gz"


def canonical_key(matrix):
    columns = list(zip(*matrix))
    special = [column for column in columns if any(value >= 3 for value in column)]
    base_leaves = tuple(
        sum(column[row] == 1 for column in columns if all(value <= 2 for value in column))
        for row in range(5)
    )
    return min(
        (
            tuple(sorted(tuple(column[permutation[row]] for row in range(5)) for column in special)),
            tuple(base_leaves[permutation[row]] for row in range(5)),
        )
        for permutation in itertools.permutations(range(5))
    )


def make_paths(matrix_row, edges):
    n = len(matrix_row)
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        u, v = int(u), int(v)
        adjacency[u].add(v)
        adjacency[v].add(u)
    backbone = {v for v, degree in enumerate(matrix_row) if degree >= 2}
    induced = {v: adjacency[v] & backbone for v in backbone}
    if len(backbone) == 1:
        endpoints = set(backbone)
    else:
        endpoints = {v for v in backbone if len(induced[v]) == 1}
        assert len(endpoints) == 2
    result = set()
    # The path containing the complete backbone.
    for u in backbone:
        for v in induced[u]:
            if u < v:
                result.add((u, v))
    # Any leaf leg at either backbone endpoint can serve as one of the two
    # extra edges in P_l from Lemma 4.5. A matching uses at most one leg at
    # each endpoint because its selected edges are pairwise vertex-disjoint.
    for endpoint in endpoints:
        for leaf in adjacency[endpoint] - backbone:
            result.add((min(endpoint, leaf), max(endpoint, leaf)))
    return result


def find_four_color_matching(matrix, solution, excluded_row, forbidden_vertex):
    rows = []
    for row_index, (degree_row, edges) in enumerate(zip(matrix, solution)):
        if row_index == excluded_row:
            continue
        candidates = []
        for u, v in make_paths(degree_row, edges):
            if u == forbidden_vertex or v == forbidden_vertex:
                continue
            candidates.append(((1 << u) | (1 << v), (u, v)))
        if not candidates:
            return None
        rows.append((row_index, candidates))

    chosen = {}

    def search(remaining, used):
        if not remaining:
            return True
        best_row = None
        best_options = None
        for row_index, candidates in remaining:
            options = [(mask, edge) for mask, edge in candidates if not (mask & used)]
            if not options:
                return False
            if best_options is None or len(options) < len(best_options):
                best_row, best_options = row_index, options
                if len(options) == 1:
                    break
        next_rows = [(i, c) for i, c in remaining if i != best_row]
        for mask, edge in best_options:
            chosen[best_row] = list(edge)
            if search(next_rows, used | mask):
                return True
        chosen.pop(best_row, None)
        return False

    if not search(rows, 0):
        return None
    return {str(row): edge for row, edge in sorted(chosen.items())}


def check_tree(edges, degree_row):
    n = len(degree_row)
    assert len(edges) == n - 1
    adjacency = [set() for _ in range(n)]
    used = set()
    for raw in edges:
        u, v = map(int, raw)
        assert 0 <= u < n and 0 <= v < n and u != v
        edge = (min(u, v), max(u, v))
        assert edge not in used
        used.add(edge)
        adjacency[u].add(v)
        adjacency[v].add(u)
    assert [len(row) for row in adjacency] == degree_row
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for v in adjacency[u] - seen:
            seen.add(v)
            stack.append(v)
    assert len(seen) == n
    backbone = {v for v, degree in enumerate(degree_row) if degree >= 2}
    induced_degrees = [len(adjacency[v] & backbone) for v in backbone]
    assert len(backbone) >= 2
    assert all(value in (1, 2) for value in induced_degrees)
    assert induced_degrees.count(1) == 2
    assert sum(induced_degrees) // 2 == len(backbone) - 1
    return used


def build_target(matrix, solution, row, vertex, matching):
    n = len(matrix[0])
    target_matrix = [list(values) for values in matrix]
    target_matrix[row][vertex] += 1
    target_matrix = [values + [1 if i == row else 2] for i, values in enumerate(target_matrix)]

    target_solution = []
    used_global = set()
    for i, edges in enumerate(solution):
        lifted = [list(map(int, edge)) for edge in edges]
        if i == row:
            lifted.append([vertex, n])
        else:
            u, v = map(int, matching[str(i)])
            edge = tuple(sorted((u, v)))
            assert edge in {tuple(sorted(map(int, e))) for e in edges}
            lifted = [e for e in lifted if tuple(sorted(e)) != edge]
            lifted.extend([[u, n], [v, n]])
        local = check_tree(lifted, target_matrix[i])
        assert not (used_global & local)
        used_global.update(local)
        target_solution.append(lifted)
    return target_matrix, target_solution


def connect_db(path):
    connection = sqlite3.connect(path)
    connection.execute("PRAGMA journal_mode=WAL")
    connection.execute("PRAGMA synchronous=NORMAL")
    connection.execute("CREATE TABLE IF NOT EXISTS classes (key TEXT PRIMARY KEY, excess INTEGER NOT NULL, matrix TEXT NOT NULL, witness TEXT, status INTEGER NOT NULL)")
    connection.execute("CREATE TABLE IF NOT EXISTS meta (name TEXT PRIMARY KEY, value TEXT NOT NULL)")
    connection.execute("INSERT OR IGNORE INTO meta(name,value) VALUES('last_class','-1')")
    connection.commit()
    return connection


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--database", type=Path, required=True)
    parser.add_argument("--export", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--limit-source-classes", type=int,
                        help="development smoke-run limit; omit for the complete catalogue")
    parser.add_argument("--source-start", type=int, default=0,
                        help="inclusive n=17 source-class index for a parallel shard")
    parser.add_argument("--source-end", type=int,
                        help="exclusive n=17 source-class index for a parallel shard")
    args = parser.parse_args()

    with gzip.open(SOURCE, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    assert data["k"] == 5 and data["n"] == 17 and data["class_count"] == 81201
    database = connect_db(args.database)
    last_class = int(database.execute("SELECT value FROM meta WHERE name='last_class'").fetchone()[0])
    started = time.perf_counter()

    source_start = args.source_start
    source_end = len(data["records"]) if args.source_end is None else args.source_end
    assert 0 <= source_start <= source_end <= len(data["records"])
    if last_class == -1 and source_start > 0:
        database.execute("UPDATE meta SET value=? WHERE name='last_class'", (str(source_start - 1),))
        database.commit()
        last_class = source_start - 1
    if last_class < source_start - 1 or last_class >= source_end:
        raise RuntimeError(f"database checkpoint {last_class} is outside shard [{source_start},{source_end})")

    stop_index = source_end
    if args.limit_source_classes is not None:
        stop_index = min(stop_index, source_start + args.limit_source_classes)
    for source_index in range(last_class + 1, stop_index):
        record = data["records"][source_index]
        assert record["class"] == source_index and record["status"] == "solved"
        matrix, solution = record["matrix"], record["solution"]
        for row in range(5):
            for vertex, degree in enumerate(matrix[row]):
                # The target D has d_ij > 2. After subtracting 1, the source
                # D' can therefore have degree 2; include it as well as >=3.
                if degree < 2:
                    continue
                target = [list(values) for values in matrix]
                target[row][vertex] += 1
                target = [values + [1 if i == row else 2] for i, values in enumerate(target)]
                # The all-2-column subfamily has a separately verified lift.
                if any(all(target[r][c] == 2 for r in range(5)) for c in range(18)):
                    continue

                key = json.dumps(canonical_key(target), separators=(",", ":"))
                excess = sum(max(value - 2, 0) for values in target for value in values)
                row_result = database.execute("SELECT status FROM classes WHERE key=?", (key,)).fetchone()
                if row_result is not None and row_result[0] == 1:
                    continue

                matching = find_four_color_matching(matrix, solution, row, vertex)
                if matching is None:
                    if row_result is None:
                        database.execute("INSERT INTO classes(key,excess,matrix,witness,status) VALUES(?,?,?,?,0)",
                                         (key, excess, json.dumps(target, separators=(",", ":")), None))
                    continue

                target_matrix, target_solution = build_target(matrix, solution, row, vertex, matching)
                assert json.dumps(canonical_key(target_matrix), separators=(",", ":")) == key
                assert target_matrix == target
                witness = {
                    "source_class": source_index,
                    "row": row,
                    "vertex": vertex,
                    "matching_by_row": matching,
                }
                database.execute(
                    "INSERT INTO classes(key,excess,matrix,witness,status) VALUES(?,?,?,?,1) "
                    "ON CONFLICT(key) DO UPDATE SET matrix=excluded.matrix,witness=excluded.witness,status=1",
                    (key, excess, json.dumps(target_matrix, separators=(",", ":")),
                     json.dumps(witness, separators=(",", ":")))
                )

        if (source_index + 1) % 100 == 0 or source_index + 1 == stop_index:
            database.execute("UPDATE meta SET value=? WHERE name='last_class'", (str(source_index),))
            database.commit()
            counts = dict(database.execute("SELECT status,COUNT(*) FROM classes GROUP BY status").fetchall())
            print(f"source_classes={source_index+1}/{source_end} shard_start={source_start} targets={counts} "
                  f"elapsed_s={time.perf_counter()-started:.1f}", flush=True)

    rows = database.execute("SELECT key,excess,matrix,witness,status FROM classes ORDER BY key").fetchall()
    by_excess = {}
    witness_rows = []
    failures = []
    for key, excess, matrix_json, witness_json, status in rows:
        by_excess.setdefault(str(excess), {"total": 0, "solved": 0})["total"] += 1
        if status == 1:
            by_excess[str(excess)]["solved"] += 1
            witness_rows.append({"key": json.loads(key), "witness": json.loads(witness_json)})
        else:
            failures.append({"key": json.loads(key), "matrix": json.loads(matrix_json), "excess": excess})

    export_data = {
        "n": 18,
        "k": 5,
        "source_n": 17,
        "source_catalog_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "method": "Lemma 4.3 reduction followed by Lemma 4.5 finite rainbow-matching search in saved n=17 caterpillar certificates.",
        "classes": witness_rows,
        "uncovered": failures,
    }
    args.export.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(args.export, "wt", encoding="utf-8", compresslevel=9) as stream:
        json.dump(export_data, stream, separators=(",", ":"))

    complete_catalogue = (source_start == 0 and source_end == len(data["records"]) and int(database.execute(
        "SELECT value FROM meta WHERE name='last_class'"
    ).fetchone()[0]) == len(data["records"]) - 1)
    report = {
        "source_catalog_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "export": args.export.name,
        "export_sha256": hashlib.sha256(args.export.read_bytes()).hexdigest(),
        "class_count_by_excess": by_excess,
        "nonpath_target_classes": len(rows),
        "classes_constructed_by_lemma_4_5": sum(row[4] == 1 for row in rows),
        "uncovered_classes": len(failures),
        "complete_n17_catalogue_processed": complete_catalogue,
        "scope": "Each counted class arises from at least one Lemma 4.3 reducible column in an n=17 class. To claim all no-all-2 n=18 matrices are covered, complete_n17_catalogue_processed must be true and uncovered_classes must be 0; every target is deduplicated by exact row/column orbit key. The path matrix is handled by Lemma 2.4, and matrices with an all-2 column by the separate safe-subdivision certificate.",
        "elapsed_seconds": round(time.perf_counter() - started, 3),
    }
    args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    database.close()


if __name__ == "__main__":
    main()
