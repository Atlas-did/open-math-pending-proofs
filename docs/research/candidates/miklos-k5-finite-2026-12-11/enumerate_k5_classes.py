#!/usr/bin/env python3
"""Enumerate k=5 degree-matrix classes by column types (independent of probe_k5.py).

Usage: enumerate_k5_classes.py N OUTPUT.json
"""
import itertools, json, sys
sys.stdout.reconfigure(encoding="utf-8")
K = 5

def types_for(Emax):
    out = []
    for v in itertools.product(range(1, Emax + 3), repeat=K):
        if sum(1 for x in v if x == 1) > 1:
            continue
        e = sum(x - 2 for x in v if x >= 3)
        if 1 <= e <= Emax:
            out.append((v, e))
    out.sort(key=lambda x: x[1])
    return out

def main(n, out_path):
    Emax = n - 2 * K
    types = types_for(Emax)
    perms = list(itertools.permutations(range(K)))
    seen = set()
    mats = []

    def canon(combo, q):
        best = None
        for p in perms:
            cols = tuple(sorted(tuple(v[p[r]] for r in range(K)) for v, _ in combo))
            key = (cols, tuple(q[p[r]] for r in range(K)))
            if best is None or key < best:
                best = key
        return best

    def rec(start, left, extras, combo):
        if left == 0:
            S = [0] * K
            for v, _ in combo:
                for r in range(K):
                    S[r] += v[r]
            m = n - len(combo)
            q = [S[r] - 2 * len(combo) + 2 for r in range(K)]
            if any(x < 0 or x > m for x in q) or sum(q) > m:
                return
            key = canon(combo, q)
            if key in seen:
                return
            seen.add(key)
            mat = [[2] * n for _ in range(K)]
            c = 0
            for v, _ in combo:
                for r in range(K):
                    mat[r][c] = v[r]
                c += 1
            for r in range(K):
                for _ in range(q[r]):
                    mat[r][c] = 1
                    c += 1
            assert all(sum(row) == 2 * n - 2 for row in mat)
            mats.append(mat)
            return
        for i in range(start, len(types)):
            v, e = types[i]
            if e > extras:
                continue
            if extras - e < left - 1:
                break
            rec(i, left - 1, extras - e, combo + [(v, e)])

    for t in range(0, Emax + 1):
        rec(0, t, Emax, [])
    json.dump({"k": K, "n": n, "class_count": len(mats), "matrices": mats},
              open(out_path, "w"))
    print(f"n={n} classes={len(mats)}")

if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2])
