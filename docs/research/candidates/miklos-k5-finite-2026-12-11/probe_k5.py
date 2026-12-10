"""Exact matrix classification and backtracking caterpillar-packing probe for Miklos k=5, n=11, 12."""
import json
import time


def gen_valid_rows(n: int, max_excess: int):
    """Generate sorted degree sequences (as multisets) of trees on n vertices with excess <= max_excess."""
    # Excess e_v = d_v - 2 for d_v >= 2. sum(e_v) <= max_excess, leaves = 2 + sum(e_v).
    # Represent non-leaf non-2 entries as a tuple of degrees >= 3 (sorted desc).
    res = []

    def rec(rem_excess, min_d, cur):
        leaves = 2 + sum(d - 2 for d in cur)
        twos = n - leaves - len(cur)
        if twos >= 0:
            res.append(tuple(cur))
        for d in range(min_d, 2 + rem_excess + 1):
            rec(rem_excess - (d - 2), d, cur + [d])

    rec(max_excess, 3, [])
    return res


def enumerate_classes_via_columns(k: int, n: int):
    """Much faster exact canonical enumeration by assigning column types as a sorted multiset of length n."""
    max_excess = n - 2 * k
    row_shapes = gen_valid_rows(n, max_excess)
    seen = set()
    classes = []

    def choose_shapes(idx, rem_k, rem_excess, cur_shapes):
        if rem_k == 0:
            yield tuple(cur_shapes)
            return
        for i in range(idx, len(row_shapes)):
            ex = sum(d - 2 for d in row_shapes[i])
            if ex <= rem_excess:
                yield from choose_shapes(i, rem_k - 1, rem_excess - ex, cur_shapes + [row_shapes[i]])

    from itertools import permutations
    from collections import Counter

    for shapes in choose_shapes(0, k, max_excess, []):
        # Row r needs: leaf_cnt[r] ones, and Counter(shapes[r]) of >=3s, rest 2s.
        # A column can have at most one '1', and any entries >=3 (up to shapes), rest 2s.
        # Generate all possible column vectors compatible with shapes:
        # Allowed values in row r: {1, 2} U set(shapes[r])
        allowed_per_row = [sorted({1, 2} | set(shapes[r])) for r in range(k)]
        # A column vector has at most one 1:
        col_types = []
        # Type A: no 1s
        def gen_cols(r, has_one, cur):
            if r == k:
                col_types.append(tuple(cur))
                return
            for val in allowed_per_row[r]:
                if val == 1 and has_one:
                    continue
                gen_cols(r + 1, has_one or (val == 1), cur + [val])

        gen_cols(0, False, [])
        col_types.sort()

        # Target row needs: for each row r, count of 1s = 2 + excess(r), count of val>=3 = Counter(shapes[r])[val]
        row_1_need = [2 + sum(d - 2 for d in shapes[r]) for r in range(k)]
        row_gt2_need = [Counter(shapes[r]) for r in range(k)]
        # Convert needs to tuple per (row, val != 2)
        need_keys = []
        target_vec = []
        for r in range(k):
            need_keys.append((r, 1))
            target_vec.append(row_1_need[r])
            for val, cnt in sorted(row_gt2_need[r].items()):
                need_keys.append((r, val))
                target_vec.append(cnt)
        key_idx = {kv: i for i, kv in enumerate(need_keys)}
        M = len(need_keys)
        col_vecs = []
        for ct in col_types:
            v = [0] * M
            ok = True
            for r, val in enumerate(ct):
                if val != 2:
                    idx_ = key_idx.get((r, val))
                    if idx_ is None:
                        ok = False
                        break
                    v[idx_] += 1
            if ok:
                col_vecs.append((ct, tuple(v)))

        # Backtrack choosing n column types (non-decreasing index) summing to target_vec
        # Prune: remaining steps can't exceed target, and must have enough remaining slots for sum(rem_need)
        # Better: backtrack over indices in col_vecs, keeping track of remaining needs
        rem_cols = n
        cur_cols = []
        rem_need = list(target_vec)

        def canonical(cols):
            best = None
            for rp in permutations(range(k)):
                pcols = tuple(sorted(tuple(col[r] for r in rp) for col in cols))
                if best is None or pcols < best:
                    best = pcols
            return best

        def bt(ci, rcols):
            if rcols == 0:
                if all(x == 0 for x in rem_need):
                    can = canonical(cur_cols)
                    if can not in seen:
                        seen.add(can)
                        # transpose to k x n matrix
                        mat = tuple(tuple(can[c][r] for c in range(n)) for r in range(k))
                        classes.append(mat)
                return
            if ci == len(col_vecs):
                return
            # Quick bound: if all remaining col_vecs have 0 in some needed coordinate? Skip for small M
            # Try multiplicity m of col_vecs[ci]
            ct, cv = col_vecs[ci]
            # Max multiplicity allowed by rem_need and rcols
            max_m = rcols
            for j in range(M):
                if cv[j] > 0:
                    max_m = min(max_m, rem_need[j] // cv[j])
            # Also if ct is all-2s (cv == all zeros), we can take it or skip it, but note if we must fill rem_need in rcols
            # Compute min remaining needed slots? Actually sum(rem_need[j] for 1s) <= rcols if ci..end
            for m in range(max_m, -1, -1):
                if m > 0:
                    for j in range(M):
                        rem_need[j] -= m * cv[j]
                    cur_cols.extend([ct] * m)
                # Check if remaining coordinates can still be satisfied (rough check: none negative)
                bt(ci + 1, rcols - m)
                if m > 0:
                    del cur_cols[-m:]
                    for j in range(M):
                        rem_need[j] += m * cv[j]

        bt(0, n)

    return classes


def solve_matrix_backtrack(mat):
    """Direct backtracking solver: build caterpillar for row r avoiding used_edges."""
    k = len(mat)
    n = len(mat[0])
    used = [[False] * n for _ in range(n)]
    sol = [None] * k

    # Order rows hardest first (most non-leaves or smallest excess)
    order = sorted(range(k), key=lambda r: (sum(1 for d in mat[r] if d >= 2), -max(mat[r])), reverse=True)

    def solve_row(ri):
        if ri == k:
            return True
        r = order[ri]
        deg = mat[r]
        non_leaves = [v for v in range(n) if deg[v] >= 2]
        leaves = [v for v in range(n) if deg[v] == 1]
        m = len(non_leaves)
        # Build backbone path vertex by vertex, pruning edges already in `used`
        # Heuristic: start from vertex with fewest available neighbors in non_leaves
        path = []
        in_path = set()

        def build_path():
            if len(path) == m:
                if m >= 2 and path[0] > path[-1]:
                    return False
                # Assign leaves to backbone vertices needing >0 leaves
                needs = []
                for i, v in enumerate(path):
                    pdeg = 1 if (i == 0 or i == m - 1) else 2
                    needs.append(deg[v] - pdeg)
                # Assign leaves using bipartite matching / backtracking on available edges!
                need_slots = []
                for v, nd in zip(path, needs):
                    for _ in range(nd):
                        need_slots.append(v)
                # Order leaves by fewest compatible backbone vertices
                lf_avail = {lf: [v for v, nd in zip(path, needs) if nd > 0 and not used[lf][v]] for lf in leaves}
                if any(len(lf_avail[lf]) == 0 for lf in leaves):
                    return False
                leaves_ord = sorted(leaves, key=lambda lf: len(lf_avail[lf]))
                rem_need = {v: nd for v, nd in zip(path, needs)}
                lf_assign = {}

                def assign_lf(li):
                    if li == len(leaves_ord):
                        return True
                    lf = leaves_ord[li]
                    for v in lf_avail[lf]:
                        if rem_need[v] > 0:
                            rem_need[v] -= 1
                            lf_assign[lf] = v
                            if assign_lf(li + 1):
                                return True
                            rem_need[v] += 1
                    return False

                if assign_lf(0):
                    # Commit edges and recurse to ri + 1
                    edges = []
                    for i in range(m - 1):
                        u, v = path[i], path[i + 1]
                        edges.append((u, v))
                    for lf, v in lf_assign.items():
                        edges.append((lf, v))
                    for u, v in edges:
                        used[u][v] = used[v][u] = True
                    sol[r] = edges
                    if solve_row(ri + 1):
                        return True
                    for u, v in edges:
                        used[u][v] = used[v][u] = False
                    sol[r] = None
                return False

            if len(path) == 0:
                cands = non_leaves
            else:
                last = path[-1]
                cands = [v for v in non_leaves if v not in in_path and not used[last][v]]
            for v in cands:
                # If last step, check canonical orientation path[0] < path[-1]
                if len(path) == m - 1 and m >= 2 and path[0] > v:
                    continue
                path.append(v)
                in_path.add(v)
                if build_path():
                    return True
                in_path.remove(v)
                path.pop()
            return False

        return build_path()

    ok = solve_row(0)
    return ok, sol


def verify_solution(mat, sol):
    """Independent certificate verifier: tree, caterpillar, degree sequence, edge-disjoint."""
    k = len(mat)
    n = len(mat[0])
    seen_edges = set()
    for r in range(k):
        edges = sol[r]
        assert len(edges) == n - 1, f"row {r}: expected {n-1} edges, got {len(edges)}"
        adj = {v: set() for v in range(n)}
        for u, v in edges:
            assert 0 <= u < n and 0 <= v < n and u != v
            e = (min(u, v), max(u, v))
            assert e not in seen_edges, f"duplicate edge {e}"
            seen_edges.add(e)
            adj[u].add(v)
            adj[v].add(u)
        # Degree match
        for v in range(n):
            assert len(adj[v]) == mat[r][v], f"row {r} v={v}: deg {len(adj[v])} != {mat[r][v]}"
        # Connected (with n-1 edges => tree)
        vis = {0}
        stack = [0]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in vis:
                    vis.add(y)
                    stack.append(y)
        assert len(vis) == n, f"row {r}: disconnected"
        # Non-leaves induce a path
        non_leaves = [v for v in range(n) if len(adj[v]) != 1]
        if len(non_leaves) >= 2:
            nl_set = set(non_leaves)
            sub_degs = [len(adj[v] & nl_set) for v in non_leaves]
            assert sub_degs.count(1) == 2 and all(d in (1, 2) for d in sub_degs), f"row {r}: not a path {sub_degs}"


if __name__ == "__main__":
    t0 = time.time()
    c11 = enumerate_classes_via_columns(5, 11)
    print(f"k=5, n=11: {len(c11)} canonical classes ({time.time()-t0:.3f}s)")
    res11 = []
    for idx, mat in enumerate(c11):
        ok, sol = solve_matrix_backtrack(mat)
        assert ok
        verify_solution(mat, sol)
        print(f"  n=11 class {idx}: verified=True, row_shapes={[sorted([d for d in r if d>=3], reverse=True) for r in mat]}")
        res11.append({"class": idx, "matrix": mat, "solved": ok, "edges": sol})

    t1 = time.time()
    c12 = enumerate_classes_via_columns(5, 12)
    print(f"k=5, n=12: {len(c12)} canonical classes ({time.time()-t1:.3f}s)")
    res12 = []
    solved12 = 0
    failed12 = []
    for idx, mat in enumerate(c12):
        ok, sol = solve_matrix_backtrack(mat)
        if ok:
            verify_solution(mat, sol)
            solved12 += 1
        else:
            failed12.append((idx, mat))
        res12.append({"class": idx, "matrix": mat, "solved": ok, "edges": sol})
    print(f"k=5, n=12: verified {solved12}/{len(c12)} classes ({time.time()-t1:.3f}s)")
    if failed12:
        print("Failed classes:", failed12[:5])

    with open("d:/MathResearch/work/miklos-k5-probe/results_k5_11_12.json", "w", encoding="utf-8") as f:
        json.dump({
            "n11_count": len(c11),
            "n11_results": res11,
            "n12_count": len(c12),
            "n12_solved": solved12,
            "n12_failed_count": len(failed12),
            "n12_results": res12,
        }, f, indent=2)
