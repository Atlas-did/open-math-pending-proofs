#!/usr/bin/env python3
"""Find edge-disjoint caterpillar realizations with an exact MILP model.

For each prescribed degree row, the vertices of degree at least two form the
backbone. Binary x variables select its path edges; y variables attach leaves.
Lazy cuts rule out disconnected cycles in the backbone until it is one path.
"""
from __future__ import annotations

from itertools import combinations, product

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

from probe_k5 import verify_solution


def solve_matrix_milp(matrix, time_limit=120):
    k, n = len(matrix), len(matrix[0])
    backbones = [[v for v, d in enumerate(row) if d >= 2] for row in matrix]
    leaves = [[v for v, d in enumerate(row) if d == 1] for row in matrix]
    variables = []
    x_by_row = []
    edge_vars = {}

    for r in range(k):
        bx = {}
        for u, v in combinations(backbones[r], 2):
            idx = len(variables)
            variables.append(("x", r, u, v))
            bx[(u, v)] = idx
            edge_vars.setdefault((u, v), []).append(idx)
        for leaf, backbone in product(leaves[r], backbones[r]):
            u, v = sorted((leaf, backbone))
            idx = len(variables)
            variables.append(("y", r, leaf, backbone))
            edge_vars.setdefault((u, v), []).append(idx)
        x_by_row.append(bx)

    rows, lbs, ubs = [], [], []

    def add(coeffs, lb=-np.inf, ub=np.inf):
        rows.append(coeffs)
        lbs.append(lb)
        ubs.append(ub)

    # Every vertex has its prescribed degree. Leaves have exactly one
    # attachment; backbone vertices get path degree plus leaf attachments.
    for r in range(k):
        for v in range(n):
            coeffs = {}
            if matrix[r][v] == 1:
                for b in backbones[r]:
                    u, w = sorted((v, b))
                    idx = next(i for i, z in enumerate(variables)
                               if z[0] == "y" and z[1] == r and z[2] == v and z[3] == b)
                    coeffs[idx] = 1
            else:
                for (u, w), idx in x_by_row[r].items():
                    if v == u or v == w:
                        coeffs[idx] = 1
                for leaf in leaves[r]:
                    u, w = sorted((leaf, v))
                    idx = next(i for i, z in enumerate(variables)
                               if z[0] == "y" and z[1] == r and z[2] == leaf and z[3] == v)
                    coeffs[idx] = 1
            add(coeffs, matrix[r][v], matrix[r][v])

        bsize = len(backbones[r])
        if bsize < 2:
            raise ValueError("A tree degree sequence on n>=3 must have at least two non-leaves")
        add({idx: 1 for idx in x_by_row[r].values()}, bsize - 1, bsize - 1)
        for v in backbones[r]:
            coeffs = {idx: 1 for (u, w), idx in x_by_row[r].items() if v == u or v == w}
            add(coeffs, 1, 2)

    # The same undirected edge cannot be used by two different trees.
    for idxs in edge_vars.values():
        if len(idxs) > 1:
            add({idx: 1 for idx in idxs}, ub=1)

    # Add base constraints and lazy connectivity cuts, resolving until every
    # backbone edge set is a single connected path.
    for iteration in range(1000):
        rr, cc, vv = [], [], []
        for ri, coeffs in enumerate(rows):
            for ci, value in coeffs.items():
                rr.append(ri); cc.append(ci); vv.append(value)
        A = coo_matrix((vv, (rr, cc)), shape=(len(rows), len(variables))).tocsr()
        result = milp(
            c=np.zeros(len(variables)),
            integrality=np.ones(len(variables), dtype=np.uint8),
            bounds=Bounds(np.zeros(len(variables)), np.ones(len(variables))),
            constraints=LinearConstraint(A, np.asarray(lbs), np.asarray(ubs)),
            options={"time_limit": time_limit, "mip_rel_gap": 0.0},
        )
        if result.status != 0:
            return {"status": "infeasible" if result.status == 2 else "limit_or_error",
                    "solver_status": result.status, "message": result.message,
                    "iterations": iteration}

        selected = np.asarray(result.x) > 0.5
        solution = [[] for _ in range(k)]
        disconnected = []
        for r in range(k):
            for idx, var in enumerate(variables):
                if selected[idx] and var[1] == r:
                    if var[0] == "x":
                        _, _, u, v = var
                    else:
                        _, _, leaf, backbone = var
                        u, v = sorted((leaf, backbone))
                    solution[r].append((u, v))

            adj = {v: set() for v in backbones[r]}
            for idx in x_by_row[r].values():
                if selected[idx]:
                    _, _, u, v = variables[idx]
                    adj[u].add(v); adj[v].add(u)
            unseen = set(backbones[r])
            components = []
            while unseen:
                start = min(unseen)
                comp, stack = set(), [start]
                while stack:
                    u = stack.pop()
                    if u in comp:
                        continue
                    comp.add(u); unseen.discard(u)
                    stack.extend(adj[u] - comp)
                components.append(comp)
            if len(components) > 1:
                disconnected.append((r, components))

        if not disconnected:
            verify_solution(matrix, solution)
            return {"status": "solved", "solution": solution,
                    "iterations": iteration + 1, "mip_gap": float(result.mip_gap)}

        for r, components in disconnected:
            B = set(backbones[r])
            for comp in components[:-1]:
                cut = {}
                for (u, v), idx in x_by_row[r].items():
                    if (u in comp) != (v in comp):
                        cut[idx] = 1
                add(cut, lb=1)

    return {"status": "cut_iteration_limit", "iterations": 1000}


if __name__ == "__main__":
    import json
    from probe_k5 import enumerate_classes_via_columns

    matrices = enumerate_classes_via_columns(5, 13)
    for i in [14, 15, 16, 17, 18, 19]:
        out = solve_matrix_milp(matrices[i])
        print(json.dumps({"class": i, **{k: v for k, v in out.items() if k != "solution"}}, indent=2))
        if out["status"] == "solved":
            print("certificate", json.dumps(out["solution"]))
