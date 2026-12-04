import random
from fractions import Fraction
from exact_alpha2_fh_test import (
    Nplus_closed, Npp_closed, all_qks_alpha2, get_blockers,
    simplex_max, solve_bipartisan_semicomplete
)

def test_cx_on_graph(n, adj):
    bl = get_blockers(n, adj)
    qks = all_qks_alpha2(n, adj)
    cov_map = {Q: Nplus_closed(adj, Q) for Q in qks}
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    unblocked = [v for v in range(n) if not bl[v]]
    blocked = [v for v in range(n) if bl[v]]
    if not blocked:
        return True, Fraction(1), "unblocked"
    # Compute mu_y for unblocked y (using exact bipartisan set on M(y), which is ALREADY supported on kings!)
    mu_fixed = {}
    for y in unblocked:
        M_y = set(range(n)) - ({y} | adj[y] | in_adj[y])
        if not M_y:
            mu_fixed[y] = {frozenset({y}): Fraction(1)}
        else:
            nu = solve_bipartisan_semicomplete(M_y, adj)
            mu_fixed[y] = {frozenset({y, k}): p for k, p in nu.items()}

    # Check if every blocked x has a valid distribution in conv(C_x) where C_x = {mu_w : w in B(x) cap U} u {delta_{x,k} in Q(D)}
    # Wait: what if some blocker w of x is ITSELF blocked? Then we can allow {mu_w : w in U cap N^-(x)} or recursive!
    # First test: restrict blocked x to QKs in (union_{w in B(x) cap U} supp(mu_w)) union {Q in Q(D) : x in Q}
    # Second test: restrict blocked x to QKs in {Q in Q(D) : x in Q or (Q cap B(x) != empty)}
    opts = {}
    var_idx = {}
    nvars = 0
    for x in blocked:
        cand_qks = [Q for Q in qks if (x in Q) or (Q & bl[x])]
        seen = {}
        for Q in cand_qks:
            C = cov_map[Q]
            if x in C and C not in seen:
                seen[C] = Q
        opts[x] = list(seen.items())
        if not opts[x]:
            return False, Fraction(0), f"empty C_x for x={x} (B={sorted(bl[x])})"
        for i in range(len(opts[x])):
            var_idx[(x, i)] = nvars
            nvars += 1
    t_idx = nvars
    nvars += 1
    A, b = [], []
    for x in blocked:
        r1 = [0]*nvars; r2 = [0]*nvars
        for i in range(len(opts[x])):
            r1[var_idx[(x, i)]] = 1
            r2[var_idx[(x, i)]] = -1
        A.append(r1); b.append(1)
        A.append(r2); b.append(-1)
    for x in blocked:
        for y in unblocked:
            py_x = sum(p for Q, p in mu_fixed[y].items() if x in cov_map[Q])
            row = [0]*nvars; row[t_idx] = 1
            for i, (C, Q) in enumerate(opts[x]):
                if y in C: row[var_idx[(x, i)]] = -1
            A.append(row); b.append(py_x)
    for i1 in range(len(blocked)):
        for i2 in range(i1 + 1, len(blocked)):
            x1, x2 = blocked[i1], blocked[i2]
            row = [0]*nvars; row[t_idx] = 1
            for i, (C, Q) in enumerate(opts[x1]):
                if x2 in C: row[var_idx[(x1, i)]] = -1
            for j, (C, Q) in enumerate(opts[x2]):
                if x1 in C: row[var_idx[(x2, j)]] = -1
            A.append(row); b.append(0)
    c = [0]*nvars; c[t_idx] = 1
    val, _ = simplex_max(A, b, c)
    ok = (val is not None and val >= 1)
    return ok, (val if val is not None else Fraction(0)), "ok" if ok else f"val={val}"

def main():
    rng = random.Random(20261204)
    for name, mode in [("Co-bipartite (4,4)", "cb44"), ("Co-bipartite (5,5)", "cb55"), ("C5-blowup (2,2,2,1,1)", "c5")]:
        tested = 0; fails = 0; reasons = {}
        for trial in range(150):
            if mode in ("cb44", "cb55"):
                n1 = 4 if mode == "cb44" else 5
                n = 2 * n1
                adj = [set() for _ in range(n)]
                for u in range(n1):
                    for v in range(u+1, n1):
                        if rng.random() < 0.5: adj[u].add(v)
                        else: adj[v].add(u)
                for u in range(n1, n):
                    for v in range(u+1, n):
                        if rng.random() < 0.5: adj[u].add(v)
                        else: adj[v].add(u)
                p = rng.uniform(0.3, 0.8)
                for u in range(n1):
                    for v in range(n1, n):
                        r = rng.random()
                        if r < p/2: adj[u].add(v)
                        elif r < p: adj[v].add(u)
            else:
                blobs = [[0,1],[2,3],[4,5],[6],[7]]
                n = 8
                adj = [set() for _ in range(n)]
                for i in range(5):
                    for a in range(len(blobs[i])):
                        for b in range(a+1, len(blobs[i])):
                            u, v = blobs[i][a], blobs[i][b]
                            if rng.random() < 0.5: adj[u].add(v)
                            else: adj[v].add(u)
                    j = (i + 2) % 5
                    for u in blobs[i]:
                        for v in blobs[j]:
                            if rng.random() < 0.5: adj[u].add(v)
                            else: adj[v].add(u)
                    j2 = (i + 1) % 5
                    for u in blobs[i]:
                        for v in blobs[j2]:
                            r = rng.random()
                            if r < 0.25: adj[u].add(v)
                            elif r < 0.5: adj[v].add(u)
            if not all(any(v in adj[u] for u in range(n)) for v in range(n)):
                continue
            if not any(get_blockers(n, adj).values()):
                continue
            ok, val, msg = test_cx_on_graph(n, adj)
            tested += 1
            if not ok:
                fails += 1
                reasons[msg] = reasons.get(msg, 0) + 1
        print(f"{name}: tested={tested}, fails={fails}, reasons={reasons}")

if __name__ == "__main__":
    main()
