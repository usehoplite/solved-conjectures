import random
from fractions import Fraction
from exact_alpha2_fh_test import (
    Nplus_closed, Npp_closed, all_qks_alpha2, get_blockers, simplex_max
)
from test_alpha2_cobip_theory import build_H10_star
from exact_alpha2_fh_test import build_H10_indom_free

def solve_skew_game(verts, adj):
    # Find pi in Delta(verts) such that sum_u pi_u * M(u, v) >= 0 for all v in verts
    # where M(u, v) = 1[u->v] - 1[v->u]
    vlist = sorted(verts)
    k = len(vlist)
    if k == 0:
        return {}
    # LP: maximize t s.t. sum pi_i = 1, t - sum_u pi_u M(u, v) <= 0
    # Actually since skew-symmetric value is 0, maximize sum_{safe} pi_u? First just find ANY optimal pi (t >= 0)!
    A, b = [], []
    A.append([1]*k + [0]); b.append(1)
    A.append([-1]*k + [0]); b.append(-1)
    for j, v in enumerate(vlist):
        row = [0]*(k + 1)
        for i, u in enumerate(vlist):
            m_uv = (1 if v in adj[u] else 0) - (1 if u in adj[v] else 0)
            row[i] = -m_uv
        row[k] = 1
        A.append(row); b.append(0)
    c = [0]*k + [1]
    val, sol = simplex_max(A, b, c)
    assert val is not None and val >= 0
    return {vlist[i]: sol[i] for i in range(k) if sol[i] > 0}

def is_vertex_safe(n, adj, qk_set, u):
    in_u = {v for v in range(n) if u in adj[v]}
    M_u = set(range(n)) - ({u} | adj[u] | in_u)
    if not M_u:
        return frozenset({u}) in qk_set
    pi_M = solve_skew_game(M_u, adj)
    return all(frozenset({u, k}) in qk_set for k in pi_M)

def check_safe_skew_exists(n, adj):
    qks = set(all_qks_alpha2(n, adj))
    safe = [u for u in range(n) if is_vertex_safe(n, adj, qks, u)]
    # Check if there exists pi supported ONLY on safe vertices with M^T pi >= 0 on ALL of V!
    # Wait: first check if ANY optimal pi on V is automatically safe, AND if an optimal pi supported on safe exists!
    pi_any = solve_skew_game(range(n), adj)
    any_ok = all(u in safe for u in pi_any)

    # Also check if there exists pi supported ONLY on safe with sum_{u in safe} pi_u M(u, v) >= 0 for all v in V
    k = len(safe)
    if k == 0:
        return any_ok, False, safe, pi_any
    A, b = [], []
    A.append([1]*k + [0]); b.append(1)
    A.append([-1]*k + [0]); b.append(-1)
    for v in range(n):
        row = [0]*(k + 1)
        for i, u in enumerate(safe):
            m_uv = (1 if v in adj[u] else 0) - (1 if u in adj[v] else 0)
            row[i] = -m_uv
        row[k] = 1
        A.append(row); b.append(0)
    c = [0]*k + [1]
    val, sol = simplex_max(A, b, c)
    exists_safe_ok = (val is not None and val >= 0)
    return any_ok, exists_safe_ok, safe, pi_any

def main():
    for name, (n, adj) in [("H10_sym", build_H10_star()), ("H10_indom_free", build_H10_indom_free())]:
        any_ok, ex_ok, safe, pi_any = check_safe_skew_exists(n, adj)
        print(f"{name}: any_pi_safe={any_ok}, exists_safe_pi={ex_ok}, safe={safe}, pi_any={ {u: str(p) for u, p in pi_any.items()} }")

    rng = random.Random(20261204)
    for name, mode in [("Co-bipartite (4,4)", "cb44"), ("Co-bipartite (5,5)", "cb55"), ("C5-blowup (2,2,2,1,1)", "c5")]:
        tested = 0; any_fail = 0; ex_fail = 0
        first_fail = None
        for trial in range(250):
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
                p = rng.uniform(0.2, 0.8)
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
            any_ok, ex_ok, safe, pi_any = check_safe_skew_exists(n, adj)
            tested += 1
            if not any_ok: any_fail += 1
            if not ex_ok:
                ex_fail += 1
                if first_fail is None:
                    first_fail = (n, adj, safe, pi_any)
        print(f"{name}: tested={tested}, any_pi_safe_fail={any_fail}, exists_safe_pi_fail={ex_fail}")
        if first_fail is not None:
            n, adj, safe, pi_any = first_fail
            bl = get_blockers(n, adj)
            print(f"  First exists_safe_pi_fail: safe={safe}, pi_any={ {u: str(p) for u, p in pi_any.items()} }")
            print(f"  Blockers: { {v: sorted(bl[v]) for v in range(n) if bl[v]} }")

if __name__ == "__main__":
    main()
