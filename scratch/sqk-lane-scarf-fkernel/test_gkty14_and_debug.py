#!/usr/bin/env python3
from fractions import Fraction
import sys
sys.path.insert(0, "scratch/sqk-lane-scarf-fkernel")
from test_target1_scarf import scarf_solve, make_digraph, all_quasi_kernels, exact_lp_min

def gkty14():
    qr = {1, 2, 4}
    arcs = [(i, (i + d) % 7) for i in range(7) for d in qr]
    arcs += [(z, 7 + z) for z in range(7)]
    return make_digraph(14, arcs)

def test_gkty14():
    print("=== EXACT SCARF ON GKTY-14 (n=14, oriented, source-free, NO two disjoint QKs) ===")
    adj = gkty14()
    n = 14
    qks = all_quasi_kernels(adj)
    print(f"|Q(GKTY-14)| = {len(qks)}")
    disj_pairs = sum(1 for i in range(len(qks)) for j in range(i+1, len(qks)) if not (set(qks[i]) & set(qks[j])))
    print(f"Disjoint QK pairs = {disj_pairs}")
    assert disj_pairs == 0

    min_qks = [Q for Q in qks if not any(set(Q2) < set(Q) for Q2 in qks)]
    print(f"Minimal QKs ({len(min_qks)}): {min_qks}")

    for label, Qlist in [("Minimal 7 QKs", min_qks), ("All 56 QKs", qks)]:
        nQ = len(Qlist)
        np_v = [adj[v] | {v} for v in range(n)]
        n_plus_Q = [set().union(*(np_v[u] for u in Q)) for Q in Qlist]
        A = [[1 if v in Q else 0 for Q in Qlist] for v in range(n)]
        b = [1] * n
        for pname, keyfn in [
            ("small|Q|", lambda q: (len(Qlist[q]), q)),
            ("large|Q|", lambda q: (-len(Qlist[q]), q)),
            ("small|N+|", lambda q: (len(n_plus_Q[q]), q)),
            ("large|N+|", lambda q: (-len(n_plus_Q[q]), q)),
        ]:
            prefs = [sorted([q for q in range(nQ) if A[v][q] > 0], key=keyfn) for v in range(n)]
            x, B_real, steps = scarf_solve(A, b, prefs)
            sx = sum(x)
            max_p = max(sum(x[q] for q in range(nQ) if A[v][q] > 0) for v in range(n)) / sx
            print(f"  [{label}] {pname:10s}: sum(x)={sx}, maxP={max_p}, supp_size={sum(1 for v in x if v>0)}, steps={steps}")

    Q_by_x = {}
    for Q in min_qks:
        x_v = [u for u in Q if u < 7][0]
        Q_by_x[x_v] = Q
    Qlist = [Q_by_x[x] for x in range(7)]
    A = [[1 if v in Q else 0 for Q in Qlist] for v in range(14)]
    prefs = []
    for v in range(7):
        prefs.append([v])
    for z in range(7):
        prefs.append([(z + 1) % 7, (z + 2) % 7, (z + 4) % 7])
    x, _, steps = scarf_solve(A, [1]*14, prefs)
    sx = sum(x)
    max_p = max(sum(x[q] for q in range(7) if A[v][q] > 0) for v in range(14)) / sx
    print(f"  [Minimal 7 QKs] cyclic_Fano: sum(x)={sx}, maxP={max_p}, x={[str(v) for v in x]}, steps={steps}")

def solve_skew_exact(M):
    n = len(M)
    A_ub = [[M[i][j] + 1 for j in range(n)] for i in range(n)]
    b_ub = [1] * n
    opt, y = exact_lp_min([-1]*n, A_ub, b_ub)
    s = sum(y)
    pi = [v / s for v in y]
    payoffs = [sum(pi[a] * M[a][b] for a in range(n)) for b in range(n)]
    return pi, payoffs

def debug_n4():
    print("\n=== DEBUG n=4 BIPARTISAN LOCAL-KING ===")
    for name, arcs in [
        ("CoBip4", [(0,1),(0,2),(1,2),(2,0),(3,2)]),
        ("Gen4", [(0,1),(0,3),(1,3),(2,0),(2,1),(3,0),(3,1),(3,2)]),
    ]:
        adj = make_digraph(4, arcs)
        M = [[(1 if v in adj[u] else 0) - (1 if u in adj[v] else 0) for v in range(4)] for u in range(4)]
        pi, payoffs = solve_skew_exact(M)
        print(f"{name}: pi={[str(v) for v in pi]}, payoffs (pi^T M)={[str(v) for v in payoffs]}")
        Mpi = [sum(M[a][b] * pi[b] for b in range(4)) for a in range(4)]
        print(f"   M * pi = {[str(v) for v in Mpi]}")

if __name__ == "__main__":
    test_gkty14()
    debug_n4()
