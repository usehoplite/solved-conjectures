from fractions import Fraction
import random

from explore import (
    is_source_free, is_sink_free, is_qk, all_qks,
    induced_subgraph, nif_peel, get_A_S_U, build_lifts_for_pair
)

def solve_fsp_exact_simplex(n, qks):
    """
    Exact Fraction simplex / check if convex hull of `qks` contains an FSP distribution:
      sum_i p_i = 1, p_i >= 0,
      sum_i p_i |Q_i| <= n/2,
      for each x in 0..n-1: sum_{i: x in Q_i u N^+(Q_i)} p_i >= 1/2.
    Returns (feasible, probs_or_dual_witness).
    Actually we pass (n, adj, qks) below.
    """
    pass

def check_fsp_scipy(n, adj, qks):
    import numpy as np
    from scipy.optimize import linprog
    m = len(qks)
    if m == 0:
        return False, None
    # Maximize t such that:
    #   sum_i p_i = 1, p_i >= 0
    #   sum_i p_i |Q_i| <= n/2
    #   for each x: sum_{i: x covered} p_i >= t
    # Variables: [p_0, ..., p_{m-1}, t]
    c = np.zeros(m + 1)
    c[m] = -1.0  # maximize t
    A_ub = np.zeros((n + 1, m + 1))
    b_ub = np.zeros(n + 1)
    for i, Q in enumerate(qks):
        A_ub[0, i] = len(Q)
        cov1 = set(Q)
        for u in Q:
            cov1.update(adj[u])
        for x in cov1:
            A_ub[x + 1, i] = -1.0
    b_ub[0] = n / 2.0
    for x in range(n):
        A_ub[x + 1, m] = 1.0
        b_ub[x + 1] = 0.0
    A_eq = np.zeros((1, m + 1))
    A_eq[0, :m] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0.0, None)] * m + [(0.0, 1.0)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    if not res.success:
        return False, None
    t_opt = res.x[m]
    return t_opt >= 0.5 - 1e-9, t_opt

def collect_thm12_qks(n, adj, only_minimizers=True):
    fvals = {}
    for u in range(n):
        _, S, U = get_A_S_U(n, adj, u)
        fvals[u] = len(S) - len(U)
    fmin = min(fvals.values())
    verts = [u for u in range(n) if (not only_minimizers or fvals[u] == fmin)]
    qks_out = set()
    in_nb = [{u for u in range(n) if v in adj[u]} for v in range(n)]
    for v in verts:
        Av, Sv, Uv = get_A_S_U(n, adj, v)
        if not Sv:
            # R = D - Av
            R = set(range(n)) - Av
            vr, subr = induced_subgraph(adj, R)
            qks_r = [frozenset(vr[i] for i in q) for q in all_qks(len(vr), subr)] if vr else [frozenset()]
            for qr in qks_r:
                if 2*len(qr) <= len(R):
                    if qr & in_nb[v]:
                        qks_out.add(qr)
                    else:
                        qks_out.add(qr | {v})
        else:
            for s1 in Sv:
                if len(adj[s1]) == 0:
                    continue
                As1, Ss1, Us1 = get_A_S_U(n, adj, s1)
                S_both = Sv & Ss1
                S_only = (Sv - {s1}) - S_both
                S_new = Ss1 - (Av | Sv)
                Ns1 = set(adj[s1])
                U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
                U_rem = (Uv - Ns1) - U_only
                Uv_keep = Uv - U_rem
                H1 = set(range(n)) - (Av | Sv | Uv | S_new)
                _, _, _, R1 = nif_peel(adj, H1)
                H2 = set(range(n)) - (Av | Sv | Uv_keep | S_new)
                _, _, _, R2 = nif_peel(adj, H2)
                v1, sub1 = induced_subgraph(adj, R1)
                v2, sub2 = induced_subgraph(adj, R2)
                qks1 = [frozenset(v1[i] for i in q) for q in all_qks(len(v1), sub1)] if v1 else [frozenset()]
                qks2 = [frozenset(v2[i] for i in q) for q in all_qks(len(v2), sub2)] if v2 else [frozenset()]
                qks1 = [q for q in qks1 if 2*len(q) <= len(R1)]
                qks2 = [q for q in qks2 if 2*len(q) <= len(R2)]
                if not qks1 or not qks2:
                    continue
                # Test all pairs (or sample if many)
                for q1 in qks1[:20]:
                    res = build_lifts_for_pair(n, adj, v, s1, q1, qks2[0])
                    qks_out.add(res['Q1'])
                for q2 in qks2[:20]:
                    res = build_lifts_for_pair(n, adj, v, s1, qks1[0], q2)
                    qks_out.add(res['Q2'])
    return list(qks_out)

def rand_sf_sinkfree(n, p, allow_digons=True, rng=None):
    if rng is None:
        rng = random
    for _ in range(500):
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if not allow_digons and u > v and u in adj[v]:
                    continue
                if rng.random() < p:
                    adj[u].append(v)
        if is_source_free(n, adj) and is_sink_free(n, adj):
            return adj
    return None

rng = random.Random(42)
fail_min = 0
fail_all = 0
total = 0
first_fail_min = None
first_fail_all = None

for n in range(4, 10):
    for trial in range(40):
        p = rng.uniform(0.18, 0.55)
        adj = rand_sf_sinkfree(n, p, allow_digons=(trial % 2 == 0), rng=rng)
        if adj is None:
            continue
        total += 1
        qmin = collect_thm12_qks(n, adj, only_minimizers=True)
        ok_min, t_min = check_fsp_scipy(n, adj, qmin)
        if not ok_min:
            fail_min += 1
            if first_fail_min is None:
                first_fail_min = (n, adj, t_min, qmin)
            qall = collect_thm12_qks(n, adj, only_minimizers=False)
            ok_all, t_all = check_fsp_scipy(n, adj, qall)
            if not ok_all:
                fail_all += 1
                if first_fail_all is None:
                    first_fail_all = (n, adj, t_all, qall)

print(f"Tested {total} sink-free SF digraphs (n=4..9):")
print(f"  Minimizer-only Thm 1.2 lift family FSP failures: {fail_min}/{total}")
print(f"  All-vertex Thm 1.2 lift family FSP failures:     {fail_all}/{total}")
if first_fail_min:
    n, adj, t_min, qmin = first_fail_min
    print(f"  First minimizer-only failure: n={n}, t_opt={t_min:.4f}, #QKs={len(qmin)}, adj={adj}")
if first_fail_all:
    n, adj, t_all, qall = first_fail_all
    print(f"  First all-vertex failure: n={n}, t_opt={t_all:.4f}, #QKs={len(qall)}, adj={adj}")
