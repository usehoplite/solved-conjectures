from fractions import Fraction
import random

from explore import (
    is_source_free, is_sink_free, is_qk, all_qks,
    induced_subgraph, nif_peel, get_A_S_U, build_lifts_for_pair
)

def simplex_max(c, A, b):
    m = len(b)
    k = len(c)
    T = [[Fraction(0)] * (k + m + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(k):
            T[i][j] = Fraction(A[i][j])
        T[i][k + i] = Fraction(1)
        T[i][k + m] = Fraction(b[i])
    for j in range(k):
        T[m][j] = -Fraction(c[j])
    basis = [k + i for i in range(m)]

    while True:
        enter = -1
        for j in range(k + m):
            if T[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            if T[i][enter] > 0:
                ratio = T[i][k + m] / T[i][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return None, None, None
        piv = T[leave][enter]
        row_l = T[leave]
        for j in range(k + m + 1):
            row_l[j] /= piv
        for i in range(m + 1):
            if i != leave and T[i][enter] != 0:
                f = T[i][enter]
                row_i = T[i]
                for j in range(k + m + 1):
                    row_i[j] -= f * row_l[j]
        basis[leave] = enter

    x = [Fraction(0)] * k
    for i in range(m):
        if basis[i] < k:
            x[basis[i]] = T[i][k + m]
    dual = [T[m][k + i] for i in range(m)]
    return T[m][k + m], x, dual

def check_fsp_exact(n, adj, qks):
    m = len(qks)
    if m == 0:
        return False, Fraction(0), None, None
    c = [Fraction(0)] * m + [Fraction(1)]
    A = []
    b = []
    A.append([Fraction(1)] * m + [Fraction(0)])
    b.append(Fraction(1))
    A.append([Fraction(2 * len(Q) - n) for Q in qks] + [Fraction(0)])
    b.append(Fraction(0))
    covs = []
    for Q in qks:
        c1 = set(Q)
        for u in Q:
            c1.update(adj[u])
        covs.append(c1)
    for x in range(n):
        row = [Fraction(-1) if x in covs[i] else Fraction(0) for i in range(m)] + [Fraction(1)]
        A.append(row)
        b.append(Fraction(0))
    opt, x_opt, dual = simplex_max(c, A, b)
    return opt >= Fraction(1, 2), opt, x_opt, dual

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

for n in range(4, 9):
    for trial in range(30):
        p = rng.uniform(0.18, 0.55)
        adj = rand_sf_sinkfree(n, p, allow_digons=(trial % 2 == 0), rng=rng)
        if adj is None:
            continue
        total += 1
        qmin = collect_thm12_qks(n, adj, only_minimizers=True)
        ok_min, t_min, _, _ = check_fsp_exact(n, adj, qmin)
        if not ok_min:
            fail_min += 1
            if first_fail_min is None:
                first_fail_min = (n, adj, t_min, qmin)
            qall = collect_thm12_qks(n, adj, only_minimizers=False)
            ok_all, t_all, _, dual_all = check_fsp_exact(n, adj, qall)
            if not ok_all:
                fail_all += 1
                if first_fail_all is None:
                    first_fail_all = (n, adj, t_all, qall, dual_all)

print(f"Tested {total} sink-free SF digraphs (n=4..8):")
print(f"  Minimizer-only Thm 1.2 lift family FSP failures: {fail_min}/{total}")
print(f"  All-vertex Thm 1.2 lift family FSP failures:     {fail_all}/{total}")
if first_fail_min:
    n, adj, t_min, qmin = first_fail_min
    print(f"  First minimizer-only failure: n={n}, t_opt={t_min}, #QKs={len(qmin)}, adj={adj}")
if first_fail_all:
    n, adj, t_all, qall, dual_all = first_fail_all
    print(f"  First all-vertex failure: n={n}, t_opt={t_all}, #QKs={len(qall)}, adj={adj}")
    print(f"    dual={dual_all}")
