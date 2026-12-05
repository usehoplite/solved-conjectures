import sys
from fractions import Fraction
from itertools import permutations

def N1_closed(adj, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def is_indep(adj, mask):
    m = mask
    while m:
        lsb = m & -m
        if adj[lsb.bit_length() - 1] & mask:
            return False
        m ^= lsb
    return True

def is_dag(adj, mask):
    rem = mask
    while rem:
        found = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (adj[u] & rem) == 0:
                found |= lsb
            m ^= lsb
        if not found:
            return False
        rem ^= found
    return True

def canon(adj):
    n = len(adj)
    best = None
    for p in permutations(range(n)):
        inv = [0] * n
        for i, v in enumerate(p):
            inv[v] = i
        a = [0] * n
        for u in range(n):
            m = adj[p[u]]
            nm = 0
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                nm |= 1 << inv[v]
                m ^= lsb
            a[u] = nm
        t = tuple(a)
        if best is None or t < best:
            best = t
    return best

def exact_max_eps(cons, n=6):
    rows = [list(c) for c in cons]
    for j in range(n):
        e = [0] * n
        e[j] = 1
        rows.append(e)
    from scipy.optimize import linprog
    import numpy as np
    m = len(rows)
    A_ub = np.array(rows, dtype=float).T
    b_ub = np.zeros(n)
    A_eq = np.ones((1, m))
    b_eq = np.array([1.0])
    c_obj = np.zeros(m)
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    if res.success:
        lams = [Fraction(x).limit_denominator(10000) for x in res.x]
        if sum(lams) > 0:
            ok = all(sum(lams[k] * rows[k][j] for k in range(m)) <= 0 for j in range(n))
            if ok:
                return False, lams
    A_ub_p = np.hstack([-np.array(rows, dtype=float), np.ones((m, 1))])
    b_ub_p = np.zeros(m)
    A_eq_p = np.array([[1.0]*n + [0.0]])
    b_eq_p = np.array([1.0])
    c_p = np.array([0.0]*n + [-1.0])
    res_p = linprog(c_p, A_ub=A_ub_p, b_ub=b_ub_p, A_eq=A_eq_p, b_eq=b_eq_p, bounds=[(0, None)]*n + [(None, 1.0)], method='highs')
    return (res_p.success and -res_p.fun > 1e-12), res_p.x

lines = [list(map(int, line.split())) for line in sys.stdin if line.strip()]
print(f"Loaded {len(lines)} candidate 6v oriented digraphs.")
iso_classes = {}
for adj in lines:
    c = canon(adj)
    if c not in iso_classes:
        iso_classes[c] = (adj, 0)
    iso_classes[c] = (iso_classes[c][0], iso_classes[c][1] + 1)

print(f"Distinct isomorphism classes among the {len(lines)} candidates: {len(iso_classes)}")
survivors = 0
for idx, (c, (adj, cnt)) in enumerate(iso_classes.items(), 1):
    non_edges = [(u, v) for u in range(6) for v in range(u+1, 6) if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1)]
    isets = [m for m in range(1, 64) if is_indep(adj, m)]
    cons = []
    for S in isets:
        B = N1_closed(adj, S) & ~S
        cons.append([1 if (B >> v) & 1 else (-1 if (S >> v) & 1 else 0) for v in range(6)])
    bads = set()
    for S1 in isets:
        B1 = N1_closed(adj, S1) & ~S1
        H1 = 63 ^ (S1 | B1)
        if is_dag(adj, H1):
            bads.add(B1)
        else:
            for S2 in isets:
                if (S2 & H1) != S2: continue
                B2 = (N1_closed(adj, S2) & H1) & ~S2
                H2 = H1 ^ (S2 | B2)
                if is_dag(adj, H2):
                    bads.add(B1 | B2)
    for B in bads:
        cons.append([1 if (B >> v) & 1 else -1 for v in range(6)])
    feas, cert = exact_max_eps(cons)
    print(f"Class {idx}: count={cnt}, adj={adj}, #non_edges={len(non_edges)}, feasible={feas}")
    if feas:
        survivors += cnt
print(f"TOTAL EXACT SURVIVORS: {survivors} / 14,348,907")
