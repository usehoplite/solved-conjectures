#!/usr/bin/env python3
"""Independent exact brute-force verification of C_18({2, 5, 15, 17})."""
from fractions import Fraction

n = 18
S = [2, 5, 15, 17]
adj = {u: {(u + s) % n for s in S} for u in range(n)}
in_adj = {u: {(u - s) % n for s in S} for u in range(n)}

oriented = all(not (v in adj[u] and u in adj[v]) for u in range(n) for v in range(n))
print(f"n={n}, S={S}, oriented={oriented}, d+={len(adj[0])}, d-={len(in_adj[0])}")

def closed_out(verts, sub=None):
    res = set(verts)
    for u in verts:
        res |= adj[u] if sub is None else (adj[u] & sub)
    return res

def closed_out2(verts, sub=None):
    n1 = closed_out(verts, sub)
    n2 = set(n1)
    for w in n1:
        n2 |= adj[w] if sub is None else (adj[w] & sub)
    return n2

def is_indep(Q):
    return all(v not in adj[u] for u in Q for v in Q)

def is_qk(Q, sub=None):
    V = set(range(n)) if sub is None else sub
    return is_indep(Q) and closed_out2(Q, sub) == V

reachable = {0}
frontier = {0}
while frontier:
    nxt = set()
    for u in frontier:
        nxt |= adj[u] - reachable
    reachable |= nxt
    frontier = nxt
print(f"strongly_connected={len(reachable)==n}, is_king(0)={len(closed_out2({0}))==n}, |N^++[0]|={len(closed_out2({0}))}")

in_dom = any(u != v and (in_adj[u] | {u}) <= (in_adj[v] | {v}) for u in range(n) for v in range(n))
print(f"in_domination_free={not in_dom}")

v = 0
Np = adj[v] | {v}
Nm = in_adj[v]
M = sorted(set(range(n)) - (Np | Nm))
M_set = set(M)
print(f"N^+[0] = {sorted(Np)}")
print(f"N^-(0) = {sorted(Nm)}")
print(f"M(0)   = {M} (size {len(M)})")

qks_M = []
bad_type1 = []
good_all = []
for mask in range(1 << len(M)):
    Qp = {M[i] for i in range(len(M)) if (mask >> i) & 1}
    if is_qk(Qp, M_set):
        qks_M.append(Qp)
        Q = Qp | {v}
        ok_qk = is_qk(Q)
        uncov = sorted(set(range(n)) - closed_out2(Q))
        cov_D = len(closed_out(Q))
        cov_M = sorted(closed_out(Qp, M_set))
        if not ok_qk:
            bad_type1.append((sorted(Qp), uncov, cov_D, cov_M))
        else:
            good_all.append((sorted(Qp), cov_D, cov_M))

print(f"\nTotal QKs of D[M(0)]: {len(qks_M)}")
print(f"Type-1 bad QKs (where {{0}} U Q' is NOT a QK of D): {len(bad_type1)}")
for qp, uncov, cov_D, cov_M in bad_type1:
    print(f"  Q'={qp}: fails to 2-dominate {uncov} in D; |N_D^+[{{0}} U Q']|={cov_D}/18; N^+_{{M(0)}}[Q']={cov_M}")

print(f"Good QKs (where {{0}} U Q' IS a QK of D): {len(good_all)}")
for qp, cov_D, cov_M in good_all:
    print(f"  Q'={qp}: |N_D^+[{{0}} U Q']|={cov_D}/18; N^+_{{M(0)}}[Q']={cov_M}")

pairs = []
for i in range(len(bad_type1)):
    for j in range(i + 1, len(bad_type1)):
        c1 = set(bad_type1[i][3])
        c2 = set(bad_type1[j][3])
        if c1 | c2 == M_set:
            pairs.append((bad_type1[i][0], bad_type1[j][0], sorted(c1), sorted(c2)))

print(f"\nPairs of Type-1 bad QKs covering ALL of M(0) (certifying val >= 1/2 with mu = 1/2, 1/2): {len(pairs)}")
for q1, q2, c1, c2 in pairs:
    print(f"  Q'_1={q1} (cov_M={c1})  U  Q'_2={q2} (cov_M={c2})  ==  M(0)!")

for vv in range(n):
    q1 = {(u + vv) % n for u in pairs[0][0]}
    q2 = {(u + vv) % n for u in pairs[0][1]}
    Mv = set(range(n)) - (adj[vv] | {vv} | in_adj[vv])
    assert q1 <= Mv and q2 <= Mv
    assert is_qk(q1, Mv) and is_qk(q2, Mv)
    assert not is_qk(q1 | {vv}) and not is_qk(q2 | {vv})
    assert (closed_out(q1, Mv) | closed_out(q2, Mv)) == Mv
print("\nEXACT VERIFICATION PASSED AT ALL 18 VERTICES!")
