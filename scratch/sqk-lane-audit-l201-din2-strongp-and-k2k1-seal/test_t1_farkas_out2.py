import random
from itertools import combinations
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

def reach2(n, out, S):
    n1 = set(S)
    for u in S: n1 |= out[u]
    n2 = set(n1)
    for u in n1: n2 |= out[u]
    return n2

def get_kings_and_U(n, out):
    allv = set(range(n))
    U = {u: allv - reach2(n, out, {u}) for u in range(n)}
    K = {u for u in range(n) if not U[u]}
    return K, allv - K, U

def is_alpha_le_2(n, out):
    adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
    for a, b, c in combinations(range(n), 3):
        if b not in adj[a] and c not in adj[a] and c not in adj[b]:
            return False
    return True

def is_semicomplete(B, out):
    return all(v in out[u] or u in out[v] for u, v in combinations(B, 2))

def is_source_free(n, out):
    return all(any(v in out[u] for u in range(n)) for v in range(n))

def all_qks(n, out):
    qks = []
    for r in range(1, 3):
        for S in combinations(range(n), r):
            if r == 2 and (S[1] in out[S[0]] or S[0] in out[S[1]]):
                continue
            if len(reach2(n, out, S)) == n:
                n1 = set(S)
                for u in S: n1 |= out[u]
                qks.append((frozenset(S), frozenset(n1)))
    return qks

def solve_jss_t(n, qks):
    # Maximize t s.t. sum mu_j = 1, mu_j >= 0,
    # for all v: sum_{v in N+[Q_j]} mu_j >= t, and sum_{v not in Q_j} mu_j >= t
    m = len(qks)
    # vars: [mu_0, ..., mu_{m-1}, t]
    c = [0.0]*m + [-1.0]
    A_ub = []
    b_ub = []
    for v in range(n):
        row1 = [-(1.0 if v in n1 else 0.0) for _, n1 in qks] + [1.0]
        A_ub.append(row1); b_ub.append(0.0)
        row2 = [(1.0 if v in Q else 0.0) - 1.0 for Q, _ in qks] + [1.0]
        A_ub.append(row2); b_ub.append(0.0)
    A_eq = [[1.0]*m + [0.0]]
    b_eq = [1.0]
    bounds = [(0, None)]*m + [(0, 1)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    return -res.fun if res.success else None, res.x

# Test an ABSTRACT Farkas model for Outcome II!
# Suppose B = S_cov U S_non (semicomplete), K contains v*, w, and K_other.
# v* not~ B (so {v*, b} is QK for all b in B).
# w -> S_cov, w not~ S_non (so {w, b} is QK for all b in S_non, {w} is QK).
# K_other = {y}, with y -> w -> x -> y for x in S_cov!
# Check if the QK family F = {{k} : k in K} U {{k, b} : k in K, b in B, k not~ b} U {{k1, k2} : k1, k2 in K, k1 not~ k2}
# can EVER have t* < 1/2!

# Build a concrete graph with S_cov={0}, S_non={1,2,3} (C3), v*=4 (non-adj B), w=5 (5->0, 5 non-adj {1,2,3}), y=6 (6->5, 0->6, 6 non-adj? wait alpha<=2!)
# Wait: if 5 non-adj 1 and 4 non-adj 1, then 4~5 (say 4->5 or 5->4).
# If y=6, and 6->5->0->6, what about 6 vs {1,2,3}? Since 5 not~ 1,2,3 and 4 not~ 1,2,3, 6 can have 1,2,3->6 or 6->1,2,3.
n = 7
out = {u: set() for u in range(n)}
# B = {0,1,2,3}: 1->2->3->1, 0->1,2,3 (or 1,2,3->0)
out[1].add(2); out[2].add(3); out[3].add(1)
out[0].update([1, 2, 3])
# v* = 4: non-adj to B={0,1,2,3}? Wait, to make 4 a king, 4->5->0,1,2,3? Wait 5 only -> 0!
# Let 4->6, 6->1,2,3, 6->5, 5->0, 0->6!
out[4].update([5, 6])
out[5].update([0]) # w=5: 5->0, 5 not~ {1,2,3}
out[6].update([5, 1, 2, 3]) # y=6: 6->5->0->6!
out[0].add(6)
# Need 5 to be a king: 5->0->1,2,3,6; need 5 to 2-reach 4! Add 6->4? Then 0->6->4 so 4 not in U(0)!
# Add 5->4 (digon 4<->5, or just 5->4 and 4->6->5)!
out[4].discard(5)
out[5].add(4)
# Check: 4->6->5, 4->6->1,2,3, need 4 to 2-reach 0: 4->6->... no, 6 not->0. Let 4->0? Then 4~0.
# Wait: to have v*=4 in U(b) for ALL b in B={0,1,2,3}: no b->4 and no b->x->4.
# Here N^-(4) = {5}, and no b->5! So 4 in U(b) for ALL b in {0,1,2,3}!
# To make 4 a king: 4 needs to 2-reach 0! Since 4->6->5 (dist 2 to 5), 4 needs 4->0 OR 4->x->0.
# If 4 not~ B, then 4 can't ->0, so we need another king 7 with 4->7->0 (and no b->7->4).
# Let's check this 7-vertex graph first!
K, B, U = get_kings_and_U(n, out)
print("Test7: SF=", is_source_free(n, out), "alpha<=2:", is_alpha_le_2(n, out),
      "K=", sorted(K), "B=", sorted(B), "B_semi:", is_semicomplete(B, out))
for b in sorted(B): print(f"  U({b})={sorted(U[b])}")

# Now test 200 random alpha<=2 semicomplete-B common-v* digraphs where NO v*-avoiding QK 1-covers S (pure Outcome II!)
rng = random.Random(20261205)
pure_out2 = 0
min_t_full = 1.0
min_t_restricted = 1.0
for trial in range(15000):
    n = rng.randint(6, 9)
    s_sz = rng.randint(2, n - 2)
    vstar = n - 1
    out_r = {u: set() for u in range(n)}
    b_sz = rng.randint(s_sz, n - 2)
    for i in range(b_sz):
        for j in range(i+1, b_sz):
            r = rng.random()
            if r < 0.45: out_r[i].add(j)
            elif r < 0.90: out_r[j].add(i)
            else: out_r[i].add(j); out_r[j].add(i)
    for i in range(n):
        for j in range(n):
            if i == j or (i < b_sz and j < b_sz): continue
            if rng.random() < 0.55:
                out_r[i].add(j)
    for b in range(s_sz):
        out_r[b].discard(vstar)
    in_vstar = [x for x in range(n) if vstar in out_r[x]]
    if not in_vstar:
        x = rng.randint(s_sz, n - 2)
        out_r[x].add(vstar)
        in_vstar = [x]
    for b in range(s_sz):
        for x in in_vstar:
            out_r[b].discard(x)
            if x < b_sz: out_r[x].add(b)
    if not is_source_free(n, out_r): continue
    if not is_alpha_le_2(n, out_r): continue
    K_r, B_r, U_r = get_kings_and_U(n, out_r)
    if not is_semicomplete(B_r, out_r): continue
    if not B_r: continue
    # Check if ALL of B_r shares vstar
    if not all(vstar in U_r[b] for b in B_r): continue
    qks = all_qks(n, out_r)
    # Check if Outcome I fails (no v*-avoiding QK 1-covers B_r)
    out1 = any(vstar not in Q and B_r <= n1 for Q, n1 in qks)
    if not out1:
        pure_out2 += 1
        t_full, _ = solve_jss_t(n, qks)
        # Also check ONLY QKs using v*, w (from Outcome II), and singletons {k}, {k1,k2}, {k,b}
        if t_full < min_t_full: min_t_full = t_full
        if pure_out2 <= 3:
            ws = [w for w in K_r - {vstar} if not any(w in out_r[b] for b in B_r)]
            print(f"Pure Outcome II #{pure_out2}: n={n}, |B|={len(B_r)}, |K|={len(K_r)}, ws={ws}, t*={t_full:.4f}")
print(f"Found {pure_out2} pure-Outcome-II alpha<=2 common-v* semicomplete-B instances, min t* = {min_t_full:.6f}")
