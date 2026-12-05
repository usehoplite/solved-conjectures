import random
from fractions import Fraction

# Quick deterministic check of W8_tight_PB:
# Take n=8: two copies of C_4? No, alpha(C_4 + C_4) = 4.
# Take n=8 with alpha=2:
# If we have a 7-vertex digraph where 0 is NOT in V_QK (e.g., 0->1,2; 3,4,5,6->0),
# let's find one with Phi_QK < 1/2 AND BI* < 1/2!
def eval_a2(n, out, inn, w):
    allm = (1<<n)-1
    def np(S):
        r = S
        for i in range(n):
            if (S>>i)&1: r |= out[i]
        return r
    def npp(S): return np(np(S))
    def wm(S): return sum(w[i] for i in range(n) if (S>>i)&1)
    iss = []
    for i in range(n):
        iss.append(1<<i)
        for j in range(i+1, n):
            if not ((out[i]>>j)&1) and not ((out[j]>>i)&1):
                iss.append((1<<i)|(1<<j))
    qks = [S for S in iss if npp(S) == allm]
    v_qk = 0
    for q in qks: v_qk |= q
    W = sum(w)
    I_star = max(iss, key=lambda S: (wm(np(S)), np(S).bit_count()))
    B_star = allm ^ npp(I_star)
    max_2phi = 0
    for v in range(n):
        if not ((v_qk>>v)&1): continue
        mqk = 0
        for u in range(n):
            if u != v and not ((out[v]>>u)&1) and not ((out[u]>>v)&1):
                if npp((1<<v)|(1<<u)) == allm: mqk |= 1<<u
        val = 2*wm(np(1<<v)) + wm(mqk)
        if val > max_2phi: max_2phi = val
    max_bi = max((wm(np(q)) for q in qks if (q & B_star) == q), default=0)
    max_b2 = 0; max_b12 = 0
    for S in iss:
        if 2*wm(np(S)) <= W: continue
        BS = allm ^ npp(S)
        if not BS: continue
        for q in qks:
            if (q & BS) == q:
                v = wm(np(q))
                if v > max_b12: max_b12 = v
                if S.bit_count() == 2 and v > max_b2: max_b2 = v
    max_qk = max(wm(np(q)) for q in qks)
    return W, max_2phi, max_bi, max_b2, max_b12, max_qk, I_star, B_star, v_qk

# Construct n=7 where 0 is NOT in V_QK:
# B({0}) = {4, 5, 6} (a C_3: 4->5->6->4), ALL of 4,5,6 -> 0 (so 0 not in V_QK!).
# 0 -> 1, 2; 1, 2 -> 3; 3 -> 0? No, 3 can point to 0.
# To keep alpha <= 2: {1,2,3} tournament (1->2->3->1) and between {1,2,3} and {4,5,6}:
# 1,2 have NO arcs to 4,5,6 (so 4,5,6 in B({0})!).
# 4,5,6 -> 1,2? Wait: if 4,5,6 -> 1,2, then 4 has huge out-degree!
# Instead, leave SOME non-edges between {1,2} and {4,5,6}: e.g., 4->1, 5->2, 6->1,2?
# Wait: if 4 is non-adj to 2, and 1->2, can we have an IS of size 3?
# {4, 2, ?}: 4 adj to 0, 5, 6, 1; 2 adj to 0, 1, 3. So {4, 2} has NO common non-neighbor if 4 adj to 3!
rng = random.Random(101)
n = 7
for trial in range(5000):
    out = [0]*n; inn = [0]*n
    def add(u, v): out[u] |= 1<<v; inn[v] |= 1<<u
    # 0 -> 1, 2; 4,5,6 -> 0; 4->5->6->4
    add(0,1); add(0,2)
    add(4,0); add(5,0); add(6,0)
    add(4,5); add(5,6); add(6,4)
    # 1,2,3 tournament + 3->0
    add(1,2); add(2,3); add(3,1); add(3,0)
    # random arcs from 3 to {4,5,6} or {4,5,6} to {1,2,3} (NO arcs from {1,2} to {4,5,6}!)
    for b in [4,5,6]:
        if rng.random() < 0.5: add(b, 1)
        if rng.random() < 0.5: add(b, 2)
        if rng.random() < 0.5: add(b, 3)
        else: add(3, b)
    # check alpha <= 2
    a2 = True
    for i in range(n):
        for j in range(i+1, n):
            if ((out[i]>>j)&1) or ((out[j]>>i)&1): continue
            for k in range(j+1, n):
                if not (((out[i]>>k)&1) or ((out[k]>>i)&1) or ((out[j]>>k)&1) or ((out[k]>>j)&1)):
                    a2 = False; break
    if not a2 or any(inn[i]==0 for i in range(n)): continue
    for w in [[10,10,10,1,1,1,1], [20,10,10,5,3,3,3], [15,12,12,8,4,4,4], [10,15,15,5,2,2,2]]:
        W, m2p, mbi, mb2, mb12, mqk, I_s, B_s, vqk = eval_a2(n, out, inn, w)
        if m2p < W and 2*mbi < W:
            arcs = [(u,v) for u in range(n) for v in range(n) if (out[u]>>v)&1]
            print("FOUND W7_break_BIstar!", w, f"Phi={Fraction(m2p,2*W)} BI*={Fraction(mbi,W)} B2={Fraction(mb2,W)} B12={Fraction(mb12,W)} maxQK={Fraction(mqk,W)}")
            print("  arcs =", arcs)
            raise SystemExit(0)
        if m2p < W and 2*mb2 < W:
            arcs = [(u,v) for u in range(n) for v in range(n) if (out[u]>>v)&1]
            print("FOUND W7_break_B2!", w, f"Phi={Fraction(m2p,2*W)} BI*={Fraction(mbi,W)} B2={Fraction(mb2,W)} B12={Fraction(mb12,W)} maxQK={Fraction(mqk,W)}")
            print("  arcs =", arcs)
            raise SystemExit(0)
print("Not found in simple template.")
