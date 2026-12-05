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

rng = random.Random(2026)
n = 7
allm = (1<<n)-1
got_bi = False; got_b2 = False; got_any_phi = False
for trial in range(30000):
    out = [0]*n; inn = [0]*n
    for i in range(n):
        for j in range(i+1, n):
            r = rng.random()
            if r < 0.36: out[i] |= 1<<j; inn[j] |= 1<<i
            elif r < 0.72: out[j] |= 1<<i; inn[i] |= 1<<j
    if any(inn[i]==0 for i in range(n)): continue
    def np(S):
        r = S
        for i in range(n):
            if (S>>i)&1: r |= out[i]
        return r
    if any(np(np(1<<i)) == allm for i in range(n)): continue
    a2 = True
    for i in range(n):
        for j in range(i+1, n):
            if ((out[i]>>j)&1) or ((out[j]>>i)&1): continue
            for k in range(j+1, n):
                if not (((out[i]>>k)&1) or ((out[k]>>i)&1) or ((out[j]>>k)&1) or ((out[k]>>j)&1)):
                    a2 = False; break
    if not a2: continue
    for _ in range(40):
        w = [rng.randint(1, 20) for _ in range(n)]
        W, m2p, mbi, mb2, mb12, mqk, I_s, B_s, vqk = eval_a2(n, out, inn, w)
        if not got_any_phi and m2p < W:
            got_any_phi = True
            arcs = [(u,v) for u in range(n) for v in range(n) if (out[u]>>v)&1]
            print("FOUND Phi<1/2!", w, f"Phi={Fraction(m2p,2*W)} BI*={Fraction(mbi,W)} B2={Fraction(mb2,W)} B12={Fraction(mb12,W)} maxQK={Fraction(mqk,W)} B*={B_s}")
            print("  arcs =", arcs)
        if not got_bi and m2p < W and 2*mbi < W and B_s != 0:
            got_bi = True
            arcs = [(u,v) for u in range(n) for v in range(n) if (out[u]>>v)&1]
            print("FOUND W7_break_BIstar (B*!=empty)!", w, f"Phi={Fraction(m2p,2*W)} BI*={Fraction(mbi,W)} B2={Fraction(mb2,W)} B12={Fraction(mb12,W)} maxQK={Fraction(mqk,W)}")
            print("  arcs =", arcs)
        if not got_b2 and m2p < W and 2*mb2 < W:
            got_b2 = True
            arcs = [(u,v) for u in range(n) for v in range(n) if (out[u]>>v)&1]
            print("FOUND W7_break_B2!", w, f"Phi={Fraction(m2p,2*W)} BI*={Fraction(mbi,W)} B2={Fraction(mb2,W)} B12={Fraction(mb12,W)} maxQK={Fraction(mqk,W)}")
            print("  arcs =", arcs)
    if got_bi and got_b2: break
print("Done:", got_any_phi, got_bi, got_b2)
