import random
from fractions import Fraction

def check_aux_A(m, r, B_in, B_out):
    # C_j has m vertices 0..m-1. V\C_j has r vertices 0..r-1.
    # Complete bipartite between C_j and V\C_j (digons allowed):
    # For every q in C_j, v in V\C_j: either q->v or v->q (or both).
    # Source-free on C_j: every q has some v with v->q.
    # M' = empty implies: NO v beats all of C_j (for every v, exists q with q->v and NOT v->q?
    # Wait: v beats all of C_j means for all q, v->q. Even with digons, if v->q for all q, then C_j subseteq N^+[v]!)
    # So for every v, exists q with NOT (v->q) (hence q->v)!
    # Check A: q1 => q2 iff exists v with q1->v and v->q2.
    A = [1 << q for q in range(m)]
    for q1 in range(m):
        for q2 in range(m):
            if q1 == q2: continue
            for v in range(r):
                if ((B_out[q1] >> v) & 1) and ((B_in[q2] >> v) & 1):
                    A[q1] |= (1 << q2)
                    break
    return A

# Wait: check if A can EVER have fractional out-domination > 1/2!
# Take any bipartite complete graph between C_j (size m) and V\C_j (size r):
# Wait: in our proof, v -> q for all q is forbidden!
# Let's test random instances for m=3,4,5,6,7, r=2..8!
rng = random.Random(42)

def min_dom_size(m, A):
    full = (1 << m) - 1
    best = m
    for mask in range(1, 1 << m):
        cov = 0
        for q in range(m):
            if (mask >> q) & 1:
                cov |= A[q]
        if cov == full:
            best = min(best, bin(mask).count('1'))
    return best

def frac_dom_le_half(m, A):
    # Check if there is a distribution over dominating sets S with Pr[q in S] <= 1/2 for all q
    # First check if there exists a dominating set S of size <= m/2? No, need uniform/LP!
    # Actually check if there exist TWO disjoint dominating sets (Pair-Split on A => <= 1/2!),
    # OR solve small LP / check 2-cover!
    full = (1 << m) - 1
    doms = []
    for mask in range(1, 1 << m):
        cov = 0
        for q in range(m):
            if (mask >> q) & 1: cov |= A[q]
        if cov == full:
            doms.append(mask)
    # Check if any two dominating sets are disjoint
    for i in range(len(doms)):
        for j in range(i, len(doms)):
            if (doms[i] & doms[j]) == 0:
                return True, (doms[i], doms[j])
    return False, doms

for m in [3, 4, 5, 6]:
    fails = 0
    total = 0
    for trial in range(3000):
        r = rng.randint(2, m + 2)
        B_out = [0] * m # q -> v
        B_in  = [0] * m # v -> q
        for q in range(m):
            for v in range(r):
                c = rng.randint(0, 2) # 0: q->v, 1: v->q, 2: both
                if c == 0: B_out[q] |= (1 << v)
                elif c == 1: B_in[q] |= (1 << v)
                else: B_out[q] |= (1 << v); B_in[q] |= (1 << v)
        # Require: every q has >=1 in-neighbor v, and NO v beats all of C_j
        if any(B_in[q] == 0 for q in range(m)): continue
        if any(all((B_in[q] >> v) & 1 for q in range(m)) for v in range(r)): continue
        total += 1
        A = check_aux_A(m, r, B_in, B_out)
        ok, info = frac_dom_le_half(m, A)
        if not ok:
            fails += 1
            if fails == 1:
                print(f"FAIL disjoint doms at m={m}, r={r}: A={[bin(x) for x in A]}")
    print(f"m={m}: total={total}, fails_disjoint_doms={fails}")
