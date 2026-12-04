import random
from fractions import Fraction

def get_in(n, out):
    in_m = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_m[v] |= (1 << u)
            m ^= lsb
    return in_m

def reach2_set(n, out, mask):
    n1 = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n1 |= out[u]
        m ^= lsb
    n2 = 0
    m = n1
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n2 |= out[u]
        m ^= lsb
    return mask | n1 | n2

def reach1_set(n, out, mask):
    n1 = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n1 |= out[u]
        m ^= lsb
    return mask | n1

def all_qks(n, out):
    in_m = get_in(n, out)
    adj = [out[v] | in_m[v] for v in range(n)]
    full = (1 << n) - 1
    qks = []
    def bt(idx, mask, forbidden, dom1, dom2):
        if idx == n:
            if (mask | dom1 | dom2) == full:
                qks.append(mask)
            return
        bt(idx + 1, mask, forbidden, dom1, dom2)
        if not (forbidden & (1 << idx)):
            n1 = out[idx]
            n2 = 0
            mm = n1
            while mm:
                lsb = mm & -mm
                v = lsb.bit_length() - 1
                n2 |= out[v]
                mm ^= lsb
            bt(idx + 1, mask | (1 << idx), forbidden | adj[idx] | (1 << idx), dom1 | n1, dom2 | n2)
    bt(0, 0, 0, 0, 0)
    return qks

def v1d_qks(n, out, t, qks=None):
    if qks is None:
        qks = all_qks(n, out)
    in_t = get_in(n, out)[t] | (1 << t)
    return [q for q in qks if (q & in_t) != 0]

# --- TEST 2.3: 2-KP / 4-colorable ---
# Idea for 2-KP (V = V1 u V2, each out-kernel-perfect):
# Wait: does every 2-KP source-free digraph have TWO DISJOINT QKs Q1, Q2 such that at least one 1-dominates t?
# Wait: even better, for ANY source-free 2-KP digraph with V = V1 u V2 and t in V1:
# Let K1 be an out-kernel of D[V1]. Then t in N^+_{D[V1]}[K1].
# Let K2 be an out-kernel of D[V2 \ N^+_D[K1]]. Wait: K1 u K2 might have arcs from K2 to K1!
# Standard 2-KP QK construction:
# Let K1 be an out-kernel of D[V1], K2 an out-kernel of D[V2].
# D[K1 u K2] is bipartite!
# In ANY bipartite digraph B = (A, B), EVERY vertex in A u B is 1-dominated by ANY out-kernel of B!
# Wait: we want t in N^+_D[Q], where Q subseteq K1 u K2 is an out-kernel of D[K1 u K2]!
# If t in K1: then Q 1-dominates K1, so t in N^+_D[Q] AUTOMATICALLY!!
# What if t NOT in K1? Then t in N^+_{D[V1]}(K1), so Q only 2-dominates t!
# Wait: how do we FORCE t in K1 (or an in-neighbor of t in Q)?!
# Take K1' = out-kernel of D[V1 \ N^+_{D[V1]}[t]]!
# Wait: if K1' intersects N^-_{D[V1]}(t), then let K1 = K1' (still an out-kernel of D[V1]? Wait: K1' might not dominate N^+_{D[V1]}(t)!)
# NO! Just put t IN V1' = V1 \ N^+_{D[V1]}(t) \ N^-_{D[V1]}(t)!
# Better: test if in a 2-KP digraph, we can ALWAYS find Q in Q(D) with t in N^+[Q] and |Q| <= floor(n/2)
# by checking: what is the size of Q when we force t in N^+[Q] using bipartite out-kernels?

def find_out_kernel_bipartite(n, out, subset_mask, partA_mask):
    """Find an out-kernel of induced bipartite digraph D[subset_mask] with bipartition (A, B)."""
    # Gale-Shapley / Richardson algorithm on bipartite digraph!
    # Actually for small n just backtrack or greedy; let's implement Richardson's exact algorithm!
    # Wait: in a bipartite digraph (A, B), is there an out-kernel? YES, by Richardson's theorem (no odd directed cycles).
    # Even simpler: in any bipartite digraph (A, B), let's find ALL out-kernels for small n, or Richardson:
    # Let's just use backtracking on subset_mask (fast for n<=12)
    in_m = get_in(n, out)
    verts = [v for v in range(n) if (subset_mask & (1 << v))]
    adj = [((out[v] | in_m[v]) & subset_mask) for v in range(n)]
    res = []
    def bt(i, mask, forb, dom):
        if i == len(verts):
            if (mask | dom) == subset_mask:
                res.append(mask)
            return
        v = verts[i]
        bt(i + 1, mask, forb, dom)
        if not (forb & (1 << v)):
            bt(i + 1, mask | (1 << v), forb | adj[v] | (1 << v), dom | (out[v] & subset_mask))
    bt(0, 0, 0, 0)
    return res

# Test a simple 2-KP idea on 4-colorable digraphs:
# Idea: Partition V = V1 u V2 (each bipartite). WLOG t in V1.
# Consider ALL QKs of D obtained by:
#   Option A: Let Q_t be an out-kernel of D[V1 \ N^+[t]]... wait: what about Lemma 0 on D?
#   Option B: Take D' = D - N^+_D[t]. Notice D' is STILL 2-KP!!
#   WAIT A SECOND!!
#   STOP EVERYTHING!!
#   IF D IS 2-KP, THEN D' = D - N^+_D[t] IS STILL 2-KP!!
#   Wait: D' might have sources! So D' might NOT have a QK of size <= |V(D')|/2!
#   HOWEVER: what if we test whether 2-disjoint-QKs holds for D[V \ {t}] or something?
# Let's check what happens to |Q| for 2-KP!

random.seed(7)
# Check: on 4-colorable source-free digraphs, what is max over (D,t) of min_{Q in V1D-QK} |Q| / n?
# And what if we check 2-KP where V1, V2 are bipartite:
# Does there ALWAYS exist a QK Q of D with t in N^+[Q] and |Q| <= |V1| or |Q| <= floor(n/2)?
# Wait: let's test if for EVERY 2-KP source-free digraph, there exists a QK Q with t in N^+[Q] and |Q| <= floor(n/2),
# AND test whether there exist TWO DISJOINT QKs (Q1, Q2) where Q1 1-dominates t, OR if we can bound |Q| directly!
max_ratio = Fraction(0)
no_disjoint_pair_with_v1d = 0
tested = 0
for trial in range(400):
    n = 7
    cols = [random.randint(0, 3) for _ in range(n)]
    out = [0] * n
    for u in range(n):
        for v in range(n):
            if cols[u] != cols[v] and random.random() < 0.35:
                out[u] |= (1 << v)
    in_m = get_in(n, out)
    if any(in_m[v] == 0 for v in range(n)):
        continue
    tested += 1
    qks = all_qks(n, out)
    for t in range(n):
        vq = v1d_qks(n, out, t, qks)
        mn = min(q.bit_count() for q in vq)
        if Fraction(mn, n) > max_ratio:
            max_ratio = Fraction(mn, n)
        # Check if there exists Q1 in vq and Q2 in qks with Q1 & Q2 == 0 and |Q1| <= |Q2|?
        # No, just Q1 in vq and Q2 in qks with Q1 & Q2 == 0! (If Q1 & Q2 == 0, still need |Q1| <= |Q2|!)
        has_smaller_disj = any((q1 & q2) == 0 and q1.bit_count() <= q2.bit_count() for q1 in vq for q2 in qks)
        if not has_smaller_disj:
            no_disjoint_pair_with_v1d += 1

print(f"4-col n=7: tested={tested}, max min|Q|/n = {max_ratio}, no (Q1 in V1D, Q2 in QK, Q1 n Q2=0, |Q1|<=|Q2|): {no_disjoint_pair_with_v1d}")
