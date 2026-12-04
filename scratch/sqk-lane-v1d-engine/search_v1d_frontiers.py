import random

# 1. Check smaller variants of D_sink!
# General D_sink(H, r, s_vec):
#   t = 0
#   a = 1 (with 0 -> 1, and 1 -> all of H, and 1 -> A_1..A_r)
#   H = digraph on k vertices (all of H -> 0, and each h_i -> B_{i,1}..B_{i,s})
# For ANY independent set S subset H (nonempty):
#   S covers N^+_H[S] leaf-groups of H, misses |H \ N^+_H[S]| * s leaves of H, AND misses r leaves of A!
#   Wait: if S is NOT a QK of H, some vertex of H might not be 2-dominated by S (still S must be extended to QK of H!).
#   So let m(H) = min over Q in Q(H) of (|Q| + s * |H \ N^+_H[Q]|) + r.
#   Wait: if 0 in Q, Q = {0} u B has size 1 + k * s!
#   Total vertices n = 2 + k + r + k * s.
#   We want min(1 + k*s, min_{Q in Q(H)} (|Q| + r + s*(k - |N^+_H[Q]|))) > floor(n / 2)!

# Let's check for small tournaments/digraphs H:
# H = C_3 (k=3): every Q in Q(C_3) has |Q|=1, |N^+[Q]|=2, so misses 1*s.
#   Need min(1 + 3s, 1 + r + s) > floor((5 + r + 3s)/2).
#   Best r = 2s: need 1 + 3s > floor((5 + 5s)/2) => 2 + 6s >= 6 + 5s => s >= 4 => n = 25!
#   Wait: what if r = 2s - 1? min(1+3s, 2s+s) = 3s, n = 4 + 5s, floor(n/2) = 2 + floor(5s/2).
#   For s=5: 3s=15, floor(29/2)=14 -> n=29 (worse than 25).
#   What if s_1, s_2, s_3 are NOT equal?
#   Check all (r, s1, s2, s3) for H = C_3 with n < 25!
best_c3 = None
for n_try in range(10, 26):
    for r in range(0, n_try):
        for s1 in range(0, n_try):
            for s2 in range(0, n_try):
                s3 = n_try - 5 - r - s1 - s2
                if s3 < 0: continue
                # Q with 0: 1 + s1 + s2 + s3
                # Q with 2 (covers s1, s2, misses s3): 1 + r + s3
                # Q with 3 (covers s2, s3, misses s1): 1 + r + s1
                # Q with 4 (covers s3, s1, misses s2): 1 + r + s2
                val = min(1 + s1 + s2 + s3, 1 + r + s1, 1 + r + s2, 1 + r + s3)
                if val > n_try // 2:
                    if best_c3 is None:
                        best_c3 = (n_try, r, s1, s2, s3, val)
print("Smallest D_sink(C_3) CE:", best_c3)

# What if H = K_4 (tournament on 4 vertices) or T_5 (regular tournament on 5 vertices)?
# On T_5 (regular out-deg 2, k=5): each v covers 1+2=3, misses 2!
#   0 in Q: 1 + 5s
#   v in Q: 1 + r + 2s
#   Set r = 3s: n = 7 + 8s, |Q| = 1 + 5s.
#   s=1: n=15, |Q|=6 <= 7
#   s=2: n=23, |Q|=11 <= 11 (TIGHT!)
#   s=3: n=31, |Q|=16 > 15!
#   Wait: what if r = 3s - 1? s=2: n=22, |Q|=min(11, 10)=10 <= 11.
#   What about s_vec slightly unequal on T_5 at n=23?
#   At n=23: need val >= 12. 1 + sum(s_i) >= 12 => sum(s_i) >= 11.
#   And for each v in T_5, 1 + r + sum(missed by v) >= 12 => r + sum(missed) >= 11.
#   Summing over all 5 vertices of T_5: 5r + 2*sum(s_i) >= 55 => 5r >= 55 - 2*sum(s_i).
#   Since n = 7 + r + sum(s_i) = 23 => r = 16 - sum(s_i), so 5(16 - S) + 2S >= 55 => 80 - 3S >= 55 => 3S <= 25 => S <= 8, contradicting S >= 11!
#   What about n=25 on T_5? Need val >= 13 => S >= 12, r = 18 - S, 5(18 - S) + 2S >= 60 => 90 - 3S >= 60 => S <= 10, contradicting S >= 12!

# WAIT A SECOND! What if we REPLACE a=1 by a 2-vertex or k-vertex gadget, OR use MULTIPLE copies of t's out-neighbors,
# OR use a NON-SINK core with smaller base overhead (e.g., 4 vertices instead of 5)?!
# Check 4-vertex core: t=0, a=1, H on 2 vertices? No, on 2 vertices H is either E_2 (independent) or K_2 (1 vertex covers both!).
# So H MUST have NO vertex that 1-dominates all of H, AND no independent set that 1-dominates all of H!
# The smallest digraph with NO out-kernel is C_3 (3 vertices)!
# Therefore, the smallest core {t, a} u H with H kernel-less has |core| = 2 + 3 = 5, giving n = 25!

# WAIT A SECOND!! What if t has NO a=1, and instead 0 -> H directly?
# No, if 0 -> b_i directly, then 0 -> b_i -> B_i covers B_i!
# What if 0 -> a_1 -> b_1, 0 -> a_2 -> b_2, 0 -> a_3 -> b_3? That's MORE vertices, not fewer!

# 2. CHECK: Can we get a 4-colorable / 2-KP counterexample using a DIFFERENT core where H is 3-colorable (like C_3)
#    and NOT completely joined to {t, a}?!
# Wait: earlier we saw if we delete 4 -> 0, then {0, 4} is independent.
# What if we SUBDIVIDE 1 -> 4? That adds a vertex.
# What if we test ALL 4-colorable digraphs on n=7..14 with leaf-weights (exact fractional LP / greedy)?
# Even better: test if ANY 4-colorable (2-KP) digraph on n=5..9 has a leaf-weighted V1D-SQK violation
# (meaning: assign nonnegative integer leaf-counts L(v) >= 0 to each vertex v, where each leaf of v is a sink with unique in-neighbor v!
#  Note: adding sink leaves to a 4-colorable digraph KEEPS IT 4-COLORABLE!!
#  Because each leaf has degree 1, so it can be colored with any of the 3 other colors!!
#  AND adding sink leaves to a 2-KP digraph KEEPS IT 2-KP!!
#  Because each leaf has in-degree 1, out-degree 0, so put it in the OPPOSITE part from its parent — wait:
#  any independent set of leaves added to an out-kernel-perfect digraph D[V_i] keeps D[V_i] out-kernel-perfect!
#  Wait: check that! If v is a sink (out-degree 0) in D[V_i], any induced subdigraph H containing v:
#  take an out-kernel K of H - v; if K has an arc to v, K is an out-kernel of H; else K u {v} is an out-kernel of H!
#  YES!! Adding sink leaves preserves BOTH 4-colorability AND 2-KP!!)

# SO: A core D_core (4-colorable or 2-KP) has a sink-leaf blowup violating V1D-SQK IFF
# there exists nonnegative weights w on V(D_core) with sum(w) = 1 such that
# for EVERY V1D-QK Q of (D_core, t), w(V(D_core) \ N^+[Q]) > 1/2
# (equivalently, w(N^+[Q]) < 1/2 for EVERY V1D-QK Q of (D_core, t)!!)!
# WAIT A SECOND!! STOP EVERYTHING!!
# READ THAT EQUIVALENCE AGAIN!!
# If we attach L(v) sink leaves to each vertex v in D_core, then a V1D-QK Q of D_core misses all leaves of V \ N^+[Q]!
# So its lifted size is |Q| + sum_{v not in N^+[Q]} L(v)!
# Therefore, D_core has a sink-leaf blowup refuting V1D-SQK IFF
#   val_1DOM_V1D(D_core, t) := max_{p dist on V1D-QKs} min_v Pr_{Q ~ p}[v in N^+[Q]] < 1/2!!
# (For D_sink's 5-vertex core: Q0={0} has N^+[Q0]={0,1}; Q1={2} has N^+={2,3,0}; Q2={3} has {3,4,0}; Q3={4} has {4,2,0}.
#  With w(1)=2/5, w(2)=w(3)=w(4)=1/5: every Q has w(N^+[Q]) = 2/5 < 1/2! That's WHY D_sink(2s,s) has ratio 1 - 2/5 = 3/5 > 1/2!!)

from probe_all_t2 import all_qks, v1d_qks, get_in, reach1_set

def min_max_dom1_prob(n, out, t):
    """Using multiplicative weights / simplex-lite, check if there is w >= 0, sum w = 1
    with w(N^+[Q]) < 1/2 for ALL V1D-QKs Q of (D, t)!"""
    qks = all_qks(n, out)
    vq = v1d_qks(n, out, t, qks)
    if not vq:
        return 0.0, None
    r1s = [reach1_set(n, out, q) for q in vq]
    # Fast check: multiplicative weights for max_w min_Q w(N^+[Q])? No, we want MIN_w MAX_Q w(N^+[Q])!
    # Minimize over w in simplex of max_Q w(N^+[Q])!
    # Use subgradient / Frank-Wolfe / MWU for min_p max_v ... dual is max_p min_v Pr[v in N^+[Q]]!
    # Maintain distribution p over vq (uniform init), find v with min_v Pr_p[v in N^+[Q]],
    # actually easier: maintain w on vertices, update w by decreasing vertices in argmax_Q w(N^+[Q])!
    w = [1.0 / n] * n
    best_val = 1.0
    best_w = None
    for it in range(1, 400):
        # find Q maximizing w(N^+[Q])
        best_q_val = -1.0
        best_r = 0
        for r in r1s:
            s = sum(w[v] for v in range(n) if (r >> v) & 1)
            if s > best_q_val:
                best_q_val = s
                best_r = r
        if best_q_val < best_val:
            best_val = best_q_val
            best_w = list(w)
            if best_val < 0.495:
                return best_val, best_w
        # multiplicative update: decrease weight on vertices in best_r
        eta = 0.25 / (it ** 0.5)
        for v in range(n):
            if (best_r >> v) & 1:
                w[v] *= (1.0 - eta)
        tot = sum(w)
        if tot == 0: break
        w = [x / tot for x in w]
    return best_val, best_w

# Verify on our 5-vertex core first!
out5 = [2, 28, 9, 17, 5] # 0->1, 1->2,3,4, 2->3,0, 3->4,0, 4->2,0
val5, w5 = min_max_dom1_prob(5, out5, 0)
print(f"5-vertex core test: min_w max_Q w(N^+[Q]) = {val5:.4f} (expected 0.4000)")

# NOW SEARCH 4-COLORABLE (2-KP) CORES on n=5, 6, 7, 8!
random.seed(12345)
found_4col = None
for trial in range(3000):
    n = random.choice([5, 6, 7, 8])
    cols = [random.randint(0, 3) for _ in range(n)]
    out = [0] * n
    p = random.uniform(0.3, 0.7)
    for u in range(n):
        for v in range(n):
            if cols[u] != cols[v] and random.random() < p:
                out[u] |= (1 << v)
    in_m = get_in(n, out)
    if any(in_m[v] == 0 for v in range(n)):
        continue
    for t in range(n):
        val, w = min_max_dom1_prob(n, out, t)
        if val < 0.495:
            found_4col = (n, cols, out, t, val, w)
            break
    if found_4col:
        break

print("4-colorable core with val < 1/2:", found_4col)

# ALSO SEARCH 3-COLORABLE CORES on n=5, 6, 7, 8!
found_3col = None
for trial in range(3000):
    n = random.choice([5, 6, 7, 8])
    cols = [random.randint(0, 2) for _ in range(n)]
    out = [0] * n
    p = random.uniform(0.3, 0.7)
    for u in range(n):
        for v in range(n):
            if cols[u] != cols[v] and random.random() < p:
                out[u] |= (1 << v)
    in_m = get_in(n, out)
    if any(in_m[v] == 0 for v in range(n)):
        continue
    for t in range(n):
        val, w = min_max_dom1_prob(n, out, t)
        if val < 0.495:
            found_3col = (n, cols, out, t, val, w)
            break
    if found_3col:
        break
print("3-colorable core with val < 1/2:", found_3col)
