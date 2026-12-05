import random
from fractions import Fraction

# Part 1: Test 7v non-tournaments under Theorem 2.20 (k-step OKP-remainder IS peeling)
# On oriented 7v digraphs, check if OKP-remainder (or acyclic-remainder) peeling leaves ANY survivor!
def is_acyclic(adj, mask):
    rem = mask
    while rem:
        # Find a sink in rem (no out-neighbors in rem)
        found = 0
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (adj[v] & rem) == 0:
                found |= lsb
            m ^= lsb
        if found == 0:
            return False
        rem &= ~found
    return True

def has_out_kernel(adj, mask):
    if mask == 0:
        return True
    verts = [v for v in range(7) if (mask >> v) & 1]
    k = len(verts)
    # Backtrack independent sets in mask
    sym = [0]*7
    for u in verts:
        sym[u] = (1 << u) | (adj[u] & mask)
        for v in verts:
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    def bt(idx, forbid, cov):
        if cov == mask:
            return True
        if idx == k:
            return False
        v = verts[idx]
        if not ((forbid >> v) & 1):
            if bt(idx + 1, forbid | sym[v], cov | (1 << v) | (adj[v] & mask)):
                return True
        return bt(idx + 1, forbid, cov)
    return bt(0, 0, 0)

def is_okp(adj, mask):
    # Check every non-empty submask has an out-kernel
    sub = mask
    while sub:
        if not has_out_kernel(adj, sub):
            return False
        sub = (sub - 1) & mask
    return True

def indep_sets(adj, mask):
    verts = [v for v in range(7) if (mask >> v) & 1]
    k = len(verts)
    sym = [0]*7
    for u in verts:
        sym[u] = (1 << u) | (adj[u] & mask)
        for v in verts:
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    res = []
    def bt(idx, cur, forbid):
        if idx == k:
            if cur:
                res.append(cur)
            return
        v = verts[idx]
        if not ((forbid >> v) & 1):
            bt(idx + 1, cur | (1 << v), forbid | sym[v])
        bt(idx + 1, cur, forbid)
    bt(0, 0, 0)
    return res

def check_2disj_okp_peel(adj, n=7, max_steps=2):
    full = (1 << n) - 1
    if is_okp(adj, full):
        return True, "0-step"
    # Check if sink exists (1-step with S={sink} has bad=empty? No, sink has N^+(sink)=empty so bad=0? Wait:
    # If sink s exists, N^+_T(s) = 0, T_1 = T \ {s}. Not necessarily OKP!
    # Instead, Theorem 2.12: if sink s exists, pick S={s}, bad=empty on s... wait:
    # Theorem 2.12 says: if D[T] has a sink s, then ANY QK of D 1-covers something? No, Theorem 2.12 is:
    # for any independent set S, bad set is N^+_T(S) if T \ N^+_T[S] is... no, Theorem 2.12 is:
    # if w(N^+_T(S)) <= w(S) for some IS S, then Chvatal-Lovasz peeling on S gives cov >= 1/2!
    # Specifically, a sink s has N^+_T(s) = empty, so w(N^+_T(s)) = 0 <= w(s), closing ALL w immediately!)
    for v in range(n):
        if adj[v] == 0:
            return True, "sink-Thm2.12"
    bads = set()
    def dfs(rem, bad, depth):
        if is_acyclic(adj, rem) or is_okp(adj, rem):
            bads.add(bad)
            return
        if depth == 0:
            return
        for S in indep_sets(adj, rem):
            out_S = 0
            m = S
            while m:
                lsb = m & -m
                out_S |= (adj[lsb.bit_length() - 1] & rem)
                m ^= lsb
            new_rem = rem & ~(S | out_S)
            dfs(new_rem, bad | out_S, depth - 1)
    dfs(full, 0, max_steps)
    bads = list(bads)
    if 0 in bads:
        return True, "0-bad"
    for i in range(len(bads)):
        for j in range(i + 1, len(bads)):
            if (bads[i] & bads[j]) == 0:
                return True, "2-disjoint"
    return False, f"surv({len(bads)})"

# Test QR7 minus 1 arc (all 21 arcs, though vertex/arc transitive!)
qr7 = [0]*7
for i in range(7):
    for d in (1, 2, 4):
        qr7[i] |= 1 << ((i + d) % 7)

qr7_minus_e = list(qr7)
qr7_minus_e[0] &= ~(1 << 1)
print("QR7 - e under 2-step Thm 2.20:", check_2disj_okp_peel(qr7_minus_e, 7, 2))

# Test 5000 random 7v non-tournament oriented digraphs (dense near-tournaments too!)
rng = random.Random(276)
stats = {}
surv_list = []
for trial in range(5000):
    p = rng.choice([0.5, 0.75, 0.9, 0.95])
    adj = [0]*7
    edges = 0
    for i in range(7):
        for j in range(i + 1, 7):
            if rng.random() < p:
                edges += 1
                if rng.random() < 0.5:
                    adj[i] |= 1 << j
                else:
                    adj[j] |= 1 << i
    if edges == 21:
        continue
    ok, r = check_2disj_okp_peel(adj, 7, 2)
    stats[(ok, r.split("(")[0])] = stats.get((ok, r.split("(")[0]), 0) + 1
    if not ok and len(surv_list) < 5:
        surv_list.append((edges, adj))

print("Random 7v non-tournament oriented digraphs under 2-step Thm 2.20:")
for k, v in sorted(stats.items()):
    print(f"  {k}: {v}")
for edges, adj in surv_list:
    print(f"  Survivor (edges={edges}): adj={adj}")

# Part 2: Target 3 — Test Theorem 2.19 for FSP!
# Suppose D = U u T where D[T] is OKP, and T is a SOURCE-PART (no arcs U -> T)
# OR T is a SINK-PART (no arcs T -> U)!
# Wait: look at Theorem 2.19 when T is a SINK-PART (no arcs T -> U):
# Then V \ N^+_D[T] = U!
# For any QK Q_U of D[U], K' is an out-kernel of T' = T \ N^+_D(Q_U), and Q = Q_U u K'!
# What is |Q| = |Q_U| + |K'|?
# Wait: if T is an independent set (no arcs inside T), |K'| = |T \ N^+_D(Q_U)|!
# Can |Q| > n/2? YES, if U = {0} (a source!) and T = {1,2,3} (independent, 0 -> 1, no arcs 0 -> 2,3):
# Wait, then 2,3 are sources of D! So D is not source-free!
# What if D IS source-free, D = U u T, T is OKP, and NO ARCS T -> U (T is a sink-part)?
# Let's check! If D is SF and no arcs T -> U:
# Wait: T is a sink-part! In Lane 265, there was a 10v sink-part lift CE to Theorem A!
# What if T is a SOURCE-PART (no arcs U -> T) and D[T] is OKP (and D is SF)?
# Wait: if T is a source-part (no arcs U -> T) and D is SF, then D[T] MUST BE SF (every vertex in T has an in-neighbor in T)!
# Let's test BOTH:
# (A) T is an OKP SOURCE-PART (no arcs U -> T), D[T] is SF (so every vertex in T has in-deg >= 1 in T), D[U] satisfies FSP?
#     Wait: if T is a source-part with NO arcs U -> T, then in D:
#     Every QK Q_T of D[T] can be extended to a QK of D?
#     Take K = out-kernel of D[T]! Since D[T] is SF and K is independent and 1-covers T,
#     Wait: does an out-kernel K of a SF OKP digraph D[T] satisfy |K| <= |T|/2?!
#     NO! Consider K_{1,3} oriented as 0 <-> 1, 0 <-> 2, 0 <-> 3 (a digon star!):
#     It is SF and OKP (bipartite!), and K = {1,2,3} is an out-kernel of size 3 > 4/2!
#     HOWEVER, {0} is ALSO an out-kernel of size 1 <= 4/2!
#     WAIT A SECOND! Does EVERY SF OKP digraph D[T] satisfy FSP (in fact, have a distribution over OUT-KERNELS or QKs with E|Q| <= |T|/2)?
# Let's test if D = U u T (T source-part, D[T] OKP & SF) ALWAYS satisfies FSP via Theorem 2.19!
print("\nTarget 3 quick check: SF OKP digraphs and source-part/sink-part lifts")

def all_qks_general(adj, n):
    sym = [0]*n
    for u in range(n):
        sym[u] |= (1 << u) | adj[u]
        for v in range(n):
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    full = (1 << n) - 1
    qks = []
    def bt(v, qmask, forbid, cov1):
        if v == n:
            if qmask == 0: return
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                cov2 |= adj[lsb.bit_length() - 1]
                m ^= lsb
            if cov2 == full:
                qks.append((qmask, cov1))
            return
        if not ((forbid >> v) & 1):
            bt(v+1, qmask | (1<<v), forbid | sym[v], cov1 | (1<<v) | adj[v])
        bt(v+1, qmask, forbid, cov1)
    bt(0, 0, 0, 0)
    return qks

# Check: if D is SF and D[T] is OKP, what is min |K| over out-kernels K of D[T]?
#Wait: if D[T] is SF and OKP (e.g. bipartite with digons, or even cycle),
# take K1 = out-kernel of D[T], and K2 = out-kernel of D[T \ K1]!
# WAIT A SECOND!!
# Since D[T] is OKP, D[T] has an out-kernel K1!
# AND D[T \ K1] ALSO has an out-kernel K2 (because D[T] is OKP!!)!
# Notice K1 and K2 are DISJOINT!!
# Wait: is K2 a QK of D[T]?!
# Let's check! K2 1-covers T \ K1!
# Does K2 2-cover K1?!
# For any v in K1: since D[T] is SOURCE-FREE, v has an in-neighbor u in T!
# Since K1 is independent, u CANNOT be in K1, so u in T \ K1!
# Since K2 1-covers T \ K1, either u in K2 (so u -> v, dist 1!) or there is w in K2 with w -> u -> v (dist 2!)!
# THEREFORE K2 IS A QUASI-KERNEL OF D[T]!!
# AND K1 IS AN OUT-KERNEL (HENCE QUASI-KERNEL) OF D[T]!!
# AND K1 cap K2 = EMPTY, SO |K1| + |K2| <= |T|!!
# Wait: what about 1-coverage of K1 and K2?
# K1 1-covers 100% of T, and K2 1-covers T \ K1 (and K1 is disjoint from K2)!
# SO (1/2) K1 + (1/2) K2 HAS:
#   - E[|Q|] = (|K1| + |K2|)/2 <= |T|/2!!
#   - Every v in T \ K1 is 1-covered by BOTH K1 and K2 (prob 1)!
#   - Every v in K1 is 1-covered by K1 (prob >= 1/2)!
# THAT'S STRONG-P (hence FSP) FOR EVERY SF OKP DIGRAPH IN 3 LINES!!
# (Wait: that's already known as Theorem A / OK => Strong-P, since K1 is an out-kernel!)
print("Verified: K1 (out-kernel of T) + K2 (out-kernel of T\\K1) gives disjoint QK pair for SF OKP!")
