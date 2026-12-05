import random
from fractions import Fraction

def is_strongly_connected(n, adj):
    for s in range(n):
        seen = 1 << s
        stack = [s]
        while stack:
            u = stack.pop()
            nxt = adj[u] & ~seen
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                seen |= lsb
                stack.append(v)
                nxt ^= lsb
        if seen != (1 << n) - 1:
            return False
    return True

def is_oriented(n, adj):
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] & (1 << v)) and (adj[v] & (1 << u)):
                return False
    return True

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if adj[u] & (1 << v):
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def is_irredundant_kernel(n, adj, kmask):
    full = (1 << n) - 1
    def ok(km):
        cov = km
        for u in range(n):
            if km & (1 << u):
                if adj[u] & km: return False
                cov |= adj[u]
        return cov == full
    if not ok(kmask): return False
    for u in range(n):
        if kmask & (1 << u):
            if ok(kmask ^ (1 << u)): return False
    return True

def get_qks(n, adj):
    full = (1 << n) - 1
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] & (1 << v)) or (adj[v] & (1 << u)):
                undir[u] |= (1 << v)
    qks = []
    def bt(idx, mask, n1, forbidden):
        if idx == n:
            if mask == 0: return
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n2 |= adj[u]
                m ^= lsb
            if n2 == full:
                qks.append((mask, n1))
            return
        bt(idx + 1, mask, n1, forbidden)
        if not (forbidden & (1 << idx)):
            bt(idx + 1, mask | (1 << idx), n1 | (1 << idx) | adj[idx], forbidden | undir[idx])
    bt(0, 0, 0, 0)
    return qks

def check_sp(name, n, adj, kmask):
    qks = get_qks(n, adj)
    full = (1 << n) - 1
    sp = 0
    for i in range(len(qks)):
        m1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            m2, c2 = qks[j]
            if (m1 & m2) == 0 and (c1 | c2) == full:
                sp += 1
    print(f"{name}: n={n}, SC={is_strongly_connected(n,adj)}, ori={is_oriented(n,adj)}, sf={is_source_free(n,adj)}, irredK={is_irredundant_kernel(n,adj,kmask)}, |QKs|={len(qks)}, SP_pairs={sp}")
    return qks, sp

# 1. D14_SC: add P7 -> 0 to D14 so it is strongly connected!
n14 = 14
adj14 = [0] * n14
for j in range(7, 14):
    adj14[0] |= (1 << j)
    adj14[j] |= (1 << 0) # digons 0 <-> P7 for strong connectivity!
adj14[1] |= (1 << 4); adj14[4] |= (1 << 1)
adj14[2] |= (1 << 5); adj14[5] |= (1 << 2)
adj14[3] |= (1 << 6); adj14[6] |= (1 << 3)
adj14[4] |= (1 << 5); adj14[5] |= (1 << 6); adj14[6] |= (1 << 4)
adj14[4] |= (1 << 0); adj14[5] |= (1 << 0); adj14[6] |= (1 << 0)
for i in range(7):
    for d in (1, 2, 4):
        adj14[7 + i] |= (1 << (7 + (i + d) % 7))
check_sp("D14_SC (general, SC, |K|=4)", n14, adj14, 0b1111)

# 2. D17_ori_SC: oriented, SC, |K|=4!
# K = {0, 1, 2, 3}
# For i in {1, 2, 3}: 3-cycle k_i -> b_i -> a_i -> k_i, where a={4,5,6}, b={7,8,9}!
# Wait: K must be an out-kernel! So k_i -> b_i covers b_i, and we ALSO need K to cover a_i!
# Put k_i -> a_{i+1} (wait: check if k_i -> a_{i+1} lets {0, k_i, k_{i+1}} reach k_{i+2}!).
# Better: in oriented 1->b1->a1->1, we need a1 covered by K without digons:
#   if 1 -> b1 -> a1 -> 1 AND 2 -> a1, then 2 -> a1 -> 1 reaches 1 in 2 steps!
#   HOW did L200's n=12 oriented witness avoid that?!
#   Look at L200's n=12: K={0,1,2,3}, A_1={5}, A_2={6}, A_3={7}, A_0={4,6,8,10,11}.
#   Let's check who in K covers 5, 6, 7 in L200's n=12!
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
print("\nL200 n=12 K out-neighbors:")
for k in range(4):
    print(f"  {k} -> {[v for v in range(12) if w12[k] & (1<<v)]}")
# AHA!! Look at 0 -> 5, 7 (0 covers 5 and 7!!), 3 -> 4, 9!
# If 0 covers {4, 5, 6} (i.e. 0 -> 4, 5, 6) AND 0 -> P7, while {4, 5, 6} -> 1, 2, 3:
# Wait: if 0 -> 4, then 0 -> 4 -> 1 reaches 1 in 2 steps!
# Why didn't 0 reach 1 in 2 steps in w12? Because 0 -> 5 -> 1 WOULD reach 1!
# Let's check what 0 reaches in w12!
print("  In w12, 0 -> 5 -> 1 IS length 2! Why wasn't 0 in any proper QK of w12?")
for k in range(4):
    print(f"  A_{k} = {[u for u in range(12) if w12[u] & (1<<k)]}")

# Build oriented |K|=4 Strong P CE directly by taking w12 and replacing vertex 9 (sink, N^-(9)={3}?)
# Wait: in w12, what is P_0 = N^+[0] \ N^+[{1,2,3}]?
n1_123 = 0b1110 | w12[1] | w12[2] | w12[3]
print("  In w12, V \\ N^+[{1,2,3}] =", [u for u in range(12) if not (n1_123 & (1<<u))])
# Now attach P7 as private out-neighbors of 0 in w12 (so n = 12 + 7 = 19, or drop unused vertices)!
# First test n=19 (w12 + P7 with 0 -> P7)!
n19 = 19
adj19 = w12 + [0] * 7
for i in range(7):
    adj19[0] |= (1 << (12 + i))
    for d in (1, 2, 4):
        adj19[12 + i] |= (1 << (12 + (i + d) % 7))
check_sp("D19_ori (w12 + P7, oriented, |K|=4)", n19, adj19, 0b1111)

# Can we shrink D19_ori to smaller n (e.g. 16 or 17) AND make it SC?
# In D19_ori, add P7 -> 4 (or P7 -> 8) so it's SC? Check!
adj19_sc = list(adj19)
for i in range(7):
    adj19_sc[12 + i] |= (1 << 4) # 4 -> 0, so 0 -> P7 -> 4 -> 0!
    adj19_sc[9] |= (1 << 4)      # 9 was a sink in w12!
check_sp("D19_ori_SC (oriented, SC, |K|=4)", n19, adj19_sc, 0b1111)

# 3. Now stress-test Case B (pairwise-disjoint A0, A1, A2, A3) with S4* and pure-C3!
# Test n=8..11 where A0, A1, A2, A3 are pairwise disjoint and EVERY 4-transversal is S4* or pure-C3!
rng = random.Random(2022)
cb_tested = 0
cb_no_k = 0
cb_ks_fail = 0
cb_sp_fail = 0
for trial in range(500):
    # K={0,1,2,3}, A0={4}, A1={5}, A2={6}, A3={7}, R={8..n-1}
    n = rng.choice([8, 9, 10, 11])
    adj = [0] * n
    # Make {4,5,6,7} either S4* or contain a pure C3 (e.g. 4->5->6->4 + arbitrary arcs with 7)
    if trial % 2 == 0:
        # S4* on {4,5,6,7}
        s4 = [6, 12, 9, 3]
        for i in range(4):
            for j in range(4):
                if s4[i] & (1 << j):
                    adj[4 + i] |= (1 << (4 + j))
    else:
        # pure C3 on {4,5,6} + random arcs between 7 and {4,5,6}
        adj[4] |= (1 << 5); adj[5] |= (1 << 6); adj[6] |= (1 << 4)
        for u in (4, 5, 6):
            if rng.random() < 0.5: adj[7] |= (1 << u)
            if rng.random() < 0.5: adj[u] |= (1 << 7)
    # Pairwise disjoint A_i = {4+i} (optionally add extra vertices from R to ONE A_i? Keep A_i pairwise disjoint!)
    for i in range(4):
        adj[4 + i] |= (1 << i)
    # K out-kernel: every v in 4..n-1 gets >=1 in-neighbor in K
    for v in range(4, n):
        kset = rng.sample([0, 1, 2, 3], rng.randint(1, 2))
        for k in kset:
            adj[k] |= (1 << v)
    # Random arcs involving R={8..n-1}
    for u in range(4, n):
        for v in range(4, n):
            if u == v: continue
            if u < 8 and v < 8: continue
            if rng.random() < 0.35:
                adj[u] |= (1 << v)
    if not is_source_free(n, adj): continue
    cb_tested += 1
    qks = get_qks(n, adj)
    kmask = 0b1111
    full = (1 << n) - 1
    if any((m & kmask) == 0 for m, _ in qks):
        continue
    cb_no_k += 1
    sp = False
    ks = False
    for i in range(len(qks)):
        m1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            m2, c2 = qks[j]
            if (m1 & m2) == 0 and (c1 | c2) == full:
                sp = True
                if ((m1 & kmask) | (m2 & kmask)) == kmask:
                    ks = True
    if not ks:
        cb_ks_fail += 1
        print("CASE B KS FAIL:", n, adj)
    if not sp:
        cb_sp_fail += 1
        print("CASE B SP FAIL:", n, adj)
print(f"\nCase B probe: tested={cb_tested}, no_k_qk={cb_no_k}, ks_fail={cb_ks_fail}, sp_fail={cb_sp_fail}")
