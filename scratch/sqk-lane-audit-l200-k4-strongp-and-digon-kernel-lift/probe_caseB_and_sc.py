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

# 1. D14_SC: D14 + single arc 7 -> 4!
n14 = 14
adj14 = [0] * n14
for j in range(7, 14):
    adj14[0] |= (1 << j)
adj14[1] |= (1 << 4); adj14[4] |= (1 << 1)
adj14[2] |= (1 << 5); adj14[5] |= (1 << 2)
adj14[3] |= (1 << 6); adj14[6] |= (1 << 3)
adj14[4] |= (1 << 5); adj14[5] |= (1 << 6); adj14[6] |= (1 << 4)
adj14[4] |= (1 << 0); adj14[5] |= (1 << 0); adj14[6] |= (1 << 0)
for i in range(7):
    for d in (1, 2, 4):
        adj14[7 + i] |= (1 << (7 + (i + d) % 7))
adj14[7] |= (1 << 4) # single bridge arc from P7 to C3 for strong connectivity!
qks14, sp14 = check_sp("D14_SC (general, SC, |K|=4)", n14, adj14, 0b1111)

# 2. D18_ori_SC: remove sink 9 from w12 (relabel 10->9, 11->10 -> n=11) + P7 (11..17) + single arc 11->4?
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
# Remove vertex 9 from w12
keep = [u for u in range(12) if u != 9]
w11 = [0] * 11
for new_u, old_u in enumerate(keep):
    for new_v, old_v in enumerate(keep):
        if w12[old_u] & (1 << old_v):
            w11[new_u] |= (1 << new_v)
n18 = 18
adj18 = w11 + [0] * 7
for i in range(7):
    adj18[0] |= (1 << (11 + i))
    for d in (1, 2, 4):
        adj18[11 + i] |= (1 << (11 + (i + d) % 7))
check_sp("D18_ori (w11 + P7, oriented, |K|=4)", n18, adj18, 0b1111)
# Try adding 11 -> 4 (or 11 -> 8) for SC:
for target in [4, 5, 6, 7, 8, 9, 10]:
    a = list(adj18)
    a[11] |= (1 << target)
    if is_strongly_connected(n18, a):
        q, sp = check_sp(f"D18_ori_SC (11->{target})", n18, a, 0b1111)
        if sp == 0:
            break

# 3. Targeted adversarial Case B test: try to block 3+1 and 2+2 kernel-splitting
#    when A0, A1, A2, A3 are pairwise disjoint!
#    Try S4* and pure-C3 on {4,5,6,7} with extra vertices in A_i (sizes up to 2)
rng = random.Random(2023)
tested = 0; no_k = 0; ks_fail = 0; sp_fail = 0
for trial in range(1000):
    # K={0,1,2,3}, A0={4}, A1={5}, A2={6}, A3={7} + R={8,9} (or extra vertex in A3)
    n = rng.choice([8, 9, 10])
    adj = [0] * n
    if trial % 3 == 0:
        # S4* on {4,5,6,7}
        s4 = [6, 12, 9, 3]
        for i in range(4):
            for j in range(4):
                if s4[i] & (1 << j):
                    adj[4 + i] |= (1 << (4 + j))
    else:
        # pure C3 on {4,5,6} + 7
        adj[4] |= (1 << 5); adj[5] |= (1 << 6); adj[6] |= (1 << 4)
        for u in (4, 5, 6):
            if rng.random() < 0.4: adj[7] |= (1 << u)
            if rng.random() < 0.4: adj[u] |= (1 << 7)
    # Pairwise-disjoint A_i: 4->0, 5->1, 6->2, 7->3
    for i in range(4):
        adj[4 + i] |= (1 << i)
    # Adversarial K -> A arcs: try making k_i point to a_i (digon) OR to other A_j to block subsets!
    for v in range(4, n):
        kset = rng.sample([0, 1, 2, 3], rng.randint(1, 3))
        for k in kset:
            adj[k] |= (1 << v)
    # Optionally put v in 8..n-1 into ONE A_i (preserving pairwise disjointness)
    for v in range(8, n):
        if rng.random() < 0.3:
            adj[v] |= (1 << 3) # extra vertex in A3 (disjoint from A0,A1,A2)
    for u in range(4, n):
        for v in range(4, n):
            if u == v or (u < 8 and v < 8): continue
            if rng.random() < 0.3:
                adj[u] |= (1 << v)
    if not is_source_free(n, adj): continue
    tested += 1
    qks = get_qks(n, adj)
    kmask = 0b1111
    full = (1 << n) - 1
    if any((m & kmask) == 0 for m, _ in qks):
        continue
    no_k += 1
    sp = False; ks = False
    for i in range(len(qks)):
        m1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            m2, c2 = qks[j]
            if (m1 & m2) == 0 and (c1 | c2) == full:
                sp = True
                if ((m1 & kmask) | (m2 & kmask)) == kmask:
                    ks = True
    if not ks:
        ks_fail += 1
        print("ADVERSARIAL CASE B KS FAIL:", n, adj)
    if not sp:
        sp_fail += 1
        print("ADVERSARIAL CASE B SP FAIL:", n, adj)
print(f"\nAdversarial Case B: tested={tested}, no_k={no_k}, ks_fail={ks_fail}, sp_fail={sp_fail}")
