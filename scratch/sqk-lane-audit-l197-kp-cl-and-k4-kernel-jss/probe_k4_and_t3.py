import random
from fractions import Fraction
from probe_target1_3 import find_out_kernel, all_qks, n_plus_closed, exact_simplex_max

# 1. Check ALL 4096 4-vertex loopless digraphs: does every kernel-less 4v digraph contain an induced pure C3?
def has_pure_c3(adj, n):
    for i in range(n):
        for j in range(i+1, n):
            for k in range(j+1, n):
                # check i->j->k->i pure or i->k->j->i pure
                ij = (adj[i] >> j) & 1; ji = (adj[j] >> i) & 1
                jk = (adj[j] >> k) & 1; kj = (adj[k] >> j) & 1
                ki = (adj[k] >> i) & 1; ik = (adj[i] >> k) & 1
                if (ij and not ji and jk and not kj and ki and not ik):
                    return True
                if (ik and not ki and kj and not jk and ji and not ij):
                    return True
    return False

edges4 = [(i, j) for i in range(4) for j in range(4) if i != j]
kless_total = 0
kless_no_c3 = 0
for mask in range(1 << 12):
    adj = [0]*4
    for b, (u, v) in enumerate(edges4):
        if (mask >> b) & 1:
            adj[u] |= (1 << v)
    if find_out_kernel(adj, [0,1,2,3]) is None:
        kless_total += 1
        if not has_pure_c3(adj, 4):
            kless_no_c3 += 1
            if kless_no_c3 <= 3:
                print("4v kernel-less WITHOUT pure C3:", adj)
print(f"4v loopless digraphs: kernel-less={kless_total}, without pure C3={kless_no_c3}")

# 2. Test whether |K|=4 source-free digraphs with NO QK disjoint from K ALWAYS have a kernel-splitting pair!
rng = random.Random(2004)
k4_no_disj_K = 0
k4_no_ksplit = 0
k4_ksplit_31_only = 0
k4_ksplit_22_only = 0
k4_ksplit_both = 0
for trial in range(1500):
    n = rng.randint(8, 11)
    adj = [0]*n
    # Make K={0,1,2,3}, A0={4}, A1={5}, A2={6}, A3={7} (or larger)
    # Force C3 on {4,5,6}
    for i in range(4):
        adj[4 + i] |= (1 << i)
    adj[4] |= (1 << 5); adj[5] |= (1 << 6); adj[6] |= (1 << 4)
    # Optionally add extra vertices in A_i
    for u in range(8, n):
        if rng.random() < 0.5:
            # put u in some A_i and keep C3
            i = rng.randint(0, 3)
            adj[u] |= (1 << i)
            if i < 3:
                adj[u] |= (1 << (4 + (i+1)%3))
                adj[4 + (i+2)%3] |= (1 << u)
    for u in range(4, n):
        k_in = rng.sample([0,1,2,3], rng.randint(1, 3))
        for k in k_in:
            adj[k] |= (1 << u)
    for u in range(4, n):
        for v in range(u+1, n):
            if u <= 6 and v <= 6: continue
            if rng.random() < 0.45: adj[u] |= (1 << v)
            if rng.random() < 0.45: adj[v] |= (1 << u)
    qks = all_qks(adj, n)
    if any((sum(1 << x for x in q) & 0xF) == 0 for q in qks):
        continue
    k4_no_disj_K += 1
    # Check which subsets of K occur as Q cap K
    k_inter = set()
    for q in qks:
        m = 0
        for x in q:
            if x < 4:
                m |= (1 << x)
        k_inter.add(m)
    has_31 = any((m in k_inter) and ((0xF ^ m) in k_inter) and bin(m).count('1') == 1 for m in range(1, 15))
    has_22 = any((m in k_inter) and ((0xF ^ m) in k_inter) and bin(m).count('1') == 2 for m in range(1, 15))
    if not (has_31 or has_22):
        k4_no_ksplit += 1
        print("NO KERNEL-SPLIT at |K|=4! n=", n, "adj=", adj, "k_inter=", sorted(k_inter))
    elif has_31 and has_22:
        k4_ksplit_both += 1
    elif has_31:
        k4_ksplit_31_only += 1
    else:
        k4_ksplit_22_only += 1

print(f"|K|=4 no-disj-K tested={k4_no_disj_K}: no_ksplit={k4_no_ksplit}, both={k4_ksplit_both}, 3+1_only={k4_ksplit_31_only}, 2+2_only={k4_ksplit_22_only}")

# 3. Inspect exact JSS lottery on DMK(P7)
# P7: Paley tournament on Z_7, QR = {1, 2, 4}
# DMK(H): vertices H = {0..m-1}, K = {m..2m-1} (copy of H).
# In DMK(H), K is independent; k_i -> h_j for all j != i (or k_i -> h_i? Wait: let's check exact DMK(H) definition!)
# Recall: k_i is out-kernel of DMK(H), and N^-(k_i) = {h_i} (private in-neighbor!), while k_i -> h_j for ALL j != i (oriented) or ALL j (digon)!
# Let's check BOTH oriented DMK(P7) (k_i -> h_j for j != i, h_i -> k_i) AND digon DMK(P7) (k_i -> h_j for all j, h_i -> k_i)!
for digon_dmk in [False, True]:
    m = 7
    n = 14
    adj = [0]*n
    qr = {1, 2, 4}
    for i in range(m):
        for j in range(m):
            if (j - i) % m in qr:
                adj[i] |= (1 << j)
        adj[i] |= (1 << (m + i)) # h_i -> k_i
        for j in range(m):
            if digon_dmk or j != i:
                adj[m + i] |= (1 << j) # k_i -> h_j
    qks = all_qks(adj, n)
    # count disjoint pairs
    disj = 0
    for i in range(len(qks)):
        s1 = set(qks[i])
        for j in range(i+1, len(qks)):
            if not (s1 & set(qks[j])):
                disj += 1
    print(f"DMK(P7) digon={digon_dmk}: #QKs={len(qks)}, #disj_pairs={disj}")
    # Check distribution of |Q cap K|
    hist = {}
    for q in qks:
        c = sum(1 for x in q if x >= m)
        hist[c] = hist.get(c, 0) + 1
    print(f"  |Q cap K| histogram: {sorted(hist.items())}")
