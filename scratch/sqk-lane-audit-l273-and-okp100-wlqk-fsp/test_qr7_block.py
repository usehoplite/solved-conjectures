from fractions import Fraction
import random

qr7 = [0]*7
for i in range(7):
    for d in (1, 2, 4):
        qr7[i] |= 1 << ((i + d) % 7)

def all_qks(adj, n):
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

# Test 1: Single-vertex C3-blocker for k=0 in QR7 (n = 10)
# N^-(0) in QR7 is {3, 5, 6} which forms a C3: 3 -> 5 -> 6 -> 3 (Wait: 3+2=5, 5+1=6, 6+4=3! YES: 3->5->6->3!)
# Add X0 = {7, 8, 9} forming C3: 7 -> 8 -> 9 -> 7
# 7 -> {0, 3, 5}, 6 -> 7
# 8 -> {0, 5, 6}, 3 -> 8
# 9 -> {0, 6, 3}, 5 -> 9
# No arcs between N^+(0) = {1, 2, 4} and X0 = {7, 8, 9}!
adj10 = list(qr7) + [0]*3
adj10[7] |= (1<<8) | (1<<0) | (1<<3) | (1<<5); adj10[6] |= (1<<7)
adj10[8] |= (1<<9) | (1<<0) | (1<<5) | (1<<6); adj10[3] |= (1<<8)
adj10[9] |= (1<<7) | (1<<0) | (1<<6) | (1<<3); adj10[5] |= (1<<9)
qks10 = all_qks(adj10, 10)
has_0 = [q for q, c in qks10 if (q >> 0) & 1]
print(f"10v C3-blocker for k=0: total QKs={len(qks10)}, QKs containing 0: {len(has_0)}")
if has_0:
    print("  Example QK containing 0:", [i for i in range(10) if (has_0[0]>>i)&1])
else:
    print("  *** VERTEX 0 IS COMPLETELY BLOCKED FROM ALL QKs! ***")
    # Check max cov among QKs of adj10
    print("  QKs (mask, cov_T):", [([i for i in range(10) if (q>>i)&1], (c&127).bit_count()) for q, c in qks10[:10]])

# Test 2: Wait! If vertex 0 IS completely blocked by X0 (which only has 3 out-neighbors in QR7!),
# what if we add C3-blockers for ALL 7 vertices of QR7 (7 + 21 = 28 vertices),
# OR check if a SMALLER number of vertices (like 7 or 14) can block ALL 7 vertices of QR7!
# WAIT A SECOND! In adj10, what QKs exist?
# For v in {1, 2, 4} (= N^+(0)), {v, 7} IS independent and 2-covers everything (since 7 2-covers X0 and v 2-covers QR7)!
# What if we add X_k for ALL k in 0..6, AND make all X_k's form a big tournament (or clique) so |Q cap X| <= 1?!
# Let's test! If |Q cap X| <= 1 and EVERY x in X only beats 3 vertices of QR7,
# then ANY QK Q with Q cap T = empty has |N^+[Q] cap T| = 3/7 < 1/2!!
# WAIT A SECOND!! CHECK THAT FOR 2 VERTICES FIRST (k=0, 1 -> n=13), THEN ALL 7 (n=28)!!

def build_qr7_c3_blockers(ks, x_mode="clique"):
    n = 7 + 3 * len(ks)
    adj = list(qr7) + [0] * (3 * len(ks))
    # For each k in ks, N^-(k) in QR7 is (k+3)%7 -> (k+5)%7 -> (k+6)%7 -> (k+3)%7
    for idx, k in enumerate(ks):
        a, b, c = (k + 3) % 7, (k + 5) % 7, (k + 6) % 7
        x0, x1, x2 = 7 + 3*idx, 7 + 3*idx + 1, 7 + 3*idx + 2
        adj[x0] |= (1<<x1) | (1<<k) | (1<<a) | (1<<b); adj[c] |= (1<<x0)
        adj[x1] |= (1<<x2) | (1<<k) | (1<<b) | (1<<c); adj[a] |= (1<<x1)
        adj[x2] |= (1<<x0) | (1<<k) | (1<<c) | (1<<a); adj[b] |= (1<<x2)
    # Between different X_idx blocks:
    if x_mode == "clique":
        for i in range(7, n):
            for j in range(7, n):
                if i // 3 != j // 3 and (i - 7) // 3 != (j - 7) // 3:
                    adj[i] |= (1 << j) # digon between different blocks!
    elif x_mode == "tourn":
        # Cyclic tournament between blocks
        m = len(ks)
        for i in range(m):
            for j in range(m):
                if i == j: continue
                if ((j - i) % m) <= m // 2:
                    for a in range(3):
                        for b in range(3):
                            adj[7 + 3*i + a] |= 1 << (7 + 3*j + b)
    return adj, n

# For n = 28, we can't call backtracking all_qks(28) blindly, EXCEPT:
# Because X = {7..27} has digons between all distinct blocks and C3 inside each block,
# X is SEMICOMPLETE! So |Q cap X| <= 1!!
# And T = QR7 is a TOURNAMENT! So |Q cap T| <= 1!!
# THEREFORE EVERY INDEPENDENT SET OF D HAS SIZE <= 2!!
# WE CAN ENUMERATE ALL INDEPENDENT SETS OF SIZE <= 2 IN 28^2 = 784 CHECKS (1 MILLISECOND)!!
adj28, n28 = build_qr7_c3_blockers(list(range(7)), "clique")
full28 = (1 << n28) - 1
qks28 = []
# Size 1
for u in range(n28):
    cov1 = (1 << u) | adj28[u]
    cov2 = cov1
    m = cov1
    while m:
        lsb = m & -m
        cov2 |= adj28[lsb.bit_length() - 1]
        m ^= lsb
    if cov2 == full28:
        qks28.append(((u,), (cov1 & 127).bit_count()))
# Size 2 (one in T, one in X, since T and X are both semicomplete!)
for u in range(7):
    for v in range(7, n28):
        if ((adj28[u] >> v) & 1) or ((adj28[v] >> u) & 1):
            continue
        cov1 = (1 << u) | adj28[u] | (1 << v) | adj28[v]
        cov2 = cov1
        m = cov1
        while m:
            lsb = m & -m
            cov2 |= adj28[lsb.bit_length() - 1]
            m ^= lsb
        if cov2 == full28:
            qks28.append(((u, v), (cov1 & 127).bit_count()))

print(f"\n28v QR7 + 7 C3-blockers (clique between blocks, alpha=2):")
print(f"  Total QKs = {len(qks28)}")
if qks28:
    print(f"  max cov on QR7 = {max(c for _, c in qks28)}/7")
    print(f"  min cov on QR7 = {min(c for _, c in qks28)}/7")
    print(f"  QKs hitting T: {sum(1 for q, _ in qks28 if any(v < 7 for v in q))}")
    print("  Sample QKs:", qks28[:10])

# ALSO test x_mode="tourn" (ORIENTED, zero digons, alpha=2!)
adj28o, _ = build_qr7_c3_blockers(list(range(7)), "tourn")
qks28o = []
for u in range(n28):
    cov1 = (1 << u) | adj28o[u]
    cov2 = cov1
    m = cov1
    while m:
        lsb = m & -m
        cov2 |= adj28o[lsb.bit_length() - 1]
        m ^= lsb
    if cov2 == full28:
        qks28o.append(((u,), (cov1 & 127).bit_count()))
for u in range(7):
    for v in range(7, n28):
        if ((adj28o[u] >> v) & 1) or ((adj28o[v] >> u) & 1):
            continue
        cov1 = (1 << u) | adj28o[u] | (1 << v) | adj28o[v]
        cov2 = cov1
        m = cov1
        while m:
            lsb = m & -m
            cov2 |= adj28o[lsb.bit_length() - 1]
            m ^= lsb
        if cov2 == full28:
            qks28o.append(((u, v), (cov1 & 127).bit_count()))

print(f"\n28v QR7 + 7 C3-blockers (ORIENTED tournament between blocks, alpha=2):")
print(f"  Total QKs = {len(qks28o)}")
if qks28o:
    print(f"  max cov on QR7 = {max(c for _, c in qks28o)}/7")
    print(f"  min cov on QR7 = {min(c for _, c in qks28o)}/7")
    print(f"  QKs hitting T: {sum(1 for q, _ in qks28o if any(v < 7 for v in q))}")
    print("  Sample QKs:", qks28o[:10])
