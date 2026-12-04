import random
from fractions import Fraction
from probe_universal_a2_and_a3 import get_B, get_non_adj, all_qks_alpha2, gen_alpha2

# 1. Test QK-restricted normalized sampling on alpha<=2 AND alpha<=3 with adversarial 0-1 weights
def qk_norm_a2(n, adj, B, M, w):
    # Sample v ~ w on V (or on S1 = {u : u in some QK})
    # Wait: if we sample v ~ w/W on S1, then u ~ w/w(M_QK(v)) on M_QK(v)
    qks = all_qks_alpha2(n, adj, B, M)
    S1 = 0
    Mqk = [0] * n
    for q in qks:
        for u in q: S1 |= (1 << u)
        if len(q) == 2:
            Mqk[q[0]] |= (1 << q[1])
            Mqk[q[1]] |= (1 << q[0])
    W = sum(w)
    W1 = sum(w[u] for u in range(n) if (S1 >> u) & 1)
    if W1 == 0:
        return None
    exp = Fraction(0, 1)
    for v in range(n):
        if not ((S1 >> v) & 1) or w[v] == 0: continue
        pv = Fraction(w[v], W1)
        W2 = sum(w[u] for u in range(n) if (Mqk[v] >> u) & 1)
        if W2 == 0:
            if B[v] == 0:
                cm = (1 << v) | adj[v]
            else:
                # pick first u in Mqk[v]
                u = (Mqk[v] & -Mqk[v]).bit_length() - 1
                cm = (1 << v) | adj[v] | (1 << u) | adj[u]
            cov = sum(w[x] for x in range(n) if (cm >> x) & 1)
            exp += pv * cov
        else:
            for u in range(n):
                if ((Mqk[v] >> u) & 1) and w[u] > 0:
                    pu = Fraction(w[u], W2)
                    cm = (1 << v) | adj[v] | (1 << u) | adj[u]
                    cov = sum(w[x] for x in range(n) if (cm >> x) & 1)
                    exp += pv * pu * cov
    return exp / W

random.seed(42)
best_break_a2 = (Fraction(1, 1), None)
for n in [4, 5, 6, 7]:
    for _ in range(1500):
        adj = gen_alpha2(n, random.uniform(0.1, 0.5), 0.0)
        B = get_B(n, adj)
        M, in_adj = get_non_adj(n, adj)
        if any(in_adj[u] == 0 for u in range(n)): continue
        for _ in range(8):
            w = [random.randint(0, 3) for _ in range(n)]
            if sum(w) == 0: continue
            val = qk_norm_a2(n, adj, B, M, w)
            if val is not None and val < best_break_a2[0]:
                best_break_a2 = (val, (n, adj, w, B, M))
print("Worst QK-restricted norm sampling on sf oriented alpha<=2:", best_break_a2[0])
if best_break_a2[0] < Fraction(1, 2):
    n, adj, w, B, M = best_break_a2[1]
    print(f"  BREAKS < 1/2 at n={n}, val={best_break_a2[0]}, w={w}")
    for u in range(n):
        print(f"    u={u}: adj={bin(adj[u])}, B={bin(B[u])}, M={bin(M[u])}")

# 2. Test QK-restricted norm sampling on sf oriented alpha<=3!
def qk_norm_a3_exact(n, adj, B, M, w):
    qks = []
    for u in range(n):
        if B[u] == 0: qks.append((u,))
    for u in range(n):
        m1 = M[u] & ~((1 << (u + 1)) - 1)
        while m1:
            v = (m1 & -m1).bit_length() - 1
            if (B[u] & B[v]) == 0: qks.append((u, v))
            m2 = (M[u] & M[v]) & ~((1 << (v + 1)) - 1)
            while m2:
                z = (m2 & -m2).bit_length() - 1
                if (B[u] & B[v] & B[z]) == 0: qks.append((u, v, z))
                m2 &= m2 - 1
            m1 &= m1 - 1
    S1 = 0
    S2 = [0] * n
    for q in qks:
        for u in q:
            S1 |= (1 << u)
            for v in q:
                if v != u: S2[u] |= (1 << v)
    W = sum(w)
    W1 = sum(w[u] for u in range(n) if (S1 >> u) & 1)
    if W1 == 0: return None
    exp = Fraction(0, 1)
    for v1 in range(n):
        if not ((S1 >> v1) & 1) or w[v1] == 0: continue
        p1 = Fraction(w[v1], W1)
        ext1 = S2[v1]
        W2 = sum(w[u] for u in range(n) if (ext1 >> u) & 1)
        if W2 == 0:
            if B[v1] == 0:
                cm = (1 << v1) | adj[v1]
            else:
                for q in qks:
                    if v1 in q:
                        cm = 0
                        for x in q: cm |= (1 << x) | adj[x]
                        break
            exp += p1 * sum(w[x] for x in range(n) if (cm >> x) & 1)
            continue
        for v2 in range(n):
            if not ((ext1 >> v2) & 1) or w[v2] == 0: continue
            p2 = p1 * Fraction(w[v2], W2)
            m2 = M[v1] & M[v2]
            ext2 = 0
            tmp = m2
            while tmp:
                v3 = (tmp & -tmp).bit_length() - 1
                if (B[v1] & B[v2] & B[v3]) == 0: ext2 |= (1 << v3)
                tmp &= tmp - 1
            W3 = sum(w[u] for u in range(n) if (ext2 >> u) & 1)
            if W3 == 0:
                cm = (1 << v1) | adj[v1] | (1 << v2) | adj[v2]
                if (B[v1] & B[v2]) != 0:
                    v3 = (ext2 & -ext2).bit_length() - 1
                    cm |= (1 << v3) | adj[v3]
                exp += p2 * sum(w[x] for x in range(n) if (cm >> x) & 1)
                continue
            for v3 in range(n):
                if not ((ext2 >> v3) & 1) or w[v3] == 0: continue
                p3 = p2 * Fraction(w[v3], W3)
                cm = (1 << v1) | adj[v1] | (1 << v2) | adj[v2] | (1 << v3) | adj[v3]
                exp += p3 * sum(w[x] for x in range(n) if (cm >> x) & 1)
    return exp / W

best_break_a3 = (Fraction(1, 1), None)
for n in [4, 5, 6, 7]:
    for _ in range(1200):
        M = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        random.shuffle(pairs)
        p_ne = random.uniform(0.2, 0.75)
        for i, j in pairs:
            if random.random() < p_ne:
                common = M[i] & M[j]
                k4 = False
                c = common
                while c:
                    u = (c & -c).bit_length() - 1
                    if common & M[u]: k4 = True; break
                    c &= c - 1
                if not k4:
                    M[i] |= (1 << j); M[j] |= (1 << i)
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if (M[i] >> j) & 1: continue
                if random.random() < 0.6: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        B = get_B(n, adj)
        M2, in_adj = get_non_adj(n, adj)
        if any(in_adj[u] == 0 for u in range(n)): continue
        for _ in range(6):
            w = [random.randint(0, 3) for _ in range(n)]
            if sum(w) == 0: continue
            val = qk_norm_a3_exact(n, adj, B, M2, w)
            if val is not None and val < best_break_a3[0]:
                best_break_a3 = (val, (n, adj, w, B, M2))
print("Worst QK-restricted norm sampling on sf oriented alpha<=3:", best_break_a3[0])
if best_break_a3[0] < Fraction(1, 2):
    n, adj, w, B, M = best_break_a3[1]
    print(f"  BREAKS < 1/2 at n={n}, val={best_break_a3[0]}, w={w}")
    for u in range(n):
        print(f"    u={u}: adj={bin(adj[u])}, B={bin(B[u])}, M={bin(M[u])}")
