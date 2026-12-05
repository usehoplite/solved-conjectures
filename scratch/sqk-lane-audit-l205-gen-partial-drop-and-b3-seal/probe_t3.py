import random
from fractions import Fraction

def all_pairs_dist2(n, adj):
    d2 = [0] * n
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            reach |= adj[v]
        d2[u] = reach
    return d2

def kings(n, adj):
    d2 = all_pairs_dist2(n, adj)
    full = (1 << n) - 1
    return [u for u in range(n) if d2[u] == full], d2

def is_alpha2(n, adj):
    sym = [adj[u] | sum((1 << v) for v in range(n) if (adj[v] >> u) & 1) | (1 << u) for u in range(n)]
    for i in range(n):
        ni = ((1 << n) - 1) ^ sym[i]
        m = ni
        while m:
            j = (m & -m).bit_length() - 1
            m &= m - 1
            if j <= i:
                continue
            nj = ni & (((1 << n) - 1) ^ sym[j])
            if nj >> (j + 1):
                return False
    return True

def is_sf(n, adj):
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True

def gen_k2k1_remaining(n, count=200, seed=42):
    rng = random.Random(seed)
    res = []
    full = (1 << n) - 1
    attempts = 0
    while len(res) < count and attempts < 200000:
        attempts += 1
        adj = [0] * n
        adj[1] |= (1 << 2)
        if rng.random() < 0.3:
            adj[2] |= (1 << 1)
        if rng.random() < 0.5:
            adj[3] |= (1 << 0)
        else:
            adj[3] |= (1 << 1)
        if rng.random() < 0.5:
            adj[3] |= (1 << 1)
        if rng.random() < 0.5:
            adj[3] |= (1 << 2)
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)):
                    continue
                r = rng.random()
                if r < 0.42:
                    adj[u] |= (1 << v)
                elif r < 0.84:
                    adj[v] |= (1 << u)
                elif r < 0.92:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
        if not is_sf(n, adj):
            continue
        if not is_alpha2(n, adj):
            continue
        K, d2 = kings(n, adj)
        B = [u for u in range(n) if u not in K]
        if B != [0, 1, 2]:
            continue
        U0 = full ^ d2[0]
        U1 = full ^ d2[1]
        U2 = full ^ d2[2]
        if (U0 & U1) == 0 or (U0 & U2) == 0:
            continue
        res.append((n, adj, K, U0, U1, U2))
    return res

if __name__ == "__main__":
    total = 0
    singleton_u01 = 0
    both_singleton_same = 0
    both_singleton_diff = 0
    has_a1_not_in_n0 = 0
    has_n1_nonempty = 0
    has_n1_a1_nonedge = 0
    for n in [6, 7, 8, 9]:
        insts = gen_k2k1_remaining(n, 80, seed=100 + n)
        for (_, adj, K, U0, U1, U2) in insts:
            total += 1
            U01 = U0 & U1
            U02 = U0 & U2
            if bin(U01).count("1") == 1:
                singleton_u01 += 1
                if U01 == U02:
                    both_singleton_same += 1
                else:
                    both_singleton_diff += 1
            z1 = (U01 & -U01).bit_length() - 1
            A1 = [x for x in K if ((adj[x] >> z1) & 1) and not ((adj[z1] >> x) & 1)]
            N1 = [x for x in K if x != z1 and not ((adj[x] >> z1) & 1) and not ((adj[z1] >> x) & 1)]
            if N1:
                has_n1_nonempty += 1
            for x in A1:
                if not ((adj[x] >> 0) & 1):
                    has_a1_not_in_n0 += 1
                    break
            found_ne = False
            for s in N1:
                for a in A1:
                    if not ((adj[s] >> a) & 1) and not ((adj[a] >> s) & 1):
                        found_ne = True
                        break
                if found_ne:
                    break
            if found_ne:
                has_n1_a1_nonedge += 1
    print(f"Total remaining K2+K1: {total}")
    print(f"  |U0 cap U1| == 1: {singleton_u01} (U01==U02: {both_singleton_same}, U01!=U02: {both_singleton_diff})")
    print(f"  N1 != empty: {has_n1_nonempty}")
    print(f"  A1 not<= N^-(0): {has_a1_not_in_n0}")
    print(f"  exists non-edge between N1 and A1: {has_n1_a1_nonedge}")

    tot = 0
    n0p_nonempty = 0
    n0m_nonempty = 0
    both_nonempty = 0
    u01_sing = 0
    u01_sing_has_qstar = 0
    u01_sing_u02_diff = 0
    u01_sing_u02_diff_z2_in_K = 0
    for n in [6, 7, 8, 9, 10]:
        for (_, adj, K, U0, U1, U2) in gen_k2k1_remaining(n, 100, seed=200 + n):
            tot += 1
            U01 = U0 & U1
            U02 = U0 & U2
            z1 = (U01 & -U01).bit_length() - 1
            A1 = [x for x in K if ((adj[x] >> z1) & 1) and not ((adj[z1] >> x) & 1)]
            for x in A1:
                if not ((adj[x] >> 0) & 1):
                    Rx = [y for y in range(n) if y != x and y != 0 and not ((adj[x] >> y) & 1) and not ((adj[y] >> x) & 1)]
                    n0p = [y for y in Rx if ((adj[0] >> y) & 1)]
                    n0m = [y for y in Rx if not ((adj[0] >> y) & 1)]
                    if n0p:
                        n0p_nonempty += 1
                    if n0m:
                        n0m_nonempty += 1
                    if n0p and n0m:
                        both_nonempty += 1
            if bin(U01).count("1") == 1:
                u01_sing += 1
                vstar = z1
                ok = False
                for y in K:
                    if y == vstar:
                        continue
                    if not ((adj[y] >> vstar) & 1):
                        continue
                    for b in [None, 0, 1, 2]:
                        if b is not None and (((adj[y] >> b) & 1) or ((adj[b] >> y) & 1)):
                            continue
                        cov = (1 << y) | adj[y]
                        if b is not None:
                            cov |= (1 << b) | adj[b]
                        if (cov & 7) == 7:
                            ok = True
                            break
                    if ok:
                        break
                if ok:
                    u01_sing_has_qstar += 1
                if U02 != U01:
                    u01_sing_u02_diff += 1
                    z2_mask = U02 & ~U01
                    if any(((z2_mask >> k) & 1) for k in K):
                        u01_sing_u02_diff_z2_in_K += 1
    print(f"Extended Total: {tot}")
    print(f"  A1\\N^-(0): n0p>0: {n0p_nonempty}, n0m>0: {n0m_nonempty}, BOTH>0: {both_nonempty}")
    print(f"  Singleton U01={{v*}}: {u01_sing}, has v*-avoiding Q*(y) for y in N^-(v*): {u01_sing_has_qstar}")
    print(f"  U02 != U01: {u01_sing_u02_diff}, of which z2 in K\\{{v*}}: {u01_sing_u02_diff_z2_in_K}")
