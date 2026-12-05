import itertools
import random
from fractions import Fraction

def kings(n, adj):
    all_v = (1 << n) - 1
    ks = []
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            reach |= adj[v]
            m ^= lsb
        if reach == all_v:
            ks.append(u)
    return ks

def unreached(n, adj, b):
    reach = (1 << b) | adj[b]
    m = adj[b]
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        reach |= adj[v]
        m ^= lsb
    return [x for x in range(n) if not (reach & (1 << x))]

def alpha_le_2(n, adj):
    undir = [adj[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                undir[v] |= (1 << u)
    for a, b, c in itertools.combinations(range(n), 3):
        if not ((undir[a] >> b) & 1) and not ((undir[a] >> c) & 1) and not ((undir[b] >> c) & 1):
            return False
    return True

def is_sf(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def all_qks(n, adj):
    # For alpha <= 2, every independent set has size <= 2!
    all_v = (1 << n) - 1
    qks = []
    # size 1
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            reach |= adj[v]
            m ^= lsb
        if reach == all_v:
            qks.append((u,))
    # size 2
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            cov1 = (1 << u) | (1 << v) | adj[u] | adj[v]
            reach = cov1
            m = adj[u] | adj[v]
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                reach |= adj[w]
                m ^= lsb
            if reach == all_v:
                qks.append((u, v))
    return qks

def check_0fp_sos_on_Pprime(n, adj, K, B):
    # Wait: in K2+K1 with B = [0, 1, 2], 0 non-adj 1,2, 1->2:
    # Check if EVERY vertex in P' = K U {1, 2} has a QK Q_x (for x=1,2, Q_x could be {x, y}?)
    # AND check if 1, 2 can be non-adj to all of K or adj to all of K!
    pass

def generate_remaining_k2k1(target_count=80, seed=42):
    rng = random.Random(seed)
    instances = []
    for n in [6, 7, 8, 9]:
        attempts = 0
        while len(instances) < target_count and attempts < 20000:
            attempts += 1
            # Build a digraph with B={0,1,2} (0 non-adj 1,2; 1->2) and K={3..n-1}
            # To ensure alpha<=2: every v in 3..n-1 must be adj to 0 OR (1 and 2)
            adj = [0] * n
            adj[1] |= (1 << 2)
            if rng.random() < 0.25:
                adj[2] |= (1 << 1)
            # Randomly add arcs on 3..n-1 and between B and 3..n-1
            for u in range(3, n):
                # connect u to 0, 1, 2
                for b in [0, 1, 2]:
                    r = rng.random()
                    if r < 0.35:
                        adj[u] |= (1 << b)
                    elif r < 0.7:
                        adj[b] |= (1 << u)
                    elif r < 0.8:
                        adj[u] |= (1 << b)
                        adj[b] |= (1 << u)
            for u in range(3, n):
                for v in range(u + 1, n):
                    r = rng.random()
                    if r < 0.45:
                        adj[u] |= (1 << v)
                    elif r < 0.9:
                        adj[v] |= (1 << u)
                    elif r < 0.95:
                        adj[u] |= (1 << v)
                        adj[v] |= (1 << u)
            if not is_sf(n, adj):
                continue
            if not alpha_le_2(n, adj):
                continue
            ks = set(kings(n, adj))
            B = [v for v in range(n) if v not in ks]
            if len(B) != 3:
                continue
            # check B induces K2 + K1
            undir_B = []
            for b in B:
                deg = sum(1 for c in B if c != b and (((adj[b] >> c) & 1) or ((adj[c] >> b) & 1)))
                undir_B.append((deg, b))
            undir_B.sort()
            if [d for d, _ in undir_B] != [0, 1, 1]:
                continue
            b0 = undir_B[0][1]
            b1, b2 = undir_B[1][1], undir_B[2][1]
            if not ((adj[b1] >> b2) & 1):
                b1, b2 = b2, b1
            # check remaining subcase: U(b0) cap U(b1) != empty and U(b0) cap U(b2) != empty
            U0 = set(unreached(n, adj, b0))
            U1 = set(unreached(n, adj, b1))
            U2 = set(unreached(n, adj, b2))
            U01 = U0 & U1
            U02 = U0 & U2
            if not U01 or not U02:
                continue
            # check no Subcase B: every z2 in U02 is adj to b0 (i.e. z2 -> b0)
            if any(not ((adj[z2] >> b0) & 1) for z2 in U02):
                continue
            instances.append((n, adj, b0, b1, b2, sorted(ks), sorted(U01), sorted(U02)))
    return instances

def main():
    insts = generate_remaining_k2k1(60)
    print(f"Generated {len(insts)} remaining-subcase K2+K1 instances.")
    sealed_31 = 0
    escapers = []
    for idx, (n, adj, b0, b1, b2, ks, U01, U02) in enumerate(insts):
        # Check Thm 3.1 condition (assuming all K in K_P, i.e. worst case K_P = K):
        # exists z1 in U01 with N1 = K \ N[z1] == empty and A1 = N^-(z1) cap K <= N^-(b0)
        found_z1 = False
        for z1 in U01:
            N1 = [k for k in ks if k != z1 and not ((adj[z1] >> k) & 1) and not ((adj[k] >> z1) & 1)]
            A1 = [k for k in ks if (adj[k] >> z1) & 1]
            A1_ok = all((adj[k] >> b0) & 1 for k in A1)
            if not N1 and A1_ok:
                found_z1 = True
                break
        if found_z1:
            sealed_31 += 1
        else:
            escapers.append((idx, n, adj, b0, b1, b2, ks, U01, U02))
    print(f"Sealed by Thm 3.1 (with K_P = K): {sealed_31}/{len(insts)} ({100*sealed_31/len(insts):.1f}%)")
    print(f"Escapers: {len(escapers)}")
    for idx, n, adj, b0, b1, b2, ks, U01, U02 in escapers[:10]:
        print(f"\nEscaper #{idx}: n={n}, B=({b0},{b1},{b2}), K={ks}, U01={U01}, U02={U02}")
        for z1 in U01:
            N1 = [k for k in ks if k != z1 and not ((adj[z1] >> k) & 1) and not ((adj[k] >> z1) & 1)]
            A1 = [k for k in ks if (adj[k] >> z1) & 1]
            A1_bad = [k for k in A1 if not ((adj[k] >> b0) & 1)]
            print(f"  z1={z1}: N1={N1}, A1={A1}, A1\\N^-(b0)={A1_bad}, z1->b0={(adj[z1]>>b0)&1}, z1->b1={(adj[z1]>>b1)&1}, z1->b2={(adj[z1]>>b2)&1}")
        for z2 in U02:
            N2 = [k for k in ks if k != z2 and not ((adj[z2] >> k) & 1) and not ((adj[k] >> z2) & 1)]
            A2 = [k for k in ks if (adj[k] >> z2) & 1]
            A2_bad = [k for k in A2 if not ((adj[k] >> b0) & 1)]
            print(f"  z2={z2}: N2={N2}, A2={A2}, A2\\N^-(b0)={A2_bad}, z2->b0={(adj[z2]>>b0)&1}, z2->b1={(adj[z2]>>b1)&1}, z2->b2={(adj[z2]>>b2)&1}")

if __name__ == "__main__":
    main()
