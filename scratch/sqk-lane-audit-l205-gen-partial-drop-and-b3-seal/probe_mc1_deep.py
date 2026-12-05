import random
from fractions import Fraction
from probe_t3 import all_pairs_dist2, kings, is_alpha2, is_sf
from probe_mc1_mc2 import all_qks, exact_lp_max_min_cov

def test_adversarial_mc1():
    # Try to break v*-avoiding StrongSim on V\{v*} for K2+K1 with U(0) cap U(1) = {v*}!
    # Make v* = 3 the ONLY element of U(0) cap U(1) (and try both v* in U(2) and v* not in U(2)).
    # Also make N^-(v*) small (e.g. |N^-(v*)| = 1, just vertex 4) and try 0 -> x -> 4!
    rng = random.Random(2026)
    tested = 0
    fails = 0
    min_t = Fraction(1)
    for n in [6, 7, 8, 9]:
        got = 0
        for _ in range(30000):
            if got >= 150:
                break
            adj = [0] * n
            adj[1] |= (1 << 2)
            # v* = 3 in U(0) cap U(1): 0,1,2 not-> 3; 3->0,1,2
            adj[3] |= (1 << 0) | (1 << 1)
            if rng.random() < 0.7:
                adj[3] |= (1 << 2)
            # y = 4 in N^-(3): 4->3, 0 not-> 4, 1 not-> 4
            adj[4] |= (1 << 3)
            if rng.random() < 0.5:
                adj[4] |= (1 << 0)
            else:
                adj[4] |= (1 << 1)
            if rng.random() < 0.5:
                adj[4] |= (1 << 1)
            # Try to force 2 -> 4 sometimes (so Q*(4) fails to cover 2!)
            if rng.random() < 0.5:
                adj[2] |= (1 << 4)
            else:
                adj[4] |= (1 << 2)
            # Force 0 -> 5 -> 4 sometimes!
            if n >= 6 and rng.random() < 0.6:
                adj[0] |= (1 << 5)
                adj[5] |= (1 << 4)
            fixed = {(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)}
            for u in range(n):
                for v in range(u + 1, n):
                    if (u, v) in fixed:
                        continue
                    if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                        continue
                    r = rng.random()
                    if r < 0.45:
                        adj[u] |= (1 << v)
                    elif r < 0.90:
                        adj[v] |= (1 << u)
                    elif r < 0.95:
                        adj[u] |= (1 << v)
                        adj[v] |= (1 << u)
            if not is_sf(n, adj) or not is_alpha2(n, adj):
                continue
            K, d2 = kings(n, adj)
            B = [u for u in range(n) if u not in K]
            if B != [0, 1, 2]:
                continue
            full = (1 << n) - 1
            U0, U1, U2 = full ^ d2[0], full ^ d2[1], full ^ d2[2]
            if (U0 & U1) != (1 << 3) or (U0 & U2) == 0:
                continue
            got += 1
            tested += 1
            qks = [q for q in all_qks(n, adj) if not ((q >> 3) & 1)]
            t = exact_lp_max_min_cov(n, adj, qks, [v for v in range(n) if v != 3])
            if t < min_t:
                min_t = t
            if t < Fraction(1, 2):
                fails += 1
                if fails <= 5:
                    print(f"  [MC1 CE FOUND!] n={n} t={t} adj={adj} U0={bin(U0)} U1={bin(U1)} U2={bin(U2)}")
    print(f"Adversarial MC1 tested={tested}, fails={fails}, min_t={min_t}")

def test_w7_check():
    # Check if there is ANY 6v or 7v K2+K1 with U0 cap U1 = {v*} where v*-avoiding StrongSim < 1/2
    # by specifically making 0,1,2 have NO 2-vertex QKs with each other AND making 0,1,2 hard to cover!
    rng = random.Random(999)
    tested = 0
    fails = 0
    min_t = Fraction(1)
    for _ in range(100000):
        n = 7
        adj = [0] * n
        adj[1] |= (1 << 2)
        # v* = 3: 3 -> 0, 1, 2
        adj[3] |= (1 << 0) | (1 << 1) | (1 << 2)
        # Minimize arcs into {0, 1, 2} from {4, 5, 6} to make {0, 1, 2} hard to cover!
        # 4 -> 3 (in-neighbor of v*), 3 -> 5, 3 -> 6
        adj[4] |= (1 << 3)
        adj[3] |= (1 << 5) | (1 << 6)
        # 0, 1, 2 not-> 4; 4->0 or 4->1
        adj[4] |= (1 << 0)
        # Make 0 -> 5, 0 -> 6, 1 -> 5, 1 -> 6, 2 -> 5, 2 -> 6!
        adj[0] |= (1 << 5) | (1 << 6)
        adj[1] |= (1 << 5) | (1 << 6)
        adj[2] |= (1 << 5) | (1 << 6)
        # Random arcs on remaining pairs (4,1), (4,2), (4,5), (4,6), (5,6)
        for u, v in [(4, 1), (4, 2), (4, 5), (4, 6), (5, 6)]:
            r = rng.random()
            if r < 0.4:
                adj[u] |= (1 << v)
            elif r < 0.8:
                adj[v] |= (1 << u)
            elif r < 0.9:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
        if not is_sf(n, adj) or not is_alpha2(n, adj):
            continue
        K, d2 = kings(n, adj)
        B = [u for u in range(n) if u not in K]
        if B != [0, 1, 2]:
            continue
        full = (1 << n) - 1
        U0, U1, U2 = full ^ d2[0], full ^ d2[1], full ^ d2[2]
        if (U0 & U1) != (1 << 3) or (U0 & U2) == 0:
            continue
        tested += 1
        qks = [q for q in all_qks(n, adj) if not ((q >> 3) & 1)]
        t = exact_lp_max_min_cov(n, adj, qks, [v for v in range(n) if v != 3])
        if t < min_t:
            min_t = t
        if t < Fraction(1, 2):
            fails += 1
            if fails <= 5:
                print(f"  [HARD MC1 CE!] n=7 t={t} adj={adj} U0={bin(U0)} U1={bin(U1)} U2={bin(U2)}")
                # Also check FULL JSS on this graph!
                all_q = all_qks(n, adj)
                print(f"    total QKs={len(all_q)}, v*-avoiding QKs={len(qks)}")
    print(f"Hard MC1 (n=7) tested={tested}, fails={fails}, min_t={min_t}")

if __name__ == "__main__":
    test_adversarial_mc1()
    test_w7_check()
