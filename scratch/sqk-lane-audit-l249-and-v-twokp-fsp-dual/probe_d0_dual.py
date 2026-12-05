import random
from fractions import Fraction
from explore import all_qks, is_sf, solve_fsp_exact, random_okp
from probe_structure import has_strong_p

def make_adversarial_d0(n, rng):
    """
    Construct D_0 = {0} u H* (H* SF Two-KP) biased toward:
    - oriented (few digons)
    - small alpha(H*)
    - 0 has few in-neighbors so Q_1, Q_2 might miss 1-covering 0 or 2-covering 0
    """
    k = n - 1
    k1 = k // 2
    k2 = k - k1
    for _ in range(500):
        adj = [0] * n
        # Build H* = U u T as two acyclic tournaments (dense, oriented -> small alpha!)
        p1 = list(range(1, 1 + k1))
        p2 = list(range(1 + k1, n))
        for i in range(k1):
            for j in range(i + 1, k1):
                if rng.random() < 0.85:
                    adj[p1[i]] |= (1 << p1[j])
        for i in range(k2):
            for j in range(i + 1, k2):
                if rng.random() < 0.85:
                    adj[p2[i]] |= (1 << p2[j])
        # Cross arcs between p1 and p2 (oriented)
        for u in p1:
            for v in p2:
                r = rng.random()
                if r < 0.45:
                    adj[u] |= (1 << v)
                elif r < 0.90:
                    adj[v] |= (1 << u)
        # Check H* is SF
        h_in = [0] * k
        for u in range(1, n):
            for v in range(1, n):
                if (adj[u] >> v) & 1:
                    h_in[v - 1] += 1
        if any(d == 0 for d in h_in):
            continue
        # Connect v=0: oriented arcs to/from H*
        for u in range(1, n):
            r = rng.random()
            if r < 0.45:
                adj[0] |= (1 << u)
            elif r < 0.85:
                adj[u] |= (1 << 0)
        if is_sf(n, adj):
            return adj
    return None

def main():
    rng = random.Random(25101)
    for n in [7, 8, 9]:
        non_sp = 0
        min_t = Fraction(1)
        worst = None
        tested = 0
        for _ in range(150):
            adj = make_adversarial_d0(n, rng)
            if adj is None:
                continue
            tested += 1
            sp, _ = has_strong_p(n, adj)
            if not sp:
                non_sp += 1
                t, sol = solve_fsp_exact(n, adj)
                if t < min_t:
                    min_t = t
                    worst = (adj, sol)
        print(f"n={n}: tested={tested}, non_SP={non_sp}, min_t_among_non_SP={min_t} ({float(min_t):.4f})")
        if worst is not None:
            adj, sol = worst
            qks_info = [(bin(q).count('1'), [i for i in range(n) if (q>>i)&1], str(p)) for q, p in sol.items()]
            semi = all(((adj[i] >> j) & 1) or ((adj[j] >> i) & 1) for i in range(n) for j in range(i+1, n))
            print(f"  worst non-SP (semi={semi}): support={qks_info}")

if __name__ == '__main__':
    main()
