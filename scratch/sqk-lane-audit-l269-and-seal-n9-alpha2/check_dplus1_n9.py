from fractions import Fraction
import itertools
import random
from explore import all_qks, exact_wlqk_lp
from seal_323_exhaustive import fast_qks_alpha2, fast_check_ge_half

def check_51_aM0_unconstrained():
    # Generate all 12 non-isomorphic 5-tournaments
    t5_reps = []
    seen = set()
    edges = [(i, j) for i in range(5) for j in range(i+1, 5)]
    for mask in range(1 << 10):
        adj5 = [0]*5
        for idx, (i, j) in enumerate(edges):
            if (mask >> idx) & 1: adj5[i] |= (1 << j)
            else: adj5[j] |= (1 << i)
        best = None
        for p in itertools.permutations(range(5)):
            code = 0; bit = 0
            for i in range(5):
                for j in range(i+1, 5):
                    if (adj5[p[i]] >> p[j]) & 1: code |= (1 << bit)
                    bit += 1
            if best is None or code < best: best = code
        if best not in seen:
            seen.add(best)
            t5_reps.append(adj5)

    fails_unc = 0
    total = 0
    for adj5 in t5_reps:
        for bm in itertools.product((0, 1, 2), repeat=5):
            if 1 not in bm:
                continue # d^-(m) >= 1 requires at least one b -> m when aM = 0
            total += 1
            n = 8
            adj = [0]*n
            adj[0] |= (1 << 1)
            adj[7] |= (1 << 0)
            for i in range(5):
                for j in range(5):
                    if (adj5[i] >> j) & 1:
                        adj[2+i] |= (1 << (2+j))
            for i in range(5):
                if bm[i] == 1: adj[2+i] |= (1 << 7)
                elif bm[i] == 2: adj[7] |= (1 << (2+i))
            qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
            ok, _ = fast_check_ge_half(n, qks_0, None)
            if not ok:
                fails_unc += 1
    print(f"H_tilde(5,1) aM=0 (d^-(m)>=1) UNCONSTRAINED: total={total}, fails={fails_unc}")

def check_dplus1_n9_random():
    """
    Test 500 random 9-vertex oriented SC alpha(D) <= 2 digraphs with delta^+(D) = 1.
    """
    rng = random.Random(271)
    tested = 0
    fails = 0
    min_t = Fraction(1)
    # Vertex 0 has d^+(0) = 1, 0 -> 1.
    # Partition {2..8} into B (non-neighbors of 0, clique!) and M^- (arcs to 0).
    for trial in range(2000):
        b_size = rng.choice([3, 4, 5, 6])
        m_size = 7 - b_size
        adj = [0]*9
        adj[0] |= (1 << 1)
        B = list(range(2, 2 + b_size))
        M = list(range(2 + b_size, 9))
        for m in M:
            adj[m] |= (1 << 0)
        # B is a tournament
        for i in range(len(B)):
            for j in range(i+1, len(B)):
                if rng.randrange(2): adj[B[i]] |= (1 << B[j])
                else: adj[B[j]] |= (1 << B[i])
        # Random arcs among {1} u M, and between {1} u M and B
        others = [1] + M
        for i in range(len(others)):
            for j in range(i+1, len(others)):
                r = rng.randrange(3)
                if r == 0: adj[others[i]] |= (1 << others[j])
                elif r == 1: adj[others[j]] |= (1 << others[i])
        for u in others:
            for b in B:
                r = rng.randrange(3)
                if r == 0: adj[u] |= (1 << b)
                elif r == 1: adj[b] |= (1 << u)
        # Check alpha <= 2
        undir = [0]*9
        for u in range(9):
            for v in range(9):
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    undir[u] |= (1 << v)
        alpha_ok = True
        for i in range(9):
            for j in range(i+1, 9):
                if (undir[i] >> j) & 1: continue
                for k in range(j+1, 9):
                    if not ((undir[i] >> k) & 1) and not ((undir[j] >> k) & 1):
                        alpha_ok = False; break
                if not alpha_ok: break
            if not alpha_ok: break
        if not alpha_ok:
            continue
        # Check SC (via reachability from 0 and to 0)
        def reach(start, a):
            vis = 1 << start
            q = [start]
            while q:
                u = q.pop()
                nxt = a[u] & ~vis
                while nxt:
                    b = nxt & -nxt
                    v = b.bit_length() - 1
                    vis |= b
                    q.append(v)
                    nxt ^= b
            return vis
        if reach(0, adj) != (1 << 9) - 1:
            continue
        rev = [0]*9
        for u in range(9):
            for v in range(9):
                if (adj[u] >> v) & 1: rev[v] |= (1 << u)
        if reach(0, rev) != (1 << 9) - 1:
            continue

        tested += 1
        qks = fast_qks_alpha2(9, adj)
        t, _, _ = exact_wlqk_lp(9, qks)
        if t < min_t: min_t = t
        if t < Fraction(1, 2): fails += 1
    print(f"Random n=9 oriented SC alpha<=2 delta^+=1: tested={tested}, fails={fails}, min_t={min_t}")

if __name__ == "__main__":
    check_51_aM0_unconstrained()
    check_dplus1_n9_random()
