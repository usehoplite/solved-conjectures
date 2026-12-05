import random
from fractions import Fraction
from probe_thm52 import n1_mask, n2_mask, is_indep, g6_pair_on_rem

def check_glued():
    # Test 1: S = {0->1, 0->2, 4->1, 3->1} or {0->1, 0->2, 3->1, 4->1, 5->1} etc.
    # Actually test ALL 2-dicolorable graphs where we glue K_{1,2} and K_{2,1} and isolated vertices with bridges
    # AND test whether per-WCC g6_pair_on_rem EVER exceeds 1/2!
    def wcc_masks(adj, mask):
        rem = mask
        comps = []
        n = len(adj)
        while rem:
            b = rem & -rem
            comp = b
            q = [b.bit_length() - 1]
            rem ^= b
            while q:
                u = q.pop()
                x = rem
                while x:
                    bx = x & -x
                    v = bx.bit_length() - 1
                    if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                        comp |= bx
                        rem ^= bx
                        q.append(v)
                    x ^= bx
            comps.append(comp)
        return comps

    rng = random.Random(31415)
    subs = [m for m in range(64) if m.bit_count() <= 3]
    worst_wcc = Fraction(0, 1)
    worst_wcc_ex = None
    for trial in range(2500):
        ns = rng.randint(3, 9)
        k1 = rng.randint(0, ns)
        V1_S = (1 << k1) - 1
        V2_S = ((1 << ns) - 1) ^ V1_S
        adj = [0] * ns
        mode = trial % 4
        for i in range(ns):
            for j in range(ns):
                if i == j: continue
                same = (((V1_S >> i) & 1) == ((V1_S >> j) & 1))
                if mode == 0:
                    if i < j and rng.random() < 0.35: adj[i] |= 1 << j
                elif mode == 1:
                    if i < j and rng.random() < 0.2: adj[i] |= 1 << j
                elif mode == 2:
                    if same:
                        if i < j and rng.random() < 0.35: adj[i] |= 1 << j
                    else:
                        if rng.random() < 0.25: adj[i] |= 1 << j
                else:
                    if same:
                        if i < j and rng.random() < 0.6: adj[i] |= 1 << j
                    else:
                        if rng.random() < 0.45: adj[i] |= 1 << j
        srcs = [u for u in range(ns) if not any((adj[w] >> u) & 1 for w in range(ns))]
        if not srcs: continue
        cov_states = [0] * 6
        for u in srcs:
            uncov_mask = rng.choice(subs)
            for r in range(6):
                if not ((uncov_mask >> r) & 1):
                    cov_states[r] |= 1 << u
        full = (1 << ns) - 1
        alg_sizes = []
        for r in range(6):
            F = 0
            for u in srcs:
                if not ((cov_states[r] >> u) & 1):
                    F |= 1 << u
            rem = full & ~n1_mask(adj, F)
            sz = F.bit_count()
            for comp in wcc_masks(adj, rem):
                # if comp is a single vertex, it is in cov_states[r] (or N^{+2}(F)), so needs 0!
                if comp.bit_count() == 1:
                    continue
                q1, q2 = g6_pair_on_rem(adj, comp, V1_S, V2_S)
                sz += min(q1.bit_count(), q2.bit_count())
            alg_sizes.append(sz)
        ratio = Fraction(sum(alg_sizes), 6 * ns)
        if ratio > worst_wcc:
            worst_wcc = ratio
            worst_wcc_ex = (ns, adj, cov_states, alg_sizes)
    print(f"[Per-WCC G6* Alg (6-state)] worst = {worst_wcc}, ex = {worst_wcc_ex}")

    # Test 2: Glued K_{1,3} + K_{3,1} via bridge!
    # K_{1,3}: 0 -> 1, 2, 3.  K_{3,1}: 4, 5, 6 -> 7.  Bridge: 1 -> 7 (or 7 -> 1)
    # Let 0 be ALWAYS covered (prob 1), and 4,5,6 be uncovered in 3 of 6 states (prob 1/2)!
    for bridge in [(1, 7), (7, 1), (0, 7), (4, 1)]:
        ns = 8
        adj = [0] * ns
        for u, v in [(0,1),(0,2),(0,3),(4,7),(5,7),(6,7), bridge]:
            adj[u] |= 1 << v
        # State 0: {0,4,5,6} cov; State 1: {0} cov (4,5,6 uncov)
        cov = [(1<<0)|(1<<4)|(1<<5)|(1<<6), (1<<0)]
        full = (1 << ns) - 1
        mins = [ns + 1, ns + 1]
        for mask in range(1 << ns):
            if not is_indep(adj, mask): continue
            n2 = n2_mask(adj, mask)
            sz = mask.bit_count()
            for r in range(2):
                if (n2 | cov[r]) == full and sz < mins[r]:
                    mins[r] = sz
        # Also run G6* on rem (single component!)
        V1_S = full; V2_S = 0
        g6_sz = []
        for r in range(2):
            F = 0 if r == 0 else ((1<<4)|(1<<5)|(1<<6))
            rem = full & ~n1_mask(adj, F)
            q1, q2 = g6_pair_on_rem(adj, rem, V1_S, V2_S)
            g6_sz.append((F.bit_count(), q1.bit_count(), q2.bit_count()))
        print(f"  bridge {bridge}: opt={mins} avg={Fraction(sum(mins), 2*ns)}, g6={g6_sz}")

check_glued()
