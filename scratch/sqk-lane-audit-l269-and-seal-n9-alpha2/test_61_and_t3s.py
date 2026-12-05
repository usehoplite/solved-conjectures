from fractions import Fraction
import itertools
import time
from explore import all_qks, exact_wlqk_lp
from seal_323_exhaustive import fast_check_ge_half

def check_61_sample_and_all():
    """
    Check H_tilde(6, 1): vertices 0=u*, 1=a*, 2..7=B (6-tournament), 8=m.
    First generate all 56 non-isomorphic 6-tournaments via degree-sequence + canonical hash?
    Even simpler: generate all 56 6-tournaments by extending the 12 5-tournaments (12 * 32 = 384 candidates, canonicalize by 6! = 720)!
    """
    t0 = time.time()
    # 12 5-tournaments
    t5_reps = []
    seen5 = set()
    edges5 = [(i, j) for i in range(5) for j in range(i+1, 5)]
    for mask in range(1 << 10):
        adj5 = [0]*5
        for idx, (i, j) in enumerate(edges5):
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
        if best not in seen5:
            seen5.add(best)
            t5_reps.append(adj5)

    # Extend to 6-tournaments
    t6_reps = []
    seen6 = set()
    for adj5 in t5_reps:
        for ext in range(1 << 5):
            adj6 = list(adj5) + [0]
            for i in range(5):
                if (ext >> i) & 1: adj6[5] |= (1 << i)
                else: adj6[i] |= (1 << 5)
            # Fast canonicalization: sort by out-degree first!
            degs = [bin(adj6[i]).count("1") for i in range(6)]
            buckets = {}
            for i, d in enumerate(degs):
                buckets.setdefault(d, []).append(i)
            groups = [buckets[d] for d in sorted(buckets)]
            best = None
            for prod in itertools.product(*(itertools.permutations(g) for g in groups)):
                p = [x for g in prod for x in g]
                code = 0; bit = 0
                for i in range(6):
                    for j in range(i+1, 6):
                        if (adj6[p[i]] >> p[j]) & 1: code |= (1 << bit)
                        bit += 1
                if best is None or code < best: best = code
            if best not in seen6:
                seen6.add(best)
                t6_reps.append(adj6)
    print(f"Generated {len(t6_reps)} non-isomorphic 6-tournaments (expected 56) in {time.time()-t0:.2f}s")

    # Test H_tilde(6, 1) UNCONSTRAINED for aM=1 and aM=0 (d^-(m)>=1)
    fails_aM1 = 0
    fails_aM0 = 0
    tot1 = 0
    tot0 = 0
    for adj6 in t6_reps:
        for bm in itertools.product((0, 1, 2), repeat=6):
            tot1 += 1
            n = 9
            adj = [0]*n
            adj[0] |= (1 << 1)
            adj[8] |= (1 << 0)
            adj[1] |= (1 << 8)
            for i in range(6):
                for j in range(6):
                    if (adj6[i] >> j) & 1: adj[2+i] |= (1 << (2+j))
                if bm[i] == 1: adj[2+i] |= (1 << 8)
                elif bm[i] == 2: adj[8] |= (1 << (2+i))
            qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
            ok, _ = fast_check_ge_half(n, qks_0, None)
            if not ok:
                fails_aM1 += 1
            if 1 in bm:
                tot0 += 1
                adj0 = list(adj)
                adj0[1] &= ~(1 << 8)
                qks_00 = [(q, c) for (q, c) in all_qks(n, adj0) if not ((q >> 1) & 1)]
                ok0, _ = fast_check_ge_half(n, qks_00, None)
                if not ok0:
                    fails_aM0 += 1
    print(f"H_tilde(6, 1) UNCONSTRAINED: aM=1: {tot1} tested, {fails_aM1} fails; aM=0(d^-(m)>=1): {tot0} tested, {fails_aM0} fails; time={time.time()-t0:.1f}s")

if __name__ == "__main__":
    check_61_sample_and_all()
