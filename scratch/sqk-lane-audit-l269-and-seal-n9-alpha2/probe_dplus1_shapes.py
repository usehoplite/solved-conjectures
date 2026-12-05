from fractions import Fraction
import itertools
import time
from explore import all_qks
from seal_323_exhaustive import fast_check_ge_half

def check_52_aM00():
    """
    Check H_tilde(5, 2) with aM = 00 (A = {a}, a !-> M^-), delta^-(M^-) >= 2, under w(u*)+w(M^-) <= 1/2.
    B is a 5-tournament with no source (Master C3-Obstruction on B_0 <= B; actually check ALL 12 5-tournaments!).
    M^- has size 2: K2 (m0 -> m1) or I2 ({m0, m1} non-edge).
    Since aM = 00:
      - In K2: m0 needs >= 2 arcs from B; m1 needs >= 1 arc from B.
      - In I2: m0 needs >= 2 arcs from B; m1 needs >= 2 arcs from B; AND no b non-adj to both m0, m1!
    """
    t0 = time.time()
    # Generate all 12 5-tournaments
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

    c_uM = [1, 0, 0, 0, 0, 0, 0, 1, 1]
    for m_arc in (True, False):
        total = 0
        fails = 0
        for adj5 in t5_reps:
            # Automorphisms of adj5
            auts = []
            for p in itertools.permutations(range(5)):
                ok = True
                for u in range(5):
                    for v in range(5):
                        if ((adj5[u] >> v) & 1) != ((adj5[p[u]] >> p[v]) & 1):
                            ok = False; break
                    if not ok: break
                if ok: auts.append(p)
            for bm in itertools.product((0, 1, 2), repeat=10):
                # delta^-(m_j) >= 2 with aM = 00
                in0 = sum(1 for i in range(5) if bm[2*i] == 1)
                in1 = (1 if m_arc else 0) + sum(1 for i in range(5) if bm[2*i+1] == 1)
                if in0 < 2 or in1 < 2:
                    continue
                if not m_arc:
                    if any(bm[2*i] == 0 and bm[2*i+1] == 0 for i in range(5)):
                        continue
                # Canonicalize under auts
                is_min = True
                for p in auts:
                    cand = tuple(bm[2*p[i] + j] for i in range(5) for j in range(2))
                    if cand < bm:
                        is_min = False; break
                if not is_min:
                    continue
                total += 1
                n = 9
                adj = [0]*n
                adj[0] |= (1 << 1)
                adj[7] |= (1 << 0); adj[8] |= (1 << 0)
                if m_arc: adj[7] |= (1 << 8)
                for i in range(5):
                    for j in range(5):
                        if (adj5[i] >> j) & 1: adj[2+i] |= (1 << (2+j))
                    for j in range(2):
                        c = bm[2*i + j]
                        if c == 1: adj[2+i] |= (1 << (7+j))
                        elif c == 2: adj[7+j] |= (1 << (2+i))
                qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
                ok, _ = fast_check_ge_half(n, qks_0, c_uM)
                if not ok:
                    fails += 1
        mname = "K2" if m_arc else "I2"
        print(f"H_tilde(5, 2) aM=00 M^-={mname}: canonical={total}, fails={fails}, elapsed={time.time()-t0:.1f}s")

if __name__ == "__main__":
    check_52_aM00()
