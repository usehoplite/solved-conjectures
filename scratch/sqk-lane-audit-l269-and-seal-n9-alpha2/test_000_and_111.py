from fractions import Fraction
import itertools
from explore import all_qks, exact_wlqk_lp
from seal_323_probe import get_88_fails

def test_000_sample():
    fails_000, fails_111 = get_88_fails()
    # Test the first 3 of fails_000 (including sparsest (0,0,1, 1,0,0, 0,1,0) and densest (2,2,1, 1,2,2, 2,1,2))
    targets = [fails_000[0], fails_000[-1]]
    for bm in targets:
        checked = 0
        failed = 0
        min_t = Fraction(1)
        worst = None
        # 0=u*, 1=a1, 2=a2, 3,4,5=B, 6,7,8=M^-
        # a1, a2 have NO arcs to M^-!
        for r_a in (0, 1, 2): # 0=none, 1=a1->a2, 2=a2->a1 (by symmetry of a1,a2 we only need 0, 1!)
            if r_a == 2: continue
            for a1M in range(8):
                for a2M in range(8):
                    if r_a == 0:
                        # Check {a1, a2, m_j} indep
                        if any(((a1M >> j) & 1) == 0 and ((a2M >> j) & 1) == 0 for j in range(3)):
                            continue
                    for a1B in itertools.product((0, 1, 2), repeat=3):
                        # Check {a1, b_i, m_j} indep
                        bad = False
                        for i in range(3):
                            if a1B[i] == 0:
                                for j in range(3):
                                    if ((a1M >> j) & 1) == 0 and bm[3*i + j] == 0:
                                        bad = True; break
                            if bad: break
                        if bad: continue
                        for a2B in itertools.product((0, 1, 2), repeat=3):
                            if r_a == 0 and any(a1B[i] == 0 and a2B[i] == 0 for i in range(3)):
                                continue
                            bad = False
                            for i in range(3):
                                if a2B[i] == 0:
                                    for j in range(3):
                                        if ((a2M >> j) & 1) == 0 and bm[3*i + j] == 0:
                                            bad = True; break
                                if bad: break
                            if bad: continue
                            # Require SC: A must have at least one arc to B!
                            if not (1 in a1B or 1 in a2B):
                                continue
                            adj = [0]*9
                            adj[0] |= (1<<1) | (1<<2)
                            for j in range(3):
                                adj[6+j] |= (1<<0)
                                if (a1M >> j) & 1: adj[6+j] |= (1<<1)
                                if (a2M >> j) & 1: adj[6+j] |= (1<<2)
                            if r_a == 1: adj[1] |= (1<<2)
                            adj[3] |= (1<<4); adj[4] |= (1<<5); adj[5] |= (1<<3)
                            adj[6] |= (1<<7); adj[7] |= (1<<8); adj[8] |= (1<<6)
                            for i in range(3):
                                for j in range(3):
                                    if bm[3*i+j] == 1: adj[3+i] |= (1<<(6+j))
                                    elif bm[3*i+j] == 2: adj[6+j] |= (1<<(3+i))
                                if a1B[i] == 1: adj[1] |= (1<<(3+i))
                                elif a1B[i] == 2: adj[3+i] |= (1<<1)
                                if a2B[i] == 1: adj[2] |= (1<<(3+i))
                                elif a2B[i] == 2: adj[3+i] |= (1<<2)
                            # Quick check: delta^+ >= 1 (SC)
                            if any(adj[v] == 0 for v in range(9)):
                                continue
                            checked += 1
                            if checked > 5000:
                                continue
                            qks = all_qks(9, adj)
                            t, _, w = exact_wlqk_lp(9, qks)
                            if t < min_t:
                                min_t = t
                                worst = (r_a, a1M, a2M, a1B, a2B, t, w)
                            if t < Fraction(1, 2):
                                failed += 1
        print(f"000 bm={bm}: total_valid={checked}, tested={min(checked,5000)}, failed={failed}, min_t={min_t}")
        if worst:
            print(f"  worst: r_a={worst[0]}, a1M={worst[1]:03b}, a2M={worst[2]:03b}, a1B={worst[3]}, a2B={worst[4]}, t={worst[5]}")

if __name__ == "__main__":
    test_000_sample()
