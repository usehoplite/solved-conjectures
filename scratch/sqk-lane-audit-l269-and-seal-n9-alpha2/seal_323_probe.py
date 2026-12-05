from fractions import Fraction
import itertools
from explore import all_qks, exact_wlqk_lp
from probe_all import exact_lp_with_constraint

def get_88_fails():
    c_uM = [1, 0, 0, 0, 0, 1, 1, 1]
    fails_111 = []
    fails_000 = []
    for aM in (0b000, 0b111):
        for bm_code in itertools.product((0, 1, 2), repeat=9):
            is_min = True
            for db in range(3):
                for dm in range(3):
                    if db == 0 and dm == 0:
                        continue
                    rot = tuple(bm_code[3*((i+db)%3) + (j+dm)%3] for i in range(3) for j in range(3))
                    if rot < bm_code:
                        is_min = False
                        break
                if not is_min:
                    break
            if not is_min:
                continue
            ok_din = True
            for j in range(3):
                in_from_a = (aM >> j) & 1
                in_from_B = sum(1 for i in range(3) if bm_code[3*i + j] == 1)
                if in_from_a + in_from_B == 0:
                    ok_din = False
                    break
            if not ok_din:
                continue
            n = 8
            adj = [0]*n
            adj[0] |= (1 << 1)
            for j in range(3):
                adj[5+j] |= (1 << 0)
                if (aM >> j) & 1:
                    adj[1] |= (1 << (5+j))
            adj[2] |= (1 << 3); adj[3] |= (1 << 4); adj[4] |= (1 << 2)
            adj[5] |= (1 << 6); adj[6] |= (1 << 7); adj[7] |= (1 << 5)
            for i in range(3):
                for j in range(3):
                    c = bm_code[3*i + j]
                    if c == 1: adj[2+i] |= (1 << (5+j))
                    elif c == 2: adj[5+j] |= (1 << (2+i))
            qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
            t, _, _ = exact_lp_with_constraint(n, qks_0, [(c_uM, Fraction(1, 2))])
            if t < Fraction(1, 2):
                if aM == 0b111:
                    fails_111.append(bm_code)
                else:
                    fails_000.append(bm_code)
    return fails_000, fails_111

def check_structural_facts(fails_000, fails_111):
    print(f"fails_000: {len(fails_000)}, fails_111: {len(fails_111)}")
    # Check fails_111: are ALL 64 having ZERO B->M arcs (no 1 in bm_code)?
    print("fails_111 all have no B->M arc:", all(1 not in bm for bm in fails_111))
    # Check fails_000: how many B->M arcs?
    b_to_m_counts = set(bm.count(1) for bm in fails_000)
    print("fails_000 B->M arc counts:", b_to_m_counts)
    for bm in fails_000[:5]:
        print("  000 bm:", bm)

    # KEY TEST FOR FAILS_111 (AND ARBITRARY |A|!):
    # Suppose in D (arbitrary |A|!), we contract A into TWO vertices:
    #   a1 = A_0 (the vertex in J* cap A, which has ZERO arcs to M^-, or more generally A_no_M = {a in A : N^+(a) cap M^- = empty})
    #   a2 = A_has_M (or just for |A|=2: A = {a1, a2} with a1 !-> M^-, a2 -> M^-!)
    # Wait: even simpler! In fails_111 with |A|=2 (a1 !-> M^-, a2 -> M^-):
    # What if we check: for EVERY bm in fails_111, does EVERY valid 9-vertex oriented alpha(D)<=2 realization
    # (with a1 !-> M^-, a2 -> M^-, delta^+ >= 2, delta^- >= 2) have t_WLQK >= 1/2?
    # Wait: let's check a STRONGER thing!
    # Even WITHOUT delta^+ >= 2 (just alpha(D) <= 2, SC, and a1 !-> M^-, a2 -> M^-),
    # can we find a small set of QKs that ALWAYS gives t >= 1/2?
    # Let's first test ALL 24 fails_000 and ALL 64 fails_111 on the WORST bm=(0,0,0,0,0,0,0,0,0) and bm=(2,2,2,2,2,2,2,2,2)!
    for name, bm in [("all-nonedge", (0,)*9), ("all-M->B", (2,)*9)]:
        checked = 0
        failed = 0
        min_t = Fraction(1)
        for r_a in (0, 1, 2): # 0=none, 1=a1->a2, 2=a2->a1
            for a1M in range(8): # bit j = 1 means m_j -> a1 (since a1 !-> M^-)
                for a1B in itertools.product((0, 1, 2), repeat=3):
                    # Quick alpha<=2 check on {a1, B, M^-}:
                    # If a1 is non-adj to b_i (a1B[i]==0) and non-adj to m_j ((a1M>>j)&1 == 0)
                    # and bm[3*i+j] == 0, then {a1, b_i, m_j} is an indep set of size 3!
                    bad = False
                    for i in range(3):
                        if a1B[i] == 0:
                            for j in range(3):
                                if ((a1M >> j) & 1) == 0 and bm[3*i + j] == 0:
                                    bad = True
                                    break
                        if bad: break
                    if bad: continue
                    for a2B in itertools.product((0, 1, 2), repeat=3):
                        # Check alpha<=2 on {a1, a2, B}: if r_a == 0 and a1B[i]==0 and a2B[i]==0 -> indep 3
                        if r_a == 0:
                            if any(a1B[i] == 0 and a2B[i] == 0 for i in range(3)):
                                continue
                        # Note a2 -> M^- completely, so no indep 3 with a2 and M^-!
                        # Build 9-vertex graph: 0=u*, 1=a1, 2=a2, 3,4,5=B, 6,7,8=M^-
                        adj = [0]*9
                        adj[0] |= (1<<1) | (1<<2)
                        for j in range(3):
                            adj[6+j] |= (1<<0)
                            adj[2] |= (1<<(6+j))
                            if (a1M >> j) & 1:
                                adj[6+j] |= (1<<1)
                        if r_a == 1: adj[1] |= (1<<2)
                        elif r_a == 2: adj[2] |= (1<<1)
                        adj[3] |= (1<<4); adj[4] |= (1<<5); adj[5] |= (1<<3)
                        adj[6] |= (1<<7); adj[7] |= (1<<8); adj[8] |= (1<<6)
                        for i in range(3):
                            for j in range(3):
                                if bm[3*i+j] == 2: adj[6+j] |= (1<<(3+i))
                            if a1B[i] == 1: adj[1] |= (1<<(3+i))
                            elif a1B[i] == 2: adj[3+i] |= (1<<1)
                            if a2B[i] == 1: adj[2] |= (1<<(3+i))
                            elif a2B[i] == 2: adj[3+i] |= (1<<2)
                        # Check delta^+ >= 1 (or >= 2)? Let's check WITHOUT delta^+ >= 2 first!
                        checked += 1
                        qks = all_qks(9, adj)
                        # Fast check: does unweighted/uniform or a quick LP pass?
                        # Actually let's check if {u*,b} (3) + {m}/{m,b} + QKs intersecting A give >= 1/2!
                        t, _, _ = exact_wlqk_lp(9, qks)
                        if t < min_t:
                            min_t = t
                        if t < Fraction(1, 2):
                            failed += 1
        print(f"  {name}: checked={checked}, failed={failed}, min_t_WLQK={min_t}")

if __name__ == "__main__":
    f0, f1 = get_88_fails()
    check_structural_facts(f0, f1)
