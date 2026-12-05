import random
from fractions import Fraction
from probe_targets import get_qks, is_sc, solve_wlqk_lp

def test_n9_323_C3_adversarial():
    """
    Stress-test n=9 oriented SC alpha<=2 digraphs with (|B|,|A|,|M-|) = (3, 2, 3),
    B = C3 = {1,2,3}, M = C3 = {4,5,6}, A = {7,8}, u* = 0,
    specifically focusing on the two H_tilde failure families:
      Family 1: M -> B all 9 arcs (the 11/24 H_tilde obstruction!)
      Family 2: B -> M is the 1-to-1 matching (1->4, 2->5, 3->6), A !-> M (the tU=0 H_tilde obstruction!)
    """
    rng = random.Random(9999)
    for fam in [1, 2]:
        tested = 0
        min_t = Fraction(1)
        fails = 0
        for _ in range(400):
            n = 9
            adj = [0] * n
            # u* = 0 -> A = {7,8}; M = {4,5,6} -> 0
            adj[0] |= (1 << 7) | (1 << 8)
            adj[4] |= 1; adj[5] |= 1; adj[6] |= 1
            # B = C3: 1->2->3->1; M = C3: 4->5->6->4
            adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
            adj[4] |= (1 << 5); adj[5] |= (1 << 6); adj[6] |= (1 << 4)
            g = [0] * n
            for b in [1, 2, 3]:
                g[0] |= (1 << b); g[b] |= 1
            if fam == 1:
                # M -> B all 9 arcs (or with a few non-edges)
                for m in [4, 5, 6]:
                    for b in [1, 2, 3]:
                        if rng.random() < 0.85:
                            adj[m] |= (1 << b)
                        else:
                            g[m] |= (1 << b); g[b] |= (1 << m)
            else:
                # Family 2: 1->4, 2->5, 3->6, other M-B are M->B or non-adj
                adj[1] |= (1 << 4); adj[2] |= (1 << 5); adj[3] |= (1 << 6)
                for m_i, m in enumerate([4, 5, 6]):
                    for b_i, b in enumerate([1, 2, 3]):
                        if m_i == b_i: continue
                        if rng.random() < 0.7:
                            adj[m] |= (1 << b)
                        else:
                            g[m] |= (1 << b); g[b] |= (1 << m)
            # Now orient A={7,8} internally and between A and B u M (keeping G triangle-free!)
            # Pair (7, 8)
            if (g[7] & g[8]) == 0 and rng.random() < 0.35:
                g[7] |= (1 << 8); g[8] |= (1 << 7)
            else:
                if rng.random() < 0.5: adj[7] |= (1 << 8)
                else: adj[8] |= (1 << 7)
            # Pairs A x (B u M)
            pairs = [(a, x) for a in [7, 8] for x in [1, 2, 3, 4, 5, 6]]
            rng.shuffle(pairs)
            for a, x in pairs:
                if fam == 2 and x in [4, 5, 6]:
                    # Force A !-> M! So either x->a or x~a
                    if (g[a] & g[x]) == 0 and rng.random() < 0.4:
                        g[a] |= (1 << x); g[x] |= (1 << a)
                    else:
                        adj[x] |= (1 << a)
                else:
                    if (g[a] & g[x]) == 0 and rng.random() < 0.3:
                        g[a] |= (1 << x); g[x] |= (1 << a)
                    else:
                        if rng.random() < 0.5: adj[a] |= (1 << x)
                        else: adj[x] |= (1 << a)
            if not is_sc(n, adj):
                continue
            qks = get_qks(n, adj)
            t_opt, _ = solve_wlqk_lp(n, qks)
            tested += 1
            if t_opt < min_t:
                min_t = t_opt
            if t_opt < Fraction(1, 2):
                fails += 1
        print(f"n=9 (3,2,3) M=C3 Family {fam}: tested={tested}, min_t={min_t}, fails(<1/2)={fails}")

def check_two_okp_on_K3_u_S():
    """Wait: IS EVERY T3 u S (or K3 u S) ALREADY Two-OKP? No, S can be Paley-7!
    Check what minimum t_WLQK occurs on adversarial K3 u S (including S = Paley-7!)."""
    qr = {1, 2, 4}
    p7 = [0] * 7
    for i in range(7):
        for j in range(7):
            if (j - i) % 7 in qr:
                p7[i] |= (1 << j)
    rng = random.Random(2697)
    n = 10  # K3 (0,1,2) u Paley-7 (3..9)
    min_t = Fraction(1)
    min_ratio = Fraction(10)
    for trial in range(60):
        adj = [0] * n
        if trial < 30:
            # C3
            adj[0] |= (1 << 1); adj[1] |= (1 << 2); adj[2] |= (1 << 0)
        else:
            # T3
            adj[0] |= (1 << 1) | (1 << 2); adj[1] |= (1 << 2)
        for i in range(7):
            for j in range(7):
                if (p7[i] >> j) & 1:
                    adj[3 + i] |= (1 << (3 + j))
        for i in range(3):
            for j in range(3, 10):
                r = rng.random()
                if r < 0.35: pass
                elif r < 0.68: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        qks = get_qks(n, adj)
        t_opt, _ = solve_wlqk_lp(n, qks)
        thresh = Fraction(n + 1, 2 * n)
        if t_opt < min_t: min_t = t_opt
        if t_opt / thresh < min_ratio: min_ratio = t_opt / thresh
    print(f"K3 u Paley-7 (n=10, 60 instances): min_t={min_t}, min_t/((n+1)/(2n))={min_ratio}")

test_n9_323_C3_adversarial()
check_two_okp_on_K3_u_S()
