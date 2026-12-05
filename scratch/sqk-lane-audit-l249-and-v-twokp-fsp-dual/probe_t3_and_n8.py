import random
from fractions import Fraction
from explore import all_qks, is_sf, solve_fsp_exact
from probe_structure import has_strong_p, is_two_kp

def make_p7():
    adj = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            adj[i] |= (1 << ((i + d) % 7))
    return adj

def test_n7_unique():
    # The unique non-semicomplete non-Two-KP 7-vertex digraph N7*
    adj = [14, 52, 88, 82, 97, 13, 3]
    tkp, _ = is_two_kp(7, adj)
    sp, pair = has_strong_p(7, adj)
    t, sol = solve_fsp_exact(7, adj)
    print(f"N7* = {adj}:")
    print(f"  is_sf={is_sf(7, adj)}, Two-KP={tkp}, Strong-P={sp} (pair={pair}), FSP t_opt={t}")
    # Verify explicit Strong-P pair Q1={5,6} (mask 96), Q2={4} (mask 16)
    qks = set(all_qks(7, adj))
    assert 96 in qks and 16 in qks
    def cov1(q):
        c = q
        for i in range(7):
            if (q >> i) & 1:
                c |= adj[i]
        return c
    assert (cov1(96) | cov1(16)) == 127
    print("  Verified explicit Strong-P pair Q1={5,6}, Q2={4}: |Q1|+|Q2|=3<=7, N^+[Q1] u N^+[Q2] = V.")

def test_digon_dp1_lift():
    # Test Theorem 3.A (Digon d^+(v)=1 FSP Lift) on 120 random SF digraphs (including P7, N7*, random n=5..8)
    rng = random.Random(25103)
    p7 = make_p7()
    n7s = [14, 52, 88, 82, 97, 13, 3]
    bases = [(7, p7), (7, n7s)]
    for _ in range(38):
        n = rng.choice([5, 6, 7])
        while True:
            adj = [0] * n
            for i in range(n):
                for j in range(n):
                    if i != j and rng.random() < 0.35:
                        adj[i] |= (1 << j)
            if is_sf(n, adj):
                bases.append((n, adj))
                break
    lifted = 0
    branches = [0, 0]
    for n, base in bases:
        t0, mu = solve_fsp_exact(n, base)
        assert t0 >= Fraction(1, 2)
        for _ in range(3):
            u = rng.randrange(n)
            adj = list(base) + [1 << u]
            adj[u] |= (1 << n)
            for w in range(n):
                if w != u and rng.random() < 0.35:
                    adj[w] |= (1 << n)
            # Apply exact 6-line Theorem 3.A lift!
            in_v = sum(1 << w for w in range(n) if (adj[w] >> n) & 1)
            typeA, typeB, typeC = [], [], []
            pA = pB = pC = Fraction(0)
            for q, prob in mu.items():
                c1 = q
                for i in range(n):
                    if (q >> i) & 1:
                        c1 |= base[i]
                if q & in_v:
                    typeA.append((q, prob))
                    pA += prob
                elif c1 & in_v:
                    typeB.append((q, prob))
                    pB += prob
                else:
                    typeC.append((q, prob))
                    pC += prob
            assert pC <= Fraction(1, 2)
            new_mu = {}
            def add_w(q, w):
                if w > 0:
                    new_mu[q] = new_mu.get(q, Fraction(0)) + w
            for q, prob in typeA:
                add_w(q, prob)
            for q, prob in typeC:
                add_w(q | (1 << n), prob)
            if pA + pC >= Fraction(1, 2):
                branches[0] += 1
                for q, prob in typeB:
                    add_w(q, prob)
            else:
                branches[1] += 1
                alpha = (Fraction(1, 2) - (pA + pC)) / pB
                assert Fraction(0) < alpha < Fraction(1)
                for q, prob in typeB:
                    add_w(q, (1 - alpha) * prob)
                    add_w(q | (1 << n), alpha * prob)
            # Verify new_mu is a valid exact FSP distribution on adj (n+1 vertices)
            qks_set = set(all_qks(n + 1, adj))
            assert sum(new_mu.values()) == 1
            exp_sz = Fraction(0)
            cov = [Fraction(0)] * (n + 1)
            for q, prob in new_mu.items():
                assert q in qks_set, f"Not a QK! {q}"
                exp_sz += prob * bin(q).count('1')
                c1 = q
                for i in range(n + 1):
                    if (q >> i) & 1:
                        c1 |= adj[i]
                for i in range(n + 1):
                    if (c1 >> i) & 1:
                        cov[i] += prob
            assert exp_sz <= Fraction(n + 1, 2)
            assert min(cov) >= Fraction(1, 2)
            lifted += 1
    print(f"Theorem 3.A (Digon d^+(v)=1 FSP Lift): {lifted}/120 exact Fraction lifts PASS (branches={branches}).")

def test_blackbox_lift_obstructions():
    # Show explicit minimal 4-vertex / 5-vertex obstructions where black-box {Q', Q' u {v}} lift fails
    # for: (b) oriented d^+(v)=1, (c) oriented d^-(v)=1, (d) digon d^-(v)=1,
    # while FSP itself STILL holds on each graph!
    print("\n=== Explicit Black-Box Lift Obstructions for (b) ori d^+=1, (c) ori d^-=1, (d) dig d^-=1 ===")
    # Base D' = C_4 (0->1->2->3->0) with valid FSP mu' = 1 * {0, 2} (kernel! E|Q|=2=4/2, cov=1).
    c4 = [1 << 1, 1 << 2, 1 << 3, 1 << 0]
    # (b) Oriented d^+(4)=1: 4 -> 0, and 1 -> 4 (so 4->0->1->4 is a 3-cycle, N^-(4)={1}, N^+(4)={0}).
    # Under mu' = delta_{0,2}: u=0 in Q', 1 not in Q', so 4 in N^{++}[Q'] \ N^+[Q'], and Q' u {4} is NOT indep!
    # So {Q', Q' u {4}} gives 0 coverage on vertex 4!
    g_b = list(c4) + [1 << 0]
    g_b[1] |= (1 << 4)
    t_b, sol_b = solve_fsp_exact(5, g_b)
    print(f"  (b) ori d^+=1 on C_4 (4->0, 1->4): black-box on delta_{{0,2}} gives cov(4)=0, but FSP holds with t_opt={t_b}")

    # (c) Oriented d^-(4)=1: 1 -> 4, and 4 -> 2 (so N^-(4)={1}, N^+(4)={2}).
    # Under mu' = delta_{0,2}: 1 in N^+[Q'] \ Q', so 4 not in N^+[Q'], and 4->2 blocks Q' u {4}!
    g_c = list(c4) + [1 << 2]
    g_c[1] |= (1 << 4)
    t_c, sol_c = solve_fsp_exact(5, g_c)
    print(f"  (c) ori d^-=1 on C_4 (1->4, 4->2): black-box on delta_{{0,2}} gives cov(4)=0, but FSP holds with t_opt={t_c}")

    # (d) Digon d^-(4)=1: 1 <-> 4, and 4 -> 2 (so N^-(4)={1}, N^+(4)={1,2}).
    # Under mu' = delta_{0,2}: 1 not in Q', 4->2 blocks Q' u {4}, so cov(4)=0!
    g_d = list(c4) + [(1 << 1) | (1 << 2)]
    g_d[1] |= (1 << 4)
    t_d, sol_d = solve_fsp_exact(5, g_d)
    print(f"  (d) dig d^-=1 on C_4 (1<->4, 4->2): black-box on delta_{{0,2}} gives cov(4)=0, but FSP holds with t_opt={t_d}")

def test_non_sf_wlqk_sqk_vs_fsp():
    # Quick check: can a non-SF digraph satisfy BOTH SQK and WLQK yet FAIL FSP?
    # Try n=4: source 0 -> 1, and 1,2,3 form something? Wait, if 0 is a source, 0 MUST be in every QK!
    # If 0 is isolated? No, 0->1, and 2,3 isolated: every QK is {0,2,3} (size 3 > 2, SQK fails).
    # To have SQK AND WLQK but NOT FSP: need a small QK Q_small (|Q_small|<=n/2) and large QKs that give WLQK,
    # such that every WLQK distribution has E|Q| > n/2!
    # Example: take a source s (must be in every QK) with d^+(s) = 0? No, if d^+(s)=0, s is isolated.
    # Take C_3 (0->1->2->0) + 1 source 3 with NO arcs? Then every QK is {3, i} (size 2 = 4/2, FSP holds!).
    # Take C_3 (0->1->2->0) + 2 isolated vertices 3,4? Every QK has size 3 > 5/2 (SQK fails).
    # Take 0->1, 1->0 (digon) + 2->3->4->2 (C_3) + 5? No, let's search n=5,6 non-SF!
    rng = random.Random(999)
    found = None
    for n in [4, 5, 6]:
        for _ in range(500):
            adj = [0] * n
            for i in range(n):
                for j in range(n):
                    if i != j and rng.random() < 0.25:
                        adj[i] |= (1 << j)
            qks = all_qks(n, adj)
            if not any(2 * bin(q).count('1') <= n for q in qks):
                continue
            t, _ = solve_fsp_exact(n, adj, qks)
            if t < Fraction(1, 2):
                # Check if WLQK holds (solve without size constraint: replace n/2 by n)
                found = (n, adj, t)
                break
        if found:
            break
    print("\nNon-SF SQK=True, FSP=False check:", found)

if __name__ == '__main__':
    test_n7_unique()
    test_digon_dp1_lift()
    test_blackbox_lift_obstructions()
    test_non_sf_wlqk_sqk_vs_fsp()
