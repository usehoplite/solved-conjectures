from fractions import Fraction
from audit_l259 import bits, is_oriented, is_sc, alpha_le_2, n_plus_closed, n_pp_closed, all_is, all_qks

# 11 vertices:
# 0 = u*
# 1,2,3 = B (C3: 1->2->3->1), N_Gbar(0) = {1,2,3}
# 4,5,6 = M^- (C3: 4->5->6->4), M^- -> 0, M^- -> 7, and 4->1, 5->2, 6->3 (so M^-_0 = empty!)
# 7 = S, 0->7, 7->{1,2,3,8,9,10}
# 8,9,10 = A (C3: 8->9->10->8), 0->A, 7->A
# Between A and B: B -> A? Wait: if 1->8, then P1={0,1} already covers 8 via 0->8.
# Between A and M^-: 8->4, 9->5, 10->6; what about 8 vs 5,6?
# To keep M^- non-adjacent to B except 4->1, 5->2, 6->3:
#   Notice {4,2} is non-adjacent, so to keep alpha<=2, 8,9,10 MUST be adjacent to at least one of {4,2}, which they are since B->A!
# Between A={8,9,10} and M^-={4,5,6}:
#   Try: 8->4, 9->5, 10->6, and reverse the other 6 arcs (4->9, 4->10? No, let's minimize coverage of {4,2} and {8}!)
#   Actually, try all 2^6 orientations of the remaining 6 arcs between A and M^-!

def build_and_test():
    n = 11
    base = [0] * n
    # 0 -> 7, 8, 9, 10
    for v in [7, 8, 9, 10]: base[0] |= (1 << v)
    # B = {1,2,3} C3
    base[1] |= (1 << 2); base[2] |= (1 << 3); base[3] |= (1 << 1)
    # M^- = {4,5,6} C3
    base[4] |= (1 << 5); base[5] |= (1 << 6); base[6] |= (1 << 4)
    # M^- -> 0 and M^- -> 7
    for m in [4, 5, 6]:
        base[m] |= (1 << 0) | (1 << 7)
    # 4->1, 5->2, 6->3 (all other B-M^- pairs non-adjacent)
    base[4] |= (1 << 1); base[5] |= (1 << 2); base[6] |= (1 << 3)
    # 7 -> B and 7 -> A
    for v in [1, 2, 3, 8, 9, 10]: base[7] |= (1 << v)
    # A = {8,9,10} C3
    base[8] |= (1 << 9); base[9] |= (1 << 10); base[10] |= (1 << 8)
    # B -> A (all 9 arcs)
    for b in [1, 2, 3]:
        for a in [8, 9, 10]:
            base[b] |= (1 << a)
    # 8->4, 9->5, 10->6
    base[8] |= (1 << 4); base[9] |= (1 << 5); base[10] |= (1 << 6)

    # Try symmetric orientations of the other 6 pairs between A and M^-:
    # pair type 1: (8,5),(9,6),(10,4) -> either A->M^- or M^-->A or non-adj
    # pair type 2: (8,6),(9,4),(10,5) -> either A->M^- or M^-->A or non-adj
    for t1 in [0, 1, 2]:
        for t2 in [0, 1, 2]:
            adj = list(base)
            for i in range(3):
                a = 8 + i
                m1 = 4 + ((i + 1) % 3)
                m2 = 4 + ((i + 2) % 3)
                if t1 == 1: adj[a] |= (1 << m1)
                elif t1 == 2: adj[m1] |= (1 << a)
                if t2 == 1: adj[a] |= (1 << m2)
                elif t2 == 2: adj[m2] |= (1 << a)
            if not (is_oriented(adj) and is_sc(adj) and alpha_le_2(adj)):
                continue
            qks = set(all_qks(adj))
            # Check if P1=(0,1), P2=(0,2), P3=(0,3) are all QKs
            if not all((0, b) in qks for b in [1, 2, 3]):
                continue
            # Check symmetric weights: a_tot on A, b_tot on B, g_tot on M^-
            # Want: S=(7,) is IS-maximizer (cov = a_tot + b_tot),
            # and a_tot + (2/3)*b_tot < 1/2!
            # Test a grid of (a_tot, b_tot, g_tot)
            iss = all_is(adj)
            for a_num in range(1, 30):
                for b_num in range(1, 30 - a_num):
                    g_num = 30 - a_num - b_num
                    if a_num + Fraction(2 * b_num, 3) >= 15:
                        continue
                    w = [Fraction(0)] * n
                    for v in [1, 2, 3]: w[v] = Fraction(b_num, 90)
                    for v in [4, 5, 6]: w[v] = Fraction(g_num, 90)
                    for v in [8, 9, 10]: w[v] = Fraction(a_num, 90)
                    cov7 = sum(w[v] for v in bits(n_plus_closed(adj, (7,)), n))
                    best = max(sum(w[v] for v in bits(n_plus_closed(adj, S), n)) for S in iss)
                    if cov7 == best:
                        max_iss = [S for S in iss if sum(w[v] for v in bits(n_plus_closed(adj, S), n)) == best]
                        print(f"COUNTEREXAMPLE TO THM 2.8!! t1={t1}, t2={t2}, a={a_num}/30, b={b_num}/30, g={g_num}/30")
                        print(f"  max_iss={max_iss}, cov7={cov7}, avg_P={Fraction(a_num,30) + Fraction(2*b_num,90)}")
                        print(f"  adj={adj}")
                        return
    print("No counterexample found in this 11v family.")

build_and_test()
