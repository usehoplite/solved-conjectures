import random
from fractions import Fraction
from itertools import product
from probe_Htilde import get_Htilde_qks, is_Htilde_valid_sc
from probe_exact_32_42_33 import solve_wlqk_with_u_in_U
from probe_targets import solve_wlqk_lp, get_qks

def exhaustive_3_2():
    """
    Exhaustively check ALL (|B|=3, |M-|=2) configurations H_tilde where B = C3 (1->2->3->1),
    u*=0, M={4,5}, a*=6!
    Between B={1,2,3} and M={4,5}: 6 pairs, each in {b->m, m->b, non-adj} (3^6 = 729).
    Between 4 and 5: 3 choices (4->5, 5->4, non-adj). By symmetry of 4,5, only 2 choices: 4->5 or 4~5!
    a_to_M: 4 choices (0, {4}, {5}, {4,5}).
    Total <= 729 * 2 * 4 = 5,832!
    """
    n_B, n_M = 3, 2
    n_H = 6
    B = [1, 2, 3]
    M = [4, 5]
    total_valid_d1 = 0
    fails_d1_noU = 0
    fails_d1_withU = 0
    total_valid_d2 = 0
    fails_d2_noU = 0
    fails_d2_withU = 0
    min_t_d2_noU = Fraction(1)
    min_t_d2_withU = Fraction(1)
    worst_d1_withU = None

    # Fix B = C3: 1->2->3->1
    for rel_45 in [0, 1]:  # 0: 4->5, 1: 4~5 (non-adj)
        for bm_rels in product([0, 1, 2], repeat=6):  # 0: b->m, 1: m->b, 2: non-adj
            # Check triangle-free in G!
            # Non-edges: (0,1),(0,2),(0,3), plus (4,5) if rel_45==1, plus (b,m) if rel==2
            # Only possible triangles: (b,4,5) if rel_45==1 and b~4 and b~5!
            if rel_45 == 1:
                tri = False
                for i in range(3):
                    if bm_rels[i] == 2 and bm_rels[3 + i] == 2:
                        tri = True
                        break
                if tri:
                    continue
            adj_H = [0] * n_H
            adj_H[1] |= (1 << 2)
            adj_H[2] |= (1 << 3)
            adj_H[3] |= (1 << 1)
            adj_H[4] |= 1
            adj_H[5] |= 1
            if rel_45 == 0:
                adj_H[4] |= (1 << 5)
            for idx, b in enumerate(B):
                r4 = bm_rels[idx]
                if r4 == 0: adj_H[b] |= (1 << 4)
                elif r4 == 1: adj_H[4] |= (1 << b)
                r5 = bm_rels[3 + idx]
                if r5 == 0: adj_H[b] |= (1 << 5)
                elif r5 == 1: adj_H[5] |= (1 << b)

            for a_mask_bits in range(4):
                a_to_M = 0
                if a_mask_bits & 1: a_to_M |= (1 << 4)
                if a_mask_bits & 2: a_to_M |= (1 << 5)
                if not is_Htilde_valid_sc(3, 2, adj_H, a_to_M, min_indeg=1):
                    continue
                total_valid_d1 += 1
                qks = get_Htilde_qks(3, 2, adj_H, a_to_M)
                t_noU, _ = solve_wlqk_lp(7, qks)
                if t_noU < Fraction(1, 2):
                    fails_d1_noU += 1
                    t_withU, wU = solve_wlqk_with_u_in_U(6, B, M, qks)
                    if t_withU < Fraction(1, 2):
                        fails_d1_withU += 1
                        if worst_d1_withU is None:
                            worst_d1_withU = (rel_45, bm_rels, a_mask_bits, t_withU, wU)
                if is_Htilde_valid_sc(3, 2, adj_H, a_to_M, min_indeg=2):
                    total_valid_d2 += 1
                    if t_noU < min_t_d2_noU:
                        min_t_d2_noU = t_noU
                    if t_noU < Fraction(1, 2):
                        fails_d2_noU += 1
                        t_withU, _ = solve_wlqk_with_u_in_U(6, B, M, qks)
                        if t_withU < min_t_d2_withU:
                            min_t_d2_withU = t_withU
                        if t_withU < Fraction(1, 2):
                            fails_d2_withU += 1

    print(f"EXHAUSTIVE (3, 2) H_tilde:")
    print(f"  d->=1: total={total_valid_d1}, fails_noU={fails_d1_noU}, fails_withU={fails_d1_withU}")
    if worst_d1_withU:
        print(f"    sample d->=1 fail withU: {worst_d1_withU}")
    print(f"  d->=2: total={total_valid_d2}, fails_noU={fails_d2_noU} (min_t={min_t_d2_noU}), fails_withU={fails_d2_withU}")

def test_K3_u_S_lexmax():
    """
    Test a clean constructive proof for K3 u S (S1 = {0,1,2} semicomplete, S2 = {3..n-1} semicomplete).
    Question: if we take the lex-max independent set J* over ONLY independent sets J that cover H3 in N^{++}[J],
    is J* ALWAYS a QK of D, AND does it ALWAYS have w(N^+[J*]) >= (n+1)/(2n)?
    """
    rng = random.Random(2693)
    fails_not_qk = 0
    fails_cov = 0
    tested = 0
    for n_S in [3, 4, 5, 6]:
        n = 3 + n_S
        H3_mask = 7
        full = (1 << n) - 1
        for _ in range(80):
            adj = [0] * n
            for i in range(3):
                for j in range(i + 1, 3):
                    r = rng.random()
                    if r < 0.45: adj[i] |= (1 << j)
                    elif r < 0.9: adj[j] |= (1 << i)
                    else: adj[i] |= (1 << j); adj[j] |= (1 << i)
            for i in range(3, n):
                for j in range(i + 1, n):
                    r = rng.random()
                    if r < 0.45: adj[i] |= (1 << j)
                    elif r < 0.9: adj[j] |= (1 << i)
                    else: adj[i] |= (1 << j); adj[j] |= (1 << i)
            for i in range(3):
                for j in range(3, n):
                    r = rng.random()
                    if r < 0.35: pass
                    elif r < 0.65: adj[i] |= (1 << j)
                    elif r < 0.95: adj[j] |= (1 << i)
                    else: adj[i] |= (1 << j); adj[j] |= (1 << i)
            # Find all independent sets J that cover H3 in N^{++}[J]
            undir = [0] * n
            for u in range(n):
                for v in range(n):
                    if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                        undir[u] |= (1 << v)
            cand_J = []
            for u in range(n):
                c1 = (1 << u) | adj[u]
                c2 = c1
                m = c1
                while m:
                    lb = m & -m
                    c2 |= adj[lb.bit_length() - 1]
                    m ^= lb
                if (c2 & H3_mask) == H3_mask:
                    cand_J.append((1 << u, c1, c2 == full))
                for v in range(u + 1, n):
                    if not ((undir[u] >> v) & 1):
                        c1 = (1 << u) | (1 << v) | adj[u] | adj[v]
                        c2 = c1
                        m = c1
                        while m:
                            lb = m & -m
                            c2 |= adj[lb.bit_length() - 1]
                            m ^= lb
                        if (c2 & H3_mask) == H3_mask:
                            cand_J.append(((1 << u) | (1 << v), c1, c2 == full))
            # Test on adversarial dual weight w from full QK LP!
            qks = get_qks(n, adj)
            t_opt, w = solve_wlqk_lp(n, qks)
            tested += 1
            # Find lex-max in cand_J
            best = None
            for (q, c1, is_qk) in cand_J:
                val = sum(w[v] for v in range(n) if (c1 >> v) & 1)
                key = (val, bin(c1).count('1'))
                if best is None or key > best[0]:
                    best = (key, q, c1, is_qk)
            if not best[3]:
                fails_not_qk += 1
            if best[0][0] < Fraction(n + 1, 2 * n):
                fails_cov += 1
    print(f"K3 u S lex-max over H3-covering IS: tested={tested}, fails_not_qk={fails_not_qk}, fails_cov(<(n+1)/2n)={fails_cov}")

exhaustive_3_2()
test_K3_u_S_lexmax()
