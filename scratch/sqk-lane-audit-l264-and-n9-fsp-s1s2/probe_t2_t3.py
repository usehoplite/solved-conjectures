import random
from fractions import Fraction
from probe_Htilde import get_Htilde_qks, is_Htilde_valid_sc
from probe_exact_32_42_33 import solve_wlqk_with_u_in_U
from probe_targets import solve_wlqk_lp, get_qks

def inspect_K3_u_S_edge_case():
    """Find and inspect the 1/320 K3 u S lex-max non-QK edge case, and test bad-set-excluded lex-max!"""
    rng = random.Random(2693)
    for n_S in [3, 4, 5, 6]:
        n = 3 + n_S
        H3_mask = 7
        full = (1 << n) - 1
        for trial in range(80):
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
            qks = get_qks(n, adj)
            t_opt, w = solve_wlqk_lp(n, qks)
            best = None
            for (q, c1, is_qk) in cand_J:
                val = sum(w[v] for v in range(n) if (c1 >> v) & 1)
                key = (val, bin(c1).count('1'))
                if best is None or key > best[0]:
                    best = (key, q, c1, is_qk)
            if not best[3]:
                q, c1 = best[1], best[2]
                c2 = c1
                m = c1
                while m:
                    lb = m & -m
                    c2 |= adj[lb.bit_length() - 1]
                    m ^= lb
                unc = full ^ c2
                print(f"Found K3 u S non-QK lex-max: n={n}, adj={adj}")
                print(f"  H3 arcs: {[bin(adj[i] & 7) for i in range(3)]}")
                print(f"  J*={[v for v in range(n) if (q>>v)&1]}, unc={[v for v in range(n) if (unc>>v)&1]}, w={[str(x) for x in w]}, t_opt={t_opt}")
                return

def test_bad_set_proof_K3_u_S():
    """
    Test for K3 u S: what if we define S_good = {s in S : exists J containing s (subset {s} u H3) with H3 subseteq N^{++}[J]},
    and check whether for EVERY s in S_bad = S \ S_good, s is dominated by H3?
    And test whether the EXACT quadratic form sum_v w(v) w(N^+[J_v]) >= (n+1)/(2n) holds!
    Wait: in K3 u S, if H3 = C3 (h1->h2->h3->h1):
      For every s in S_bad: s is adjacent to ALL 3 of H3, and at least 2 of H3 dominate s!
      Can we assign a distribution over {h1, h2, h3} to s in S_bad?
      YES! Assign weight 1/3 each to {h1}, {h2}, {h3}? No, if h1->s and h2->s, then s is in N^+[h1] AND N^+[h2]!
    Let's test BOTH C3 u S and Transitive-K3 u S!
    """
    rng = random.Random(4242)
    c3_fails = 0
    tr_fails = 0
    c3_n = 0
    tr_n = 0
    for n_S in [3, 4, 5, 6]:
        n = 3 + n_S
        for _ in range(100):
            adj = [0] * n
            # Half C3, half transitive (with optional digons)
            is_c3 = rng.random() < 0.5
            if is_c3:
                adj[0] |= (1 << 1); adj[1] |= (1 << 2); adj[2] |= (1 << 0)
            else:
                adj[0] |= (1 << 1) | (1 << 2); adj[1] |= (1 << 2)
                if rng.random() < 0.3: adj[1] |= (1 << 0)
                if rng.random() < 0.3: adj[2] |= (1 << 1)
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
            qks = get_qks(n, adj)
            t_opt, _ = solve_wlqk_lp(n, qks)
            thresh = Fraction(n + 1, 2 * n)
            if is_c3:
                c3_n += 1
                if t_opt < thresh: c3_fails += 1
            else:
                tr_n += 1
                if t_opt < thresh: tr_fails += 1
    print(f"K3 u S: C3 u S ({c3_n} tested, fails={c3_fails}); Transitive-K3 u S ({tr_n} tested, fails={tr_fails})")

inspect_K3_u_S_edge_case()
test_bad_set_proof_K3_u_S()
