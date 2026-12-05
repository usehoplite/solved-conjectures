import random
from fractions import Fraction
from audit_l259 import (
    bits, is_oriented, is_sc, alpha_le_2, n_plus_closed, n_pp_closed,
    all_is, all_qks
)
from probe_target2 import gen_bipartite_gbar_ori, exact_lp_family

def weighted_king(adj, w):
    n = len(adj)
    return max(range(n), key=lambda v: (sum(w[u] for u in bits((1 << v) | adj[v], n)),
                                        bin(adj[v]).count("1"), v))

def test_bipartite_dual_tournaments():
    rng = random.Random(2026)
    tested = 0
    z12_is_qk = 0
    z12_cov_ok = 0
    z1_or_z2_or_z12_ok = 0
    fails = 0
    for trial in range(1000):
        n1 = rng.randint(2, 6)
        n2 = rng.randint(2, 6)
        n = n1 + n2
        adj = gen_bipartite_gbar_ori(n1, n2, rng.choice([0.5, 0.75, 0.9, 1.0]), rng)
        if not is_sc(adj):
            continue
        # Random sparse weight
        k_supp = rng.randint(3, min(6, n))
        supp = rng.sample(range(n), k_supp)
        vals = [rng.randint(1, 10) for _ in range(k_supp)]
        s = sum(vals)
        w = [Fraction(0)] * n
        for v, val in zip(supp, vals):
            w[v] = Fraction(val, s)

        # Build T1 (X->Y) and T2 (Y->X)
        T1 = list(adj)
        T2 = list(adj)
        for x in range(n1):
            for y in range(n1, n):
                if not ((adj[x] >> y) & 1) and not ((adj[y] >> x) & 1):
                    T1[x] |= (1 << y)
                    T2[y] |= (1 << x)
        z1 = weighted_king(T1, w)
        z2 = weighted_king(T2, w)
        qks = set(all_qks(adj))
        def cov(Q):
            return sum(w[v] for v in bits(n_plus_closed(adj, Q), n))

        tested += 1
        cands = []
        if (z1,) in qks: cands.append((z1,))
        if (z2,) in qks: cands.append((z2,))
        if z1 != z2 and not ((adj[z1] >> z2) & 1) and not ((adj[z2] >> z1) & 1):
            p = tuple(sorted((z1, z2)))
            if p in qks:
                z12_is_qk += 1
                cands.append(p)
                if cov(p) >= Fraction(1, 2):
                    z12_cov_ok += 1
        if cands and max(cov(Q) for Q in cands) >= Fraction(1, 2):
            z1_or_z2_or_z12_ok += 1
        else:
            fails += 1
            if fails <= 3:
                print(f"  Bipartite dual-T fail: n1={n1}, n2={n2}, z1={z1}, z2={z2}, cands={cands}, best_cov={[str(cov(Q)) for Q in cands]}")
    print(f"Bipartite dual-T: tested={tested}, z1_or_z2_or_z12_ok={z1_or_z2_or_z12_ok}, fails={fails}")

def test_d3_constructed():
    """
    Construct oriented SC Delta(Gbar)<=3 digraphs specifically with a non-QK IS-maximizer:
    u*=0, B={1,2,3} = C_3 = N_Gbar(0), S={4} with 0->4 and 4->{1,2,3}, plus remaining vertices 5..n-1.
    """
    rng = random.Random(777)
    non_qk = 0
    all_pi_qk_cnt = 0
    some_pi_not_qk = 0
    no_dom_m0_cnt = 0
    thm28_ok = 0
    thm28_fail = 0
    all_pi_max_lt_half = 0
    for trial in range(5000):
        n = rng.choice([7, 8, 9, 10])
        # Build Gbar with Delta <= 3 where N_Gbar(0) = {1,2,3}
        gbar = [0] * n
        deg = [0] * n
        for b in [1, 2, 3]:
            gbar[0] |= (1 << b)
            gbar[b] |= (1 << 0)
            deg[0] += 1
            deg[b] += 1
        # Add more Gbar edges among 1..n-1 keeping Delta<=3 and triangle-free
        # Note: {1,2,3} must be a C_3 in D, so NO Gbar edges inside {1,2,3}
        cand_e = [(i, j) for i in range(1, n) for j in range(i + 1, n) if not (i in (1,2,3) and j in (1,2,3))]
        rng.shuffle(cand_e)
        for u, v in cand_e:
            if deg[u] < 3 and deg[v] < 3 and (gbar[u] & gbar[v]) == 0 and rng.random() < 0.7:
                gbar[u] |= (1 << v)
                gbar[v] |= (1 << u)
                deg[u] += 1
                deg[v] += 1
        # Orient D: 1->2->3->1, 0->4, 4->{1,2,3} (if not in gbar)
        if (gbar[4] & 0b1110) != 0:
            continue
        adj = [0] * n
        adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
        adj[0] |= (1 << 4)
        adj[4] |= (1 << 1) | (1 << 2) | (1 << 3)
        # Remaining pairs
        for i in range(n):
            for j in range(i + 1, n):
                if ((gbar[i] >> j) & 1) or ((adj[i] >> j) & 1) or ((adj[j] >> i) & 1):
                    continue
                # Ensure 4 does not 2-cover 0: if 4->v, don't let v->0
                if rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        # Force no 2-path 4 -> v -> 0
        for v in range(5, n):
            if ((adj[4] >> v) & 1) and ((adj[v] >> 0) & 1):
                adj[v] &= ~(1 << 0)
                adj[0] |= (1 << v)
        if not is_sc(adj):
            continue
        assert is_oriented(adj) and alpha_le_2(adj)
        # Put weight mostly on B={1,2,3} and M^-
        w = [Fraction(0)] * n
        w[1] = w[2] = w[3] = Fraction(7, 31)
        rem_m = [v for v in range(5, n) if ((adj[v] >> 0) & 1) and not ((adj[4] >> v) & 1)]
        if rem_m:
            for m in rem_m:
                w[m] = Fraction(10, 31 * len(rem_m))
        else:
            w[1] = w[2] = w[3] = Fraction(1, 3)
        iss = all_is(adj)
        qks_set = set(all_qks(adj))
        best_cov = max(sum(w[v] for v in bits(n_plus_closed(adj, S), n)) for S in iss)
        max_iss = [S for S in iss if sum(w[v] for v in bits(n_plus_closed(adj, S), n)) == best_cov]
        if any(S in qks_set for S in max_iss):
            continue
        non_qk += 1
        S = max_iss[0]
        U = [v for v in range(n) if not ((n_pp_closed(adj, S) >> v) & 1)]
        if 0 not in U:
            continue
        B = [1, 2, 3]
        pi_qks = [tuple(sorted((0, b))) for b in B if tuple(sorted((0, b))) in qks_set]
        if len(pi_qks) == 3:
            all_pi_qk_cnt += 1
            avg_cov = sum(sum(w[v] for v in bits(n_plus_closed(adj, p), n)) for p in pi_qks) / 3
            max_cov = max(sum(w[v] for v in bits(n_plus_closed(adj, p), n)) for p in pi_qks)
            M = [v for v in range(n) if ((n_pp_closed(adj, S) >> v) & 1) and not ((n_plus_closed(adj, S) >> v) & 1)]
            M_minus = [v for v in M if (adj[v] >> 0) & 1]
            B_mask = 0b1110
            M0 = [m for m in M_minus if (adj[m] & B_mask) == 0]
            M0_mask = sum(1 << m for m in M0)
            has_dom = (len(M0) == 0) or any(((1 << m) | (adj[m] & M0_mask)) == M0_mask for m in M0)
            if not has_dom:
                no_dom_m0_cnt += 1
            else:
                if avg_cov >= Fraction(1, 2):
                    thm28_ok += 1
                else:
                    thm28_fail += 1
                    print("  THM 2.8 FAIL!", adj, w)
            if max_cov < Fraction(1, 2):
                all_pi_max_lt_half += 1
                if all_pi_max_lt_half <= 3:
                    print(f"  Delta<=3 ALL 3 KR pairs < 1/2! n={n}, max_cov={max_cov}, has_dom={has_dom}, M0={M0}, adj={adj}")
        else:
            some_pi_not_qk += 1

    print(f"Delta<=3 constructed: non_qk={non_qk}, all_pi_qk={all_pi_qk_cnt}, some_pi_not_qk={some_pi_not_qk}")
    print(f"  no_dom_M0={no_dom_m0_cnt}, thm28_ok={thm28_ok}, thm28_fail={thm28_fail}, all_3_KR_lt_half={all_pi_max_lt_half}")

test_bipartite_dual_tournaments()
test_d3_constructed()
