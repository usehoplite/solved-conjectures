#!/usr/bin/env python3
"""
Exact-arithmetic (Fraction & integer) verification suite for:
  - Target 1A: Sharp refutation of Direct-2Step-1 U CL1 (and Direct-2Step-1 U IS-CL1)
               for Plain WLQK >= 1/2 on D35 = T32[12 <- C_4] (n=35, oriented, sf, SC, alpha=2),
               plus the independent-pair contrast T32[12 <- {12a, 12b}] (n=33).
  - Target 2:  Sharp refutation of Direct-2Step-U U A5-pruned (with FULL D-pruning over
               ALL independent sets S <= U) for Full FSQK <= 1/2 on D68 = (T32[12 <- C_4])^+
               (|U|=35, |Q0|=33, |V|=68, oriented, sf, alpha(U)=2, w > 0 on Q0).
  - Target 1B: Unconditional alpha(D) <= 2 Plain WLQK theorems (Phi-Bound, In-King Completion,
               Source/Weak-Source Corollary) + Canonical S_u verification (exhaustive n=4 alpha<=2,
               D35, and 500 random alpha<=2 digraphs incl. digons & sources).
"""
from fractions import Fraction
import random
from exact_lp import solve_minimax_lp

def in_mask(adj, u):
    m = 0
    for v, a in enumerate(adj):
        if (a >> u) & 1:
            m |= (1 << v)
    return m

def np_set(adj, S_mask):
    res = S_mask
    tmp = S_mask
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        res |= adj[u]
        tmp ^= lsb
    return res

def npp_mask(adj, u):
    out1 = adj[u]
    res = (1 << u) | out1
    tmp = out1
    while tmp:
        lsb = tmp & -tmp
        v = lsb.bit_length() - 1
        res |= adj[v]
        tmp ^= lsb
    return res

def npp_set_in_sub(adj, S_mask, sub_mask):
    reach = S_mask & sub_mask
    tmp = reach
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        out1 = adj[u] & sub_mask
        reach |= out1
        t2 = out1
        while t2:
            l2 = t2 & -t2
            v = l2.bit_length() - 1
            reach |= (adj[v] & sub_mask)
            t2 ^= l2
        tmp ^= lsb
    return reach & sub_mask

def all_indep_sets_alpha2(adj, mask):
    n = len(adj)
    verts = [v for v in range(n) if (mask >> v) & 1]
    res = []
    for i, u in enumerate(verts):
        res.append(1 << u)
        for v in verts[i + 1:]:
            if not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                res.append((1 << u) | (1 << v))
    return res

def all_qks_in_sub_alpha2(adj, sub_mask):
    if sub_mask == 0:
        return [0]
    return [S for S in all_indep_sets_alpha2(adj, sub_mask)
            if npp_set_in_sub(adj, S, sub_mask) == sub_mask]

def is_alpha_le_2(adj):
    n = len(adj)
    all_m = (1 << n) - 1
    non = [0] * n
    for u in range(n):
        non[u] = all_m & ~((1 << u) | adj[u] | in_mask(adj, u))
    for u in range(n):
        for v in range(u + 1, n):
            if ((non[u] >> v) & 1) and (non[u] & non[v]):
                return False
    return True

def is_strongly_connected(adj):
    n = len(adj)
    all_m = (1 << n) - 1
    def reach(a, start):
        vis = 1 << start
        q = [start]
        while q:
            u = q.pop()
            nb = a[u] & ~vis
            while nb:
                lsb = nb & -nb
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                nb ^= lsb
        return vis
    rev = [in_mask(adj, u) for u in range(n)]
    return reach(adj, 0) == all_m and reach(rev, 0) == all_m

def weight_of_mask(w, m):
    s = Fraction(0)
    tmp = m
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        s += w[u]
        tmp ^= lsb
    return s

def build_t32():
    adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
    blow = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]
    offsets = []
    cur = 0
    for b in blow:
        offsets.append(cur)
        cur += b
    n = cur
    adj = [0] * n
    for i in range(10):
        for j in range(10):
            if i == j:
                m = blow[i]
                if m > 1:
                    half = (m - 1) // 2
                    for a in range(m):
                        for d in range(1, half + 1):
                            b = (a + d) % m
                            adj[offsets[i] + a] |= (1 << (offsets[i] + b))
            elif (adj0[i] >> j) & 1:
                for a in range(blow[i]):
                    for b in range(blow[j]):
                        adj[offsets[i] + a] |= (1 << (offsets[j] + b))
    A_rows = []
    for i in range(10):
        if i == 4:
            continue
        row = []
        for j in range(10):
            if i == j:
                row.append(Fraction(blow[i] + 1, 2 * blow[i]))
            elif (adj0[i] >> j) & 1:
                row.append(Fraction(1))
            else:
                row.append(Fraction(0))
        A_rows.append(row)
    t_opt, w_blocks = solve_minimax_lp(A_rows)
    assert t_opt == Fraction(441, 884)
    w32 = [Fraction(0)] * n
    for i in range(10):
        for a in range(blow[i]):
            w32[offsets[i] + a] = w_blocks[i] / blow[i]
    assert sum(w32) == 1
    assert w32[12] == Fraction(63, 442)
    return n, adj, w32

def replace_vertex(adj_base, target, gadget_adj):
    n0 = len(adj_base)
    k = len(gadget_adj)
    g_verts = [target] + list(range(n0, n0 + k - 1))
    n = n0 + k - 1
    adj = [0] * n
    for u in range(n0):
        if u == target:
            continue
        for v in range(n0):
            if v == target:
                if (adj_base[u] >> target) & 1:
                    for x in g_verts:
                        adj[u] |= (1 << x)
            else:
                if (adj_base[u] >> v) & 1:
                    adj[u] |= (1 << v)
    for v in range(n0):
        if v != target and ((adj_base[target] >> v) & 1):
            for x in g_verts:
                adj[x] |= (1 << v)
    for i in range(k):
        for j in range(k):
            if (gadget_adj[i] >> j) & 1:
                adj[g_verts[i]] |= (1 << g_verts[j])
    return n, adj, g_verts

def verify_target_1a():
    n32, adj32, w32 = build_t32()

    # Contrast: T32[12 <- {12a, 12b}] (independent pair, n=33)
    n33, adj33, pair = replace_vertex(adj32, 12, [0, 0])
    assert is_alpha_le_2(adj33)
    w33 = w32[:] + [Fraction(0)]
    w33[pair[0]] = w32[12] / 2
    w33[pair[1]] = w32[12] / 2
    all33 = (1 << n33) - 1
    d2s1_33 = set()
    for u in range(n33):
        sub = all33 & ~npp_mask(adj33, u)
        iu = in_mask(adj33, u)
        for qp in all_qks_in_sub_alpha2(adj33, sub):
            if (qp & iu) == 0:
                d2s1_33.add(qp | (1 << u))
    best_d2s1_33 = max(weight_of_mask(w33, np_set(adj33, Q)) for Q in d2s1_33)
    assert ((1 << pair[0]) | (1 << pair[1])) in d2s1_33
    assert best_d2s1_33 == Fraction(149, 221)

    # Sharp refutation: D35 = T32[12 <- C_4] (n=35)
    c4_adj = [1 << 1, 1 << 2, 1 << 3, 1 << 0]
    n35, adj35, c4 = replace_vertex(adj32, 12, c4_adj)
    assert n35 == 35 and c4 == [12, 32, 33, 34]
    for u in range(n35):
        assert ((adj35[u] >> u) & 1) == 0
        assert adj35[u] != 0 and in_mask(adj35, u) != 0
        for v in range(u + 1, n35):
            assert not (((adj35[u] >> v) & 1) and ((adj35[v] >> u) & 1))
    assert is_strongly_connected(adj35)
    assert is_alpha_le_2(adj35)

    w35 = w32[:] + [Fraction(0), Fraction(0), Fraction(0)]
    for x in c4:
        w35[x] = w32[12] / 4
    assert sum(w35) == 1

    all35 = (1 << n35) - 1
    d2s1_35 = set()
    for u in range(n35):
        sub = all35 & ~npp_mask(adj35, u)
        iu = in_mask(adj35, u)
        for qp in all_qks_in_sub_alpha2(adj35, sub):
            if (qp & iu) == 0:
                d2s1_35.add(qp | (1 << u))

    cl1_35 = set()
    is_cl1_35 = set()
    for S in all_indep_sets_alpha2(adj35, all35):
        sub = all35 & ~np_set(adj35, S)
        for qp in all_qks_in_sub_alpha2(adj35, sub):
            out_qp = np_set(adj35, qp) & ~qp
            Q = qp | (S & ~out_qp)
            is_cl1_35.add(Q)
            if S.bit_count() == 1:
                cl1_35.add(Q)

    expected_31 = {1 << u for u in range(n32) if u != 12}
    assert d2s1_35 == expected_31
    assert cl1_35 == expected_31
    assert is_cl1_35 == expected_31

    val_union_35 = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in (d2s1_35 | is_cl1_35))
    assert val_union_35 == Fraction(441, 884) < Fraction(1, 2)

    # Strictly positive perturbation w35_pos > 0 on ALL 35 vertices
    eps = Fraction(1, 10000)
    raw_pos = [x + (eps if x == 0 else Fraction(0)) for x in w35]
    s_pos = sum(raw_pos)
    w35_pos = [x / s_pos for x in raw_pos]
    assert all(x > 0 for x in w35_pos) and sum(w35_pos) == 1
    val_union_pos = max(weight_of_mask(w35_pos, np_set(adj35, Q)) for Q in (d2s1_35 | is_cl1_35))
    assert val_union_pos < Fraction(1, 2)

    for true_Q in [(1 << 12) | (1 << 33), (1 << 32) | (1 << 34)]:
        assert npp_set_in_sub(adj35, true_Q, all35) == all35
        assert weight_of_mask(w35, np_set(adj35, true_Q)) == Fraction(149, 221) > Fraction(1, 2)

    print("[PASS 1A] Target 1A — Direct-2Step-1 U IS-CL1 SHARPLY REFUTED (exact Fraction):")
    print(f"   Contrast T32[12 <- {{12a,12b}}] (n=33, alpha=2): Direct-2Step-1 lifts {{12a,12b}} = {best_d2s1_33} > 1/2")
    print(f"   Refutation D35 = T32[12 <- C_4] (n=35, oriented, sf, SC, alpha=2):")
    print(f"     Direct-2Step-1 = CL1 = IS-CL1 = exact 31 singletons (T32 \\ {{12}})")
    print(f"     exact max coverage = {val_union_35} ({float(val_union_35):.6f}) < 1/2")
    print(f"     strictly positive w35_pos > 0: exact max coverage = {val_union_pos} ({float(val_union_pos):.6f}) < 1/2")
    print(f"     true QKs {{12,33}} and {{32,34}}: exact coverage = 149/221 ({float(Fraction(149,221)):.6f}) > 1/2")
    return n35, adj35, w35, c4

def verify_target_2(n35, adj35, w35):
    supp_u = [u for u in range(n35) if w35[u] > 0]
    assert len(supp_u) == 33
    q_idx = {u: n35 + i for i, u in enumerate(supp_u)}
    n68 = n35 + len(supp_u)
    adj68 = adj35[:] + [0] * len(supp_u)
    for u in supp_u:
        adj68[u] |= (1 << q_idx[u])

    for u in range(n68):
        assert ((adj68[u] >> u) & 1) == 0
        assert in_mask(adj68, u) != 0
        for v in range(u + 1, n68):
            assert not (((adj68[u] >> v) & 1) and ((adj68[v] >> u) & 1))

    w68 = [Fraction(0)] * n68
    for u in supp_u:
        w68[q_idx[u]] = w35[u]
        assert w68[q_idx[u]] > 0
    assert sum(w68) == 1

    all35 = (1 << n35) - 1
    all68 = (1 << n68) - 1
    Q0_mask = all68 ^ all35

    def all_qks_d68_sub(sub_mask):
        U_sub = sub_mask & all35
        Q_sub = sub_mask & Q0_mask
        res = []
        for FU in all_qks_in_sub_alpha2(adj35, U_sub):
            np_FU = np_set(adj35, FU) & U_sub
            FQ = 0
            tmp = Q_sub
            while tmp:
                lsb = tmp & -tmp
                q = lsb.bit_length() - 1
                u = supp_u[q - n35]
                if not ((np_FU >> u) & 1):
                    FQ |= (1 << q)
                tmp ^= lsb
            res.append(FU | FQ)
        return res

    def is_valid_qk_d68(F_mask):
        verts = [v for v in range(n68) if (F_mask >> v) & 1]
        for i, u in enumerate(verts):
            for v in verts[i + 1:]:
                if ((adj68[u] >> v) & 1) or ((adj68[v] >> u) & 1):
                    return False
        return npp_set_in_sub(adj68, F_mask, all68) == all68

    def d_prune_d68(F_mask):
        FU = F_mask & all35
        FQ = F_mask & Q0_mask
        fu_verts = [v for v in range(n35) if (FU >> v) & 1]
        pruned = []
        for mask_bits in range(1, 1 << len(fu_verts)):
            sub_fu = 0
            for i, v in enumerate(fu_verts):
                if (mask_bits >> i) & 1:
                    sub_fu |= (1 << v)
            if npp_set_in_sub(adj35, sub_fu, all35) == all35:
                np_fu = np_set(adj35, sub_fu)
                req_q = 0
                for u in supp_u:
                    if not ((np_fu >> u) & 1):
                        req_q |= (1 << q_idx[u])
                if (req_q & FQ) == req_q:
                    cand = sub_fu | req_q
                    assert is_valid_qk_d68(cand)
                    pruned.append(cand)
        return pruned

    d2su = set()
    d2su_p = set()
    for u in range(n35):
        sub = all68 & ~npp_mask(adj68, u)
        iu = in_mask(adj68, u)
        for qp in all_qks_d68_sub(sub):
            if (qp & iu) == 0:
                F = qp | (1 << u)
                assert is_valid_qk_d68(F)
                d2su.add(F)
                for fp in d_prune_d68(F):
                    d2su_p.add(fp)

    a5p = set()
    for S in all_indep_sets_alpha2(adj35, all35):
        sub = all68 & ~np_set(adj68, S)
        for qp in all_qks_d68_sub(sub):
            out_qp = np_set(adj68, qp) & ~qp
            F = qp | (S & ~out_qp)
            assert is_valid_qk_d68(F)
            for fp in d_prune_d68(F):
                a5p.add(fp)

    assert len(d2su) == 31 and len(d2su_p) == 31 and len(a5p) == 31
    assert d2su == d2su_p == a5p

    min_d2su = min(weight_of_mask(w68, Q & Q0_mask) for Q in d2su_p)
    min_a5p = min(weight_of_mask(w68, Q & Q0_mask) for Q in a5p)
    assert min_d2su == Fraction(443, 884) > Fraction(1, 2)
    assert min_a5p == Fraction(443, 884) > Fraction(1, 2)

    true_FU = (1 << 12) | (1 << 33)
    np_true = np_set(adj35, true_FU)
    req_q = 0
    for u in supp_u:
        if not ((np_true >> u) & 1):
            req_q |= (1 << q_idx[u])
    true_F = true_FU | req_q
    assert is_valid_qk_d68(true_F)
    true_val = weight_of_mask(w68, true_F & Q0_mask)
    assert true_val == Fraction(72, 221) < Fraction(1, 2)

    print("[PASS 2] Target 2 — Direct-2Step-U U A5-pruned (FULL D-pruning) SHARPLY REFUTED (exact Fraction):")
    print(f"   Refutation D68 = (T32[12 <- C_4])^+ (|U|=35, |Q0|=33, |V|=68, oriented, sf, alpha(U)=2, w>0 on Q0):")
    print(f"     Direct-2Step-U (unpruned & D-pruned): 31 QKs, exact min = {min_d2su} ({float(min_d2su):.6f}) > 1/2")
    print(f"     A5-pruned (ALL IS S<=U, FULL D-pruning): 31 QKs, exact min = {min_a5p} ({float(min_a5p):.6f}) > 1/2")
    print(f"     true QK {{12,33}} U req_Q: exact weight = {true_val} ({float(true_val):.6f}) < 1/2")

def canonical_su(adj, w, u):
    n = len(adj)
    all_m = (1 << n) - 1
    M = all_m & ~((1 << u) | adj[u] | in_mask(adj, u))
    phi = weight_of_mask(w, (1 << u) | adj[u]) + Fraction(1, 2) * weight_of_mask(w, M)
    if M == 0:
        return (1 << u), phi
    best_x = None
    best_key = (Fraction(-1), -1)
    tmp = M
    while tmp:
        lsb = tmp & -tmp
        x = lsb.bit_length() - 1
        cov_m = ((1 << x) | adj[x]) & M
        key = (weight_of_mask(w, cov_m), cov_m.bit_count())
        if key > best_key:
            best_key = key
            best_x = x
        tmp ^= lsb
    return (1 << u) | (1 << best_x), phi

def verify_target_1b(n35, adj35, w35):
    all35 = (1 << n35) - 1
    S12, phi12 = canonical_su(adj35, w35, 12)
    assert S12 == ((1 << 12) | (1 << 33))
    assert npp_set_in_sub(adj35, S12, all35) == all35
    assert weight_of_mask(w35, np_set(adj35, S12)) == Fraction(149, 221) >= phi12 >= Fraction(1, 2)

    n4_alpha2 = 0
    n4_in_king_checks = 0
    n4_source_checks = 0
    w4 = [Fraction(1, 4)] * 4
    all4 = (1 << 4) - 1
    pairs4 = [(i, j) for i in range(4) for j in range(4) if i != j]
    for bits in range(1 << 12):
        adj = [0] * 4
        for idx, (u, v) in enumerate(pairs4):
            if (bits >> idx) & 1:
                adj[u] |= (1 << v)
        if not is_alpha_le_2(adj):
            continue
        n4_alpha2 += 1
        avg_phi = sum(w4[u] * canonical_su(adj, w4, u)[1] for u in range(4))
        assert avg_phi >= Fraction(1, 2)
        found_canon = False
        for u in range(4):
            S, phi = canonical_su(adj, w4, u)
            cov = weight_of_mask(w4, np_set(adj, S))
            assert cov >= phi
            iu = in_mask(adj, u)
            if (iu & ~npp_mask(adj, u)) == 0:
                n4_in_king_checks += 1
                assert npp_set_in_sub(adj, S, all4) == all4
                if (iu & ~adj[u]) == 0:
                    n4_source_checks += 1
                    assert phi >= Fraction(1, 2) and cov >= Fraction(1, 2)
            if npp_set_in_sub(adj, S, all4) == all4 and cov >= Fraction(1, 2):
                found_canon = True
        assert found_canon

    rng = random.Random(20261204)
    rand_in_king = 0
    rand_weak_src = 0
    for trial in range(500):
        n = rng.choice([5, 6, 7, 8, 9])
        adj = [0] * n
        non = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        p_non = rng.uniform(0.05, 0.5)
        for i, j in pairs:
            if rng.random() < p_non and (non[i] & non[j]) == 0:
                non[i] |= (1 << j)
                non[j] |= (1 << i)
        p_digon = rng.choice([0.0, 0.0, 0.25])
        for i in range(n):
            for j in range(i + 1, n):
                if (non[i] >> j) & 1:
                    continue
                r = rng.random()
                if r < p_digon:
                    adj[i] |= (1 << j); adj[j] |= (1 << i)
                elif r < p_digon + (1 - p_digon) / 2:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        assert is_alpha_le_2(adj)
        raw = [rng.randint(0, 5) for _ in range(n)]
        if sum(raw) == 0:
            raw[0] = 1
        s = sum(raw)
        w = [Fraction(x, s) for x in raw]
        all_m = (1 << n) - 1
        avg_phi = sum(w[u] * canonical_su(adj, w, u)[1] for u in range(n))
        assert avg_phi >= Fraction(1, 2)
        found_canon = False
        for u in range(n):
            S, phi = canonical_su(adj, w, u)
            cov = weight_of_mask(w, np_set(adj, S))
            assert cov >= phi
            iu = in_mask(adj, u)
            if (iu & ~npp_mask(adj, u)) == 0:
                rand_in_king += 1
                assert npp_set_in_sub(adj, S, all_m) == all_m
                if (iu & ~adj[u]) == 0:
                    rand_weak_src += 1
                    assert phi >= Fraction(1, 2) and cov >= Fraction(1, 2)
            if npp_set_in_sub(adj, S, all_m) == all_m and cov >= Fraction(1, 2):
                found_canon = True
        assert found_canon

    print("[PASS 1B] Target 1B — alpha(D) <= 2 Unconditional Theorems & Canonical S_u (exact Fraction):")
    print(f"   D35 Canonical S_12 = {{12,33}}: valid QK, exact coverage = 149/221 >= Phi(12) = {phi12} >= 1/2")
    print(f"   Exhaustive n=4: all {n4_alpha2}/4096 alpha<=2 digraphs (incl. digons & sources) pass!")
    print(f"     In-King Completion verified on {n4_in_king_checks} vertices; Weak-Source Corollary on {n4_source_checks} vertices")
    print(f"   Random n=5..9 (500 alpha<=2 digraphs, digons/sources, rational w): 500/500 pass Canonical S_u!")
    print(f"     In-King Completion verified on {rand_in_king} vertices; Weak-Source Corollary on {rand_weak_src} vertices")

if __name__ == "__main__":
    n35, adj35, w35, c4 = verify_target_1a()
    verify_target_2(n35, adj35, w35)
    verify_target_1b(n35, adj35, w35)
    print("\nALL EXACT-ARITHMETIC VERIFICATION SUITES PASSED!")
