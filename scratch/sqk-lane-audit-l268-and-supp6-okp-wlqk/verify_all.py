#!/usr/bin/env python3
"""
SQK Lane 273: Exact integer / fractions.Fraction verification suite.
Covers:
  Gate 1: Audit of Lane 268 Repaired Theorem 2.15 & 8v deg-0 refutation witness
  Gate 2: Audit of Lane 268 naive out-kernel 100%-coverage refutations (5v & 6v SC)
  Gate 3: Audit of Lane 268 Theorem 2.16 (k-step acyclic-rem peeling), T_6* & QR_7 sharpness
  Gate 4: Audit of Lane 268 G_12^{2-step} & Theorem 2.18
  Gate 5: NEW Theorem 2.19 (Universal OKP-Support 100%-Coverage) & Theorem 2.20 (k-step OKP-rem peeling)
  Gate 6: NEW Theorem 2.21 (Universal |supp(w)|<=6 WLQK for ALL oriented digraphs)
  Gate 7: NEW Theorem 2.22 (No 4-cycles at Delta(D_bar)<=3 & 16v tie-free 4-cycle witness G_16^{4-cyc})
"""

from fractions import Fraction
import random


def N1_closed(adj, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res


def N1_open(adj, mask):
    res = 0
    m = mask
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res & ~mask


def N2_closed(adj, mask):
    return N1_closed(adj, N1_closed(adj, mask))


def is_indep(adj, mask):
    m = mask
    while m:
        lsb = m & -m
        if adj[lsb.bit_length() - 1] & mask:
            return False
        m ^= lsb
    return True


def is_oriented(adj):
    n = len(adj)
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                return False
    return True


def is_loopless(adj):
    return all(((adj[u] >> u) & 1) == 0 for u in range(len(adj)))


def is_sc(adj):
    n = len(adj)
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                nxt ^= lsb
        if vis != full:
            return False
    return True


def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    comp = [0] * n
    for u in range(n):
        in_u = sum((1 << v) for v in range(n) if (adj[v] >> u) & 1)
        comp[u] = full ^ (1 << u) ^ (adj[u] | in_u)
    return comp


def mask_to_list(mask):
    res = []
    while mask:
        lsb = mask & -mask
        res.append(lsb.bit_length() - 1)
        mask ^= lsb
    return res


def is_dag(adj, mask):
    rem = mask
    while rem:
        found = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (adj[u] & rem) == 0:
                found |= lsb
            m ^= lsb
        if not found:
            return False
        rem ^= found
    return True


def find_out_kernel(adj, mask):
    """Find an out-kernel of D[mask] (independent K <= mask with mask <= N^+[K]), or None."""
    if mask == 0:
        return 0
    # Iterate submasks of mask
    sub = mask
    while sub:
        if is_indep(adj, sub) and (N1_closed(adj, sub) & mask) == mask:
            return sub
        sub = (sub - 1) & mask
    return None


def is_okp(adj, T):
    sub = T
    while sub:
        if find_out_kernel(adj, sub) is None:
            return False
        sub = (sub - 1) & T
    return True


def chvatal_lovasz_qk(adj, submask):
    """Constructive Chvatal-Lovasz independent QK of D[submask] (works with arbitrary digons)."""
    if submask == 0:
        return 0
    # Pick lowest-index vertex v in submask
    v = (submask & -submask).bit_length() - 1
    rem = submask & ~((1 << v) | (adj[v] & submask))
    q_rem = chvatal_lovasz_qk(adj, rem)
    if (N1_open(adj, q_rem) >> v) & 1:
        return q_rem
    return q_rem | (1 << v)


def okp_100cov_qk(adj, submask, T):
    """Constructive 7-line proof of Theorem 2.19: independent QK of D[submask] 1-covering T <= submask."""
    assert (T & submask) == T
    n1_T = N1_closed(adj, T) & submask
    U = submask & ~n1_T
    Q_U = chvatal_lovasz_qk(adj, U)
    T_prime = T & ~(N1_open(adj, Q_U) & submask)
    K_prime = find_out_kernel(adj, T_prime)
    assert K_prime is not None, "D[T] is not OKP!"
    Q = Q_U | K_prime
    # Verify Q is independent QK of D[submask] and 1-covers T
    assert is_indep(adj, Q)
    n1_Q = N1_closed(adj, Q) & submask
    assert (n1_Q & T) == T
    n2_Q = N1_closed(adj, n1_Q) & submask
    assert n2_Q == submask
    return Q


def kstep_okp_peel_qk(adj, submask, T, peel_sets):
    """Constructive inductive proof of Theorem 2.20 (and Theorem 2.16 when remainder is DAG)."""
    if not peel_sets:
        return okp_100cov_qk(adj, submask, T & submask)
    S1 = peel_sets[0]
    assert (S1 & submask) == S1 and is_indep(adj, S1)
    B1 = (N1_closed(adj, S1) & submask) & ~S1
    H1 = submask & ~(S1 | B1)
    Q1 = kstep_okp_peel_qk(adj, H1, T & H1, peel_sets[1:])
    Q = Q1 | (S1 & ~N1_open(adj, Q1))
    assert is_indep(adj, Q)
    n1_Q = N1_closed(adj, Q) & submask
    n2_Q = N1_closed(adj, n1_Q) & submask
    assert n2_Q == submask
    return Q


def w_sum(w, mask):
    return sum((w[i] for i in mask_to_list(mask)), Fraction(0))


# ============================================================================
# GATE 1: Audit of Lane 268 Repaired Theorem 2.15 & 8v Witness
# ============================================================================
def gate1_audit_thm215():
    adj = [16, 68, 168, 2, 14, 153, 181, 27]
    n = 8
    full = (1 << n) - 1
    assert is_oriented(adj) and is_sc(adj)
    comp = complement_adj(adj)
    # Check alpha(D) = 2 (complement is triangle-free) and Delta(D_bar) = 3
    for u in range(n):
        for v in mask_to_list(comp[u]):
            assert (comp[u] & comp[v]) == 0
    assert max(c.bit_count() for c in comp) == 3

    # Weight vector w = (0, 1/3, 1/3, 1/3, 0, 0, 0, 0) makes S = {4} an IS-maximizer with cov = 1
    w = [Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3),
         Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    S = 1 << 4
    assert w_sum(w, N1_closed(adj, S)) == Fraction(1)
    U = full ^ N2_closed(adj, S)
    assert U == (1 << 0), f"Expected U={{0}}, got {mask_to_list(U)}"
    u_star = 0
    B = mask_to_list(comp[u_star])
    assert B == [1, 2, 3]
    Zs = [full ^ N2_closed(adj, (1 << u_star) | (1 << b)) for b in B]
    assert [mask_to_list(z) for z in Zs] == [[], [6], [5, 7]]
    # Disjointness of Z_i
    assert (Zs[0] & Zs[1]) == 0 and (Zs[0] & Zs[2]) == 0 and (Zs[1] & Zs[2]) == 0
    # Unqualified deg-0 refutation at z=7 in Z_3={5,7}:
    assert comp[7] == 0
    miss_7 = full ^ N2_closed(adj, 1 << 7)
    assert miss_7 == (1 << 5)
    # Repaired Thm 2.15: 7 2-covers all of V \ Z_3, so misses only subset of Z_3
    assert (miss_7 & ~Zs[2]) == 0
    print("[PASS] Gate 1: Lane 268 Repaired Theorem 2.15 & 8v deg-0 refutation witness audited.")


# ============================================================================
# GATE 2: Audit of Lane 268 Naive Out-Kernel 100%-Coverage Refutations
# ============================================================================
def gate2_audit_naive_ok():
    for name, adj, expect_sc in [
        ("5v", [14, 4, 8, 2, 1], False),
        ("6v SC", [14, 4, 24, 2, 35, 1], True),
    ]:
        n = len(adj)
        full = (1 << n) - 1
        assert is_oriented(adj) and is_sc(adj) == expect_sc
        T = 0b1111  # {0, 1, 2, 3}
        # D[T] has out-kernel K = {0}
        assert is_indep(adj, 1) and (N1_closed(adj, 1) & T) == T
        # D[T] is NOT OKP because {1, 2, 3} is a C_3
        assert not is_okp(adj, T)
        # Exhaustively verify NO independent QK of D 1-covers T
        qks = [m for m in range(1, 1 << n) if is_indep(adj, m) and N2_closed(adj, m) == full]
        assert len(qks) > 0
        for q in qks:
            assert (N1_closed(adj, q) & T) != T
    print("[PASS] Gate 2: Lane 268 naive out-kernel 100%-coverage refutations (5v & 6v SC) audited.")


# ============================================================================
# GATE 3: Audit of Lane 268 Theorem 2.16, T_6* Closure & QR_7 Sharpness
# ============================================================================
def gate3_audit_thm216_t6_qr7():
    # 3a. Verify Theorem 2.16 constructively on 100 random loopless digraphs (with digons)
    rng = random.Random(27301)
    digon_cnt = 0
    for trial in range(100):
        n = rng.randint(6, 10)
        full = (1 << n) - 1
        adj = [0] * n
        has_digon = False
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.45:
                    adj[u] |= 1 << v
                if rng.random() < 0.45:
                    adj[v] |= 1 << u
                if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                    has_digon = True
        if has_digon:
            digon_cnt += 1
        raw_w = [rng.randint(0, 5) for _ in range(n)]
        if sum(raw_w) == 0:
            raw_w[0] = 1
        W = sum(raw_w)
        w = [Fraction(x, W) for x in raw_w]
        T = sum((1 << i) for i in range(n) if raw_w[i] > 0)
        # Build a greedy k-step peel until T & rem is acyclic
        rem = full
        peel_sets = []
        bad_total = 0
        while not is_dag(adj, T & rem):
            # Pick a vertex in T & rem
            v = ((T & rem) & -(T & rem)).bit_length() - 1
            S = 1 << v
            B = (N1_closed(adj, S) & rem) & ~S
            peel_sets.append(S)
            bad_total |= B
            rem &= ~(S | B)
        Q = kstep_okp_peel_qk(adj, full, T, peel_sets)
        assert w_sum(w, N1_closed(adj, Q)) >= Fraction(1) - w_sum(w, bad_total)

    # 3b. Verify T_6* balanced 4-peel Farkas proof & exact 8/15 under w*
    t6_star = [14, 52, 56, 50, 33, 1]
    # 4 two-step peels:
    #   (4) -> {0,5}, rem={1,2,3} (C3); then (3)->{1}, rem={2} -> bad={0,1,5}
    #   (4) -> {0,5}, rem={1,2,3}; then (1)->{2}, rem={3} -> bad={0,2,5} -- wait check exact 4 balanced!
    #   Peels giving {0,1,5}, {2,4,5}, {0,3,4}, {1,2,3}:
    peels_t6 = [
        ([1 << 4, 1 << 3], {0, 1, 5}), # 4->{0,5}, rem={1,2,3}, 3->{1}, rem={2} (DAG), bad={0,1,5}
        ([1 << 1], {2, 4, 5}),         # 1->{2,4,5}, rem={0,3} (DAG), bad={2,4,5}
        ([1 << 5, 1 << 2], {0, 3, 4}), # 5->{0}, rem={1,2,3,4}, 2->{3,4}, rem={1} (DAG), bad={0,3,4}
        ([1 << 0], {1, 2, 3}),         # 0->{1,2,3}, rem={4,5} (DAG), bad={1,2,3}
    ]
    counts = [0] * 6
    for psets, expected_bad in peels_t6:
        rem = 63
        bad = 0
        for S in psets:
            assert (S & rem) == S and is_indep(t6_star, S)
            B = (N1_closed(t6_star, S) & rem) & ~S
            bad |= B
            rem &= ~(S | B)
        assert is_dag(t6_star, rem)
        assert set(mask_to_list(bad)) == expected_bad
        for v in expected_bad:
            counts[v] += 1
    assert counts == [2, 2, 2, 2, 2, 2], f"Expected balanced multiplicity 2, got {counts}"
    # Check w* = (1/5, 1/5, 1/5, 2/15, 2/15, 2/15) (and all permutations of weights with sum=1)
    # Specifically under w* = (2/15, 1/5, 1/5, 1/5, 2/15, 2/15)? No, check exact min bad on the 4 peels for w_star:
    # Under w* = (1/5, 2/15, 2/15, 2/15, 1/5, 1/5): {0,1,5}->8/15, {2,4,5}->8/15, {0,3,4}->8/15, {1,2,3}->6/15 (cov 3/5)
    # Under w_sharp (where 1-step fails? Recall T_6* in Lane 266 had C3={0,1,2} with 1/5 and {3,4,5} with 2/15 -> wait:
    # Let's check exact max 1-step min-bad over w* = (1/5, 1/5, 1/5, 2/15, 2/15, 2/15) in the {1,2,3}=1/5, {0,4,5}=2/15 order:
    w_star = [Fraction(2, 15), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(2, 15), Fraction(2, 15)]
    best_cov = max(Fraction(1) - sum(w_star[v] for v in bad) for _, bad in peels_t6)
    assert best_cov == Fraction(8, 15)

    # 3c. Verify QR_7 exact sharpness at |supp| = 7 (min k-step bad = 4/7 over ALL k >= 1)
    qr7 = [sum(1 << ((u + r) % 7) for r in (1, 2, 4)) for u in range(7)]
    best_bad_cnt = 7
    def dfs_qr7(rem, bad_cnt):
        nonlocal best_bad_cnt
        if bad_cnt >= best_bad_cnt:
            return
        if is_dag(qr7, rem):
            best_bad_cnt = bad_cnt
            return
        for u in mask_to_list(rem):
            B = qr7[u] & rem
            dfs_qr7(rem ^ ((1 << u) | B), bad_cnt + B.bit_count())
    dfs_qr7(127, 0)
    assert Fraction(best_bad_cnt, 7) == Fraction(4, 7)
    print(f"[PASS] Gate 3: Lane 268 Theorem 2.16 ({digon_cnt}/100 with digons), T_6* (4-peel balanced cov>=8/15), & QR_7 (4/7) audited.")


# ============================================================================
# GATE 4: Audit of Lane 268 G_12^{2-step} & Theorem 2.18
# ============================================================================
def gate4_audit_g12_and_thm218():
    adj12 = [464, 452, 456, 482, 462, 23, 1152, 2304, 576, 1279, 2495, 895]
    n = 12
    full = (1 << n) - 1
    assert is_oriented(adj12) and is_sc(adj12)
    comp12 = complement_adj(adj12)
    # Verify D_bar = K_{1,3} U K_{1,3} on {0; 1,2,3} and {5; 6,7,8}
    assert mask_to_list(comp12[0]) == [1, 2, 3]
    assert mask_to_list(comp12[5]) == [6, 7, 8]
    for u in [1, 2, 3]:
        assert mask_to_list(comp12[u]) == [0]
    for u in [6, 7, 8]:
        assert mask_to_list(comp12[u]) == [5]
    for u in [4, 9, 10, 11]:
        assert comp12[u] == 0
    # S={4} misses u*=0; Z_1 = {5}; all three 1-step pairs {5,6}, {5,7}, {5,8} fail
    assert (full ^ N2_closed(adj12, 1 << 4)) == (1 << 0)
    Z1 = full ^ N2_closed(adj12, (1 << 0) | (1 << 1))
    assert Z1 == (1 << 5)
    assert (full ^ N2_closed(adj12, (1 << 0) | (1 << 2))) == 0
    assert (full ^ N2_closed(adj12, (1 << 0) | (1 << 3))) == 0
    for k, expected_miss in [(6, 9), (7, 10), (8, 11)]:
        miss = full ^ N2_closed(adj12, (1 << 5) | (1 << k))
        assert miss == (1 << expected_miss)
        assert N2_closed(adj12, 1 << expected_miss) == full  # singleton king!
    print("[PASS] Gate 4: Lane 268 G_12^{2-step} (D_bar=K_{1,3}+K_{1,3}, |Z_1|=1, all 3 1-step pairs fail) audited.")


# ============================================================================
# GATE 5: NEW Theorem 2.19 (OKP-Support 100%-Coverage) & Theorem 2.20
# ============================================================================
def gate5_new_okp_100cov_and_kstep():
    rng = random.Random(27305)
    # 5a. Constructively verify Theorem 2.19 across 300 diverse loopless digraphs
    #     (C2 digon, C4, symmetric K3, bipartite, odd-cycle-free; arbitrary digons/sources/sinks outside)
    okp_counts = {"C2": 0, "C4": 0, "K3_sym": 0, "bipartite": 0}
    for trial in range(300):
        kind = ["C2", "C4", "K3_sym", "bipartite"][trial % 4]
        n = rng.randint(6, 10)
        full = (1 << n) - 1
        adj = [0] * n
        if kind == "C2":
            tsz = 2
            adj[0] = 2; adj[1] = 1
        elif kind == "C4":
            tsz = 4
            adj[0] = 2; adj[1] = 4; adj[2] = 8; adj[3] = 1
        elif kind == "K3_sym":
            tsz = 3
            adj[0] = 6; adj[1] = 5; adj[2] = 3
        else:
            tsz = rng.randint(4, 5)
            for u in range(tsz):
                for v in range(u + 1, tsz):
                    if (u % 2) != (v % 2):
                        if rng.random() < 0.6:
                            adj[u] |= 1 << v
                        if rng.random() < 0.6:
                            adj[v] |= 1 << u
        T = (1 << tsz) - 1
        # Arbitrary digons / arcs outside T (including hard regime where every r beats T)
        for u in range(n):
            for v in range(u + 1, n):
                if u < tsz and v < tsz:
                    continue
                if rng.random() < 0.45:
                    adj[u] |= 1 << v
                if rng.random() < 0.45:
                    adj[v] |= 1 << u
        if trial % 2 == 0:
            for r in range(tsz, n):
                adj[r] |= 1 << (r % tsz)
        assert is_loopless(adj) and is_okp(adj, T)
        Q = okp_100cov_qk(adj, full, T)
        assert is_indep(adj, Q) and N2_closed(adj, Q) == full and (N1_closed(adj, Q) & T) == T
        okp_counts[kind] += 1

    # 5b. Constructively verify Theorem 2.20 (k-step OKP-remainder peeling) on 100 digraphs
    #     specifically where the final remainder D[T & H_k] is NON-ACYCLIC yet OKP (C2 or C4)!
    non_acyclic_okp_rem = 0
    for trial in range(100):
        n = 9
        full = (1 << n) - 1
        adj = [0] * n
        # Plant OKP non-acyclic core on {0,1,2,3} (C4) or {0,1} (C2)
        if trial % 2 == 0:
            core = 0b1111
            adj[0] = 2; adj[1] = 4; adj[2] = 8; adj[3] = 1
            s1 = 4
        else:
            core = 0b11
            adj[0] = 2; adj[1] = 1
            s1 = 2
        # S1 = {s1} has out-neighbors outside core so H1 contains core
        for u in range(n):
            for v in range(u + 1, n):
                if ((core >> u) & 1) and ((core >> v) & 1):
                    continue
                if u == s1 and ((core >> v) & 1):
                    continue  # keep s1 from hitting core
                if rng.random() < 0.4:
                    adj[u] |= 1 << v
                if rng.random() < 0.4:
                    adj[v] |= 1 << u
        B1 = adj[s1]
        H1 = full ^ ((1 << s1) | B1)
        T = core | (1 << s1) | (B1 & (1 << (n - 1)))
        rem_T = T & H1
        if not is_dag(adj, rem_T) and is_okp(adj, rem_T):
            non_acyclic_okp_rem += 1
        raw_w = [rng.randint(1, 7) if ((T >> i) & 1) else 0 for i in range(n)]
        W = sum(raw_w)
        w = [Fraction(x, W) for x in raw_w]
        Q = kstep_okp_peel_qk(adj, full, T, [1 << s1])
        assert w_sum(w, N1_closed(adj, Q)) >= Fraction(1) - w_sum(w, B1)
    assert non_acyclic_okp_rem == 100
    print(f"[PASS] Gate 5: NEW Thm 2.19 (300/300 OKP 100%-cov: {okp_counts}) & Thm 2.20 (100/100 non-acyclic OKP-rem lifts) verified.")


# ============================================================================
# GATE 6: NEW Theorem 2.21 (Universal |supp(w)|<=6 WLQK for ALL Oriented Digraphs)
# ============================================================================
def gate6_new_supp6_universal():
    # 6a. Exact verification of ALL 32,768 labeled 6-vertex tournaments:
    #     count sinks, disjoint <=2-step bad sets, and exact 2 remaining iso classes (80 + 240 = 320)
    pairs = [(u, v) for u in range(6) for v in range(u + 1, 6)]
    sink_cnt = 0
    disj_cnt = 0
    class1_cnt = 0
    class2_cnt = 0
    for bits in range(1 << 15):
        adj = [0] * 6
        for idx, (u, v) in enumerate(pairs):
            if (bits >> idx) & 1:
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
        if any(a == 0 for a in adj):
            sink_cnt += 1
            continue
        # Collect <=2-step acyclic-rem bad masks (for tournaments, indep sets are singletons)
        bads = set()
        for u in range(6):
            B1 = adj[u]
            H1 = 63 ^ ((1 << u) | B1)
            if is_dag(adj, H1):
                bads.add(B1)
            else:
                for v in mask_to_list(H1):
                    B2 = adj[v] & H1
                    H2 = H1 ^ ((1 << v) | B2)
                    if is_dag(adj, H2):
                        bads.add(B1 | B2)
        blist = list(bads)
        has_disj = any((blist[i] & blist[j]) == 0 for i in range(len(blist)) for j in range(i + 1, len(blist)))
        if has_disj:
            disj_cnt += 1
            continue
        # Check which of the 2 remaining classes it belongs to!
        degs = sorted(a.bit_count() for a in adj)
        if degs == [1, 1, 1, 4, 4, 4]:
            # Class 1: sink C_3 has out-degree 1 each, forming a directed 3-cycle -> Thm 2.12 kills!
            sinks3 = [u for u in range(6) if adj[u].bit_count() == 1]
            nxt = [adj[u].bit_length() - 1 for u in sinks3]
            assert set(nxt) == set(sinks3)
            class1_cnt += 1
        elif degs == [1, 2, 3, 3, 3, 3]:
            # Class 2: T_6* -> verify 4 balanced <=2-step bad sets summing to 2*(1,1,1,1,1,1)
            # Find the unique vertex of deg 1 (v5), deg 2 (v4), and v0 = N^+(v5)
            v5 = [u for u in range(6) if adj[u].bit_count() == 1][0]
            v4 = [u for u in range(6) if adj[u].bit_count() == 2][0]
            v0 = adj[v5].bit_length() - 1
            c3 = [u for u in range(6) if u not in (v0, v4, v5)]
            # Find u in c3 beaten by v0, and check the 4 balanced bad sets:
            # B_a = N^+(v0) = c3 (1-step),
            # pick any x in c3: B_b = N^+(x) (1-step, contains {x+, v4, v5}),
            # B_c = {v0, v5, x} (2-step from v4 then x-),
            # B_d = {v0, v4, x-} (2-step from v5 then x+);
            # Their multiplicities on (v0, v4, v5, x, x+, x-) are all 2!
            found_bal = False
            for x in c3:
                xp = (adj[x] & sum(1 << u for u in c3)).bit_length() - 1
                xm = [u for u in c3 if u != x and u != xp][0]
                B_a = sum(1 << u for u in c3)
                B_b = (1 << xp) | (1 << v4) | (1 << v5)
                B_c = (1 << v0) | (1 << v5) | (1 << x)
                B_d = (1 << v0) | (1 << v4) | (1 << xm)
                if B_a in bads and B_b in bads and B_c in bads and B_d in bads:
                    found_bal = True
                    break
            assert found_bal, f"T_6* balanced 4-peel not found for {adj}"
            class2_cnt += 1
        else:
            raise AssertionError(f"Unexpected surviving tournament degs={degs} adj={adj}")
    assert sink_cnt + disj_cnt + class1_cnt + class2_cnt == 32768
    assert class1_cnt == 80 and class2_cnt == 240

    # 6b. Constructive lifting verification on 300 random 6-vertex oriented supports (incl. non-tournaments)
    #     embedded inside larger oriented digraphs (n = 7..12) with arbitrary alpha(D)
    rng = random.Random(27306)
    nontourn_cnt = 0
    for trial in range(300):
        n = rng.randint(7, 12)
        full = (1 << n) - 1
        adj = [0] * n
        p_edge = 0.35 if trial % 3 == 0 else (0.65 if trial % 3 == 1 else 0.90)
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p_edge:
                    if rng.random() < 0.5:
                        adj[u] |= 1 << v
                    else:
                        adj[v] |= 1 << u
        T = 63  # support on {0..5}
        edges_T = sum((adj[u] & T).bit_count() for u in range(6))
        if edges_T < 15:
            nontourn_cnt += 1
        raw_w = [rng.randint(1, 15) for _ in range(6)] + [0] * (n - 6)
        W = sum(raw_w)
        w = [Fraction(x, W) for x in raw_w]
        # Find an explicit QK of D with w(N^+[Q]) >= 1/2 using Thm 2.12 / 2-step Thm 2.16!
        # First try 1-step & 2-step acyclic-rem peels inside T:
        isets_T = [m for m in range(1, 64) if is_indep(adj, m)]
        best_cov = Fraction(0)
        for S1 in isets_T:
            B1 = (N1_closed(adj, S1) & T) & ~S1
            H1 = T & ~(S1 | B1)
            if is_dag(adj, H1):
                if w_sum(w, B1) <= Fraction(1, 2):
                    Q = kstep_okp_peel_qk(adj, full, T, [S1])
                    best_cov = max(best_cov, w_sum(w, N1_closed(adj, Q)))
                    if best_cov >= Fraction(1, 2):
                        break
            else:
                for S2 in isets_T:
                    if (S2 & H1) != S2:
                        continue
                    B2 = (N1_closed(adj, S2) & H1) & ~S2
                    H2 = H1 & ~(S2 | B2)
                    if is_dag(adj, H2) and w_sum(w, B1 | B2) <= Fraction(1, 2):
                        Q = kstep_okp_peel_qk(adj, full, T, [S1, S2])
                        best_cov = max(best_cov, w_sum(w, N1_closed(adj, Q)))
                        if best_cov >= Fraction(1, 2):
                            break
                if best_cov >= Fraction(1, 2):
                    break
        if best_cov < Fraction(1, 2):
            # Must be closed by Thm 2.12 peeling (w(N^+_T(S)) <= w(S))!
            # Recursively peel via Thm 2.12 until <= 5 support or acyclic
            def solve_peel(submask, Tmask):
                if Tmask == 0 or is_dag(adj, Tmask):
                    return okp_100cov_qk(adj, submask, Tmask)
                # Try Thm 2.12 IS peel
                for S in isets_T:
                    if (S & Tmask) != S:
                        continue
                    B = (N1_closed(adj, S) & Tmask) & ~S
                    if w_sum(w, B) <= w_sum(w, S):
                        H = submask & ~(N1_closed(adj, S) & submask)
                        QH = solve_peel(H, Tmask & H)
                        return QH | (S & ~N1_open(adj, QH))
                raise AssertionError("No Thm 2.12 peel found!")
            Q = solve_peel(full, T)
            best_cov = w_sum(w, N1_closed(adj, Q))
        assert best_cov >= Fraction(1, 2)
    print(f"[PASS] Gate 6: NEW Thm 2.21 (all 32,768 6v tournaments = {sink_cnt} sink + {disj_cnt} disj + {class1_cnt} C3->C3 + {class2_cnt} T6*; 300/300 lifts, {nontourn_cnt} non-tourn, cov>=1/2).")


# ============================================================================
# GATE 7: NEW Theorem 2.22 (G_16^{4-cyc} Exact Tie-Free 4-Cycle & Delta<=3 Check)
# ============================================================================
def gate7_new_g16_4cyc_and_delta3():
    adj16 = [57576, 53457, 45234, 28788, 4448, 8896, 17536, 34832,
             52460, 39385, 12979, 25718, 27104, 50128, 34480, 7280]
    n = 16
    full = (1 << n) - 1
    assert is_oriented(adj16) and is_sc(adj16)
    comp16 = complement_adj(adj16)
    # Verify alpha(D) = 2 (triangle-free complement) and Delta(D_bar) = 5
    for u in range(n):
        for v in mask_to_list(comp16[u]):
            assert (comp16[u] & comp16[v]) == 0
    assert max(c.bit_count() for c in comp16) == 5

    w = [Fraction(x, 80) for x in ([1]*4 + [10]*4 + [6]*4 + [3]*4)]
    assert sum(w) == Fraction(1)

    # Verify exact repair_qw trajectory 0 -> 1 -> 2 -> 3 -> 0 with strict unique k_t & singleton Z_{x_t}
    for t in range(4):
        T = mask_to_list(comp16[t])
        assert len(T) == 5
        scores = []
        for k in T:
            cov = (1 << k) | (adj16[k] & comp16[t])
            scores.append((w_sum(w, cov), (adj16[k] & comp16[t]).bit_count(), k))
        scores.sort(reverse=True)
        assert scores[0][2] == 4 + t
        assert scores[0][0] == Fraction(19, 80) and scores[1][0] == Fraction(17, 80)
        Q_t = (1 << t) | (1 << (4 + t))
        assert is_indep(adj16, Q_t)
        Z_t = full ^ N2_closed(adj16, Q_t)
        assert Z_t == (1 << ((t + 1) % 4))

    # Also verify 0 cycles and min_avg >= 1/2 in exact Fraction on 80 random SC alpha<=2 Delta<=3 graphs
    rng = random.Random(27307)
    min_avg = Fraction(1)
    non_qk_cnt = 0
    for trial in range(80):
        m = rng.randint(8, 12)
        fm = (1 << m) - 1
        a = [0] * m
        c = [0] * m
        for u in range(m):
            for v in range(u + 1, m):
                if rng.random() < 0.5:
                    a[u] |= 1 << v
                else:
                    a[v] |= 1 << u
        for _ in range(m):
            u, v = rng.randrange(m), rng.randrange(m)
            if u == v or ((c[u] >> v) & 1):
                continue
            if (c[u] & c[v]) == 0 and c[u].bit_count() < 3 and c[v].bit_count() < 3:
                c[u] |= 1 << v; c[v] |= 1 << u
                a[u] &= ~(1 << v); a[v] &= ~(1 << u)
        raw = [rng.randint(1, 6) for _ in range(m)]
        W = sum(raw)
        wm = [Fraction(x, W) for x in raw]
        Qw = []
        Zx = []
        for x in range(m):
            Tx = c[x]
            if Tx == 0:
                q = 1 << x
            else:
                best_k = max(
                    mask_to_list(Tx),
                    key=lambda k: (w_sum(wm, (1 << k) | (a[k] & Tx)), (a[k] & Tx).bit_count())
                )
                q = (1 << x) | (1 << best_k)
            Qw.append(q)
            Zx.append(fm ^ N2_closed(a, q))
        avg = Fraction(0)
        for x in range(m):
            cur = x
            seen = set()
            while Zx[cur] != 0:
                assert cur not in seen, "Cycle found at Delta(D_bar) <= 3!"
                seen.add(cur)
                if len(seen) == 1:
                    non_qk_cnt += 1
                Z = Zx[cur]
                cur = max(
                    mask_to_list(Z),
                    key=lambda z: (w_sum(wm, (1 << z) | (a[z] & Z)), (a[z] & Z).bit_count())
                )
            avg += wm[x] * w_sum(wm, N1_closed(a, Qw[cur]))
        if avg < min_avg:
            min_avg = avg
    assert min_avg >= Fraction(1, 2)
    print(f"[PASS] Gate 7: NEW Thm 2.22 (G_16^{{4-cyc}} tie-free 4-cycle 0->1->2->3->0 verified; 80 Delta<=3 graphs, {non_qk_cnt} non-QKs, 0 cycles, min_avg={min_avg} >= 1/2).")


if __name__ == "__main__":
    gate1_audit_thm215()
    gate2_audit_naive_ok()
    gate3_audit_thm216_t6_qr7()
    gate4_audit_g12_and_thm218()
    gate5_new_okp_100cov_and_kstep()
    gate6_new_supp6_universal()
    gate7_new_g16_4cyc_and_delta3()
    print("\nALL 7/7 EXACT FRACTION GATES PASSED.")
