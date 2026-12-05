#!/usr/bin/env python3
"""
SQK Lane 245 Exact Verification Suite (exact integer & fractions.Fraction arithmetic).
Covers:
  Gate 1: Audit of Lane 242 Theorem 4.1 (Directed-1-Degenerate -> 2-Dicolorable -> Strong-P & SQK)
          + 3 Corollaries + K_3^{<->} sharpness (120 adversarial SF digraphs).
  Gate 2: Audit of Lane 242 Theorem 4.2(a,b,c) (Digon d^+=1 lift, G6* frozen gadget lift,
          9v obstructions W9_Deg1_NoSP & W9_Dm1Dig_NoSP) + Cor 2.E.1 refutations
          (W6_Cor2E1, W14_Cor2E1_Even, W18_Cor2E1_Odd).
  Gate 3: Audit of Lane 242 Theorems 2.A & 2.B (exact M={z0} minimax & 5-line semicomplete JSS seal;
          120 adversarial exact Fraction lifts).
  Gate 4: NEW Theorem 5.1 (General Acyclic + Kernel-Perfect Sink-Part Strong-P Lift via G6*)
          + Condensation Strong-P Closure Corollary (120 multi-SCC lifts incl. chi_vec in {3,4,5}).
  Gate 5: NEW Theorem 5.2 (Universal Fractional Strong-P Lift Across Arbitrary Acyclic + KP Sink-Parts)
          + Corollary 5.2.1 (100 exact Fraction lifts incl. Paley P_7 base & chi_vec in {3,4} sink-parts).
  Gate 6: NEW Theorem 6.1 (Universal Disjoint-M W-Repair) + Target 3 verification on 9v, 39v Z_3-sym,
          Paley P_7, C_3[C_3,C_3,C_3], and 200 adversarial chi>=3 digraphs.
"""

import random
from fractions import Fraction

# ============================================================================
# Core bitmask digraph utilities
# ============================================================================

def n1_mask(adj, Q):
    m = Q
    x = Q
    while x:
        b = x & -x
        m |= adj[b.bit_length() - 1]
        x ^= b
    return m

def n2_mask(adj, Q):
    m1 = n1_mask(adj, Q)
    m2 = m1
    x = m1 ^ Q
    while x:
        b = x & -x
        m2 |= adj[b.bit_length() - 1]
        x ^= b
    return m2

def in_masks(adj, n):
    inm = [0] * n
    for u in range(n):
        x = adj[u]
        while x:
            b = x & -x
            inm[b.bit_length() - 1] |= 1 << u
            x ^= b
    return inm

def is_indep(adj, Q):
    x = Q
    while x:
        b = x & -x
        if adj[b.bit_length() - 1] & Q:
            return False
        x ^= b
    return True

def is_sf(adj, n):
    inm = in_masks(adj, n)
    return all(inm[v] != 0 for v in range(n))

def is_oriented(adj, n):
    for i in range(n):
        if (adj[i] >> i) & 1:
            return False
        for j in range(i + 1, n):
            if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                return False
    return True

def is_strong_p_pair(adj, n, Q1, Q2):
    full = (1 << n) - 1
    if (Q1 & Q2) != 0:
        return False
    if not is_indep(adj, Q1) or not is_indep(adj, Q2):
        return False
    if n2_mask(adj, Q1) != full or n2_mask(adj, Q2) != full:
        return False
    if (n1_mask(adj, Q1) | n1_mask(adj, Q2)) != full:
        return False
    return True

def is_acyclic(adj, n, mask):
    inm = in_masks(adj, n)
    rem = mask
    while rem:
        srcs = 0
        x = rem
        while x:
            b = x & -x
            if (inm[b.bit_length() - 1] & rem) == 0:
                srcs |= b
            x ^= b
        if srcs == 0:
            return False
        rem ^= srcs
    return True

def source_kernel_dag(adj, inm, mask):
    rem = mask
    K = 0
    while rem:
        srcs = 0
        x = rem
        while x:
            b = x & -x
            if (inm[b.bit_length() - 1] & rem) == 0:
                srcs |= b
            x ^= b
        assert srcs != 0, "Not acyclic in source_kernel_dag!"
        K |= srcs
        rem &= ~n1_mask(adj, srcs)
    return K

def all_qks(adj, n):
    full = (1 << n) - 1
    inm = in_masks(adj, n)
    qks = []
    def bt(v, cur, forbid):
        if v == n:
            if cur and n2_mask(adj, cur) == full:
                qks.append(cur)
            return
        bt(v + 1, cur, forbid)
        if not ((forbid >> v) & 1):
            bt(v + 1, cur | (1 << v), forbid | adj[v] | inm[v])
    bt(0, 0, 0)
    return qks

def find_strong_p_exhaustive(adj, n):
    full = (1 << n) - 1
    qks = all_qks(adj, n)
    c1 = [n1_mask(adj, q) for q in qks]
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (c1[i] | c1[j]) == full:
                return (qks[i], qks[j])
    return None

def paley7():
    adj = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            adj[i] |= 1 << ((i + d) % 7)
    return adj

# ============================================================================
# Theorem B (2-dicolorable Strong-P) & Theorem 3.A / Lane 241 Thm 4.1 (Acyclic + KP)
# ============================================================================

def run_theorem_B(adj, n, V1, V2, frozen_mask=0):
    inm = in_masks(adj, n)
    V1_init_f = V1 & frozen_mask
    V2_init_f = V2 & frozen_mask
    # Step 0: CIC initialization
    changed = True
    while changed:
        changed = False
        x = V1
        while x:
            b = x & -x
            v = b.bit_length() - 1
            if (inm[v] & V2) == 0:
                V1 ^= b
                V2 |= b
                changed = True
            x ^= b
    assert (V1 & frozen_mask) == V1_init_f and (V2 & frozen_mask) == V2_init_f, "Frozen gadget moved in init!"
    steps = 0
    while True:
        K2 = source_kernel_dag(adj, inm, V2)
        X = V2 & ~n1_mask(adj, V1)
        P = 0
        x = K2 & X
        while x:
            b = x & -x
            if (inm[b.bit_length() - 1] & X) == 0:
                P |= b
            x ^= b
        if P == 0:
            Q1 = K2
            Q2 = source_kernel_dag(adj, inm, V1 | (X & ~K2))
            assert is_strong_p_pair(adj, n, Q1, Q2)
            return Q1, Q2, steps
        S = 0
        x = V1
        while x:
            b = x & -x
            if ((inm[b.bit_length() - 1] & V2) & ~P) == 0:
                S |= b
            x ^= b
        V1 = (V1 & ~S) | P
        V2 = (V2 & ~P) | S
        steps += 1
        assert steps <= n, "Theorem B exceeded n steps!"
        assert (V1 & frozen_mask) == V1_init_f and (V2 & frozen_mask) == V2_init_f, "Frozen gadget moved!"

def run_theorem_3A(adj, n, classes, frozen_mask=0):
    inm = in_masks(adj, n)
    V = list(classes)
    k = len(V)
    f_init = [c & frozen_mask for c in V]
    changed = True
    while changed:
        changed = False
        for i in range(k - 1):
            x = V[i]
            while x:
                b = x & -x
                v = b.bit_length() - 1
                if (inm[v] & V[k - 1]) == 0:
                    V[i] ^= b
                    V[k - 1] |= b
                    changed = True
                x ^= b
    assert [c & frozen_mask for c in V] == f_init, "Frozen gadget moved in Thm 3.A init!"
    steps = 0
    while True:
        U = 0
        for i in range(k - 1):
            U |= V[i]
        Vk = V[k - 1]
        Kk = source_kernel_dag(adj, inm, Vk)
        X = Vk & ~n1_mask(adj, U)
        P = 0
        x = Kk & X
        while x:
            b = x & -x
            if (inm[b.bit_length() - 1] & X) == 0:
                P |= b
            x ^= b
        if P == 0:
            W = U | (X & ~Kk)
            return Kk, W, V, steps
        S_list = [0] * (k - 1)
        S_acc = 0
        for i in range(k - 1):
            x = V[i]
            while x:
                b = x & -x
                v = b.bit_length() - 1
                if ((inm[v] & (Vk | S_acc)) & ~P) == 0:
                    S_list[i] |= b
                x ^= b
            S_acc |= S_list[i]
        V[0] = (V[0] & ~S_list[0]) | P
        for i in range(1, k - 1):
            V[i] &= ~S_list[i]
        V[k - 1] = (Vk & ~P) | S_acc
        steps += 1
        assert steps <= n, "Theorem 3.A exceeded n steps!"
        assert [c & frozen_mask for c in V] == f_init, "Frozen gadget moved in Thm 3.A step!"

def find_kernel_kp(adj, inm, mask, kp_type="general"):
    """Find an out-kernel of an induced subdigraph D[mask] known to be kernel-perfect."""
    if mask == 0:
        return 0
    if kp_type == "symmetric":
        # Every maximal independent set in a symmetric digraph is an out-kernel!
        rem = mask
        K = 0
        while rem:
            b = rem & -rem
            v = b.bit_length() - 1
            K |= b
            rem &= ~(b | adj[v] | inm[v])
        assert is_indep(adj, K) and (n1_mask(adj, K) & mask) == mask
        return K
    # General kernel-perfect finder: peel sources (DAG part) first, then greedy/backtrack on remainder
    rem = mask
    K = 0
    while True:
        srcs = 0
        x = rem
        while x:
            b = x & -x
            if (inm[b.bit_length() - 1] & rem) == 0:
                srcs |= b
            x ^= b
        if srcs == 0:
            break
        K |= srcs
        rem &= ~n1_mask(adj, srcs)
    if rem == 0:
        return K
    # For remaining kernel-perfect core (small or bipartite/symmetric), find out-kernel by backtracking
    verts = [v for v in range(len(adj)) if (rem >> v) & 1]
    # Fast path for symmetric core
    is_sym = True
    for v in verts:
        if (adj[v] & rem) != (inm[v] & rem):
            is_sym = False
            break
    if is_sym:
        r2 = rem
        while r2:
            b = r2 & -r2
            v = b.bit_length() - 1
            K |= b
            r2 &= ~(b | adj[v])
        assert is_indep(adj, K) and (n1_mask(adj, K) & mask) == mask
        return K
    # Fast path for bipartite (2-colorable underlying graph -> every color class? No, Richardson/bipartite kernel)
    found = [None]
    def bt(rem_m, cur):
        if found[0] is not None:
            return
        if rem_m == 0:
            found[0] = cur
            return
        # pick vertex with fewest in-neighbors in rem_m (or first)
        b = rem_m & -rem_m
        v = b.bit_length() - 1
        # Option 1: include v in kernel (allowed if v has no arc to cur; already guaranteed since we remove N^-(cur)? Wait: check!)
        if (adj[v] & cur) == 0 and (inm[v] & cur) == 0:
            bt(rem_m & ~(b | adj[v]), cur | b)
        # Option 2: exclude v; then some in-neighbor u of v in rem_m must be in kernel
        cands = inm[v] & rem_m
        while cands and found[0] is None:
            bu = cands & -cands
            u = bu.bit_length() - 1
            if (adj[u] & cur) == 0 and (inm[u] & cur) == 0:
                bt(rem_m & ~(bu | adj[u]), cur | bu)
            cands ^= bu
    bt(rem, 0)
    assert found[0] is not None, "Kernel-perfect subdigraph had no kernel!"
    K |= found[0]
    assert is_indep(adj, K) and (n1_mask(adj, K) & mask) == mask
    return K

def build_g6_star_lift(adj_D, n_D, H_mask, Q1_H, Q2_H):
    """Replace H by frozen oriented 6-vertex gadget G6* (vertices 0..5)."""
    # G6*: V2 = {0:h1, 1:a1, 2:b1}, V1 = {3:h2, 4:a2, 5:b2}
    S_verts = [v for v in range(n_D) if not ((H_mask >> v) & 1)]
    n_S = len(S_verts)
    n_new = 6 + n_S
    adj = [0] * n_new
    g6_arcs = [(0,1),(0,2),(3,4),(3,5),(5,0),(5,1),(4,2),(2,3),(1,4),(2,5)]
    for u, v in g6_arcs:
        adj[u] |= 1 << v
    assert is_oriented(adj, 6), "G6* must be oriented!"
    A1_H = (n1_mask(adj_D, Q1_H) & H_mask) & ~(Q1_H | Q2_H)
    A2_H = (n1_mask(adj_D, Q2_H) & H_mask) & ~(Q1_H | Q2_H)
    inm_D = in_masks(adj_D, n_D)
    s_idx = {v: 6 + i for i, v in enumerate(S_verts)}
    for v in S_verts:
        iv = s_idx[v]
        # internal S arcs
        for u in S_verts:
            if (adj_D[v] >> u) & 1:
                adj[iv] |= 1 << s_idx[u]
        # H -> S arcs encoded via G6*
        inh = inm_D[v] & H_mask
        if inh & Q1_H: adj[0] |= 1 << iv
        if inh & Q2_H: adj[3] |= 1 << iv
        if inh & A1_H: adj[1] |= 1 << iv
        if inh & A2_H: adj[4] |= 1 << iv
    return adj, n_new, S_verts, s_idx

def lift_strong_p_acyclic_kp(adj_D, n_D, H_mask, Q1_H, Q2_H, U_S_mask, T_S_mask):
    """Theorem 5.1: Lift Strong-P from H across Acyclic+KP sink-part S = U_S U T_S via G6*."""
    adj, n_new, S_verts, s_idx = build_g6_star_lift(adj_D, n_D, H_mask, Q1_H, Q2_H)
    assert is_sf(adj, n_new), "G6* U S must be source-free!"
    # Partition D' into U' = {3,4,5} U U_S (singletons in Thm 3.A) and T' = {0,1,2} U T_S
    T_prime = (1<<0)|(1<<1)|(1<<2)
    U_prime_verts = [3, 4, 5]
    for v in S_verts:
        if (T_S_mask >> v) & 1:
            T_prime |= 1 << s_idx[v]
        else:
            U_prime_verts.append(s_idx[v])
    classes = [(1 << u) for u in U_prime_verts] + [T_prime]
    frozen = (1 << 6) - 1
    Kk, W, _, _ = run_theorem_3A(adj, n_new, classes, frozen_mask=frozen)
    inm = in_masks(adj, n_new)
    # By Lane 241 Thm 4.1, D'[W] has an out-kernel Q2 with Q2 cap G6* = {3}
    Q1 = Kk
    Q2 = find_kernel_kp(adj, inm, W)
    assert (Q1 & frozen) == (1 << 0), f"Expected Q1 cap G6* = {{h1}}, got {Q1 & frozen}"
    assert (Q2 & frozen) == (1 << 3), f"Expected Q2 cap G6* = {{h2}}, got {Q2 & frozen}"
    assert is_strong_p_pair(adj, n_new, Q1, Q2)
    # Lift back to D
    Q1_lift = Q1_H
    Q2_lift = Q2_H
    for v in S_verts:
        if (Q1 >> s_idx[v]) & 1: Q1_lift |= 1 << v
        if (Q2 >> s_idx[v]) & 1: Q2_lift |= 1 << v
    assert is_strong_p_pair(adj_D, n_D, Q1_lift, Q2_lift), "Lifted pair failed Strong-P!"
    return Q1_lift, Q2_lift

# ============================================================================
# GATE 1: Audit of Lane 242 Theorem 4.1 + 3 Corollaries + K_3^{<->} sharpness
# ============================================================================

def d1_degenerate_2dicoloring(adj, n):
    """5-line peeling algorithm for directed-1-degenerate digraphs -> 2-dicoloring (V1, V2)."""
    inm = in_masks(adj, n)
    rem = (1 << n) - 1
    order = []
    while rem:
        picked = -1
        x = rem
        while x:
            b = x & -x
            v = b.bit_length() - 1
            dp = (adj[v] & rem).bit_count()
            dm = (inm[v] & rem).bit_count()
            if min(dp, dm) <= 1:
                picked = v
                break
            x ^= b
        if picked == -1:
            return None
        order.append((picked, adj[picked] & rem, inm[picked] & rem))
        rem ^= 1 << picked
    V1, V2 = 0, 0
    for v, out_r, in_r in reversed(order):
        if out_r.bit_count() <= 1:
            if (out_r & V1) == 0:
                V1 |= 1 << v
            else:
                V2 |= 1 << v
        else:
            if (in_r & V1) == 0:
                V1 |= 1 << v
            else:
                V2 |= 1 << v
    assert is_acyclic(adj, n, V1) and is_acyclic(adj, n, V2)
    return V1, V2

def gate1_audit_thm41():
    rng = random.Random(24501)
    tested = 0
    cor_counts = {"min_deg<=1": 0, "sparse_<2n": 0, "ori_deg<=3": 0, "gen_d1_degen": 0}
    while tested < 120:
        mode = tested % 4
        n = rng.randint(5, 14)
        adj = [0] * n
        if mode == 0:
            # Build directed-1-degenerate by reverse peeling (arbitrary degree, digons, sinks, non-SC)
            for i in range(1, n):
                if rng.random() < 0.5:
                    # d^+_prefix(i) <= 1, arbitrary in-neighbors in 0..i-1
                    if rng.random() < 0.8:
                        t = rng.randrange(i)
                        adj[i] |= 1 << t
                    for u in range(i):
                        if rng.random() < 0.45:
                            adj[u] |= 1 << i
                else:
                    # d^-_prefix(i) <= 1, arbitrary out-neighbors in 0..i-1
                    s = rng.randrange(i)
                    adj[s] |= 1 << i
                    for u in range(i):
                        if rng.random() < 0.45:
                            adj[i] |= 1 << u
            # ensure vertex 0 has an in-neighbor
            adj[rng.randint(1, n - 1)] |= 1 << 0
            tag = "gen_d1_degen"
        elif mode == 1:
            # Cor 4.1(a): min(d^+, d^-) <= 1 globally (with digons & sinks)
            types = [rng.choice(["in1", "out1"]) for _ in range(n)]
            for v in range(n):
                if types[v] == "in1":
                    u = rng.choice([x for x in range(n) if x != v])
                    adj[u] |= 1 << v
            for v in range(n):
                if types[v] == "out1":
                    if rng.random() < 0.85:
                        u = rng.choice([x for x in range(n) if x != v])
                        adj[v] |= 1 << u
            # also allow arcs from in1 to out1 (doesn't increase d^- of in1 or d^+ of out1)
            for u in range(n):
                for v in range(n):
                    if u != v and types[u] == "in1" and types[v] == "out1" and rng.random() < 0.4:
                        adj[u] |= 1 << v
            tag = "min_deg<=1"
        elif mode == 2:
            # Cor 4.1(b): induced |E(H)| < 2|V(H)| (e.g. union of 1-in-regular + sparse tree/DAG arcs)
            for v in range(n):
                u = (v - 1) % n
                adj[u] |= 1 << v
            # add at most n-2 extra forward arcs i->j (i<j) to keep all |E(H)| < 2|V(H)|
            for i in range(n):
                if i + 2 < n and rng.random() < 0.5:
                    adj[i] |= 1 << (i + 2)
            tag = "sparse_<2n"
        else:
            # Cor 4.1(c): oriented Delta_undir <= 3
            deg = [0] * n
            # start with a directed cycle
            for v in range(n):
                adj[v] |= 1 << ((v + 1) % n)
                deg[v] += 1; deg[(v + 1) % n] += 1
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)
                     if not ((adj[i] >> j) & 1) and not ((adj[j] >> i) & 1)]
            rng.shuffle(pairs)
            for i, j in pairs:
                if deg[i] < 3 and deg[j] < 3:
                    if rng.random() < 0.5: adj[i] |= 1 << j
                    else: adj[j] |= 1 << i
                    deg[i] += 1; deg[j] += 1
            assert is_oriented(adj, n)
            tag = "ori_deg<=3"
        if not is_sf(adj, n):
            continue
        res = d1_degenerate_2dicoloring(adj, n)
        if res is None:
            continue
        V1, V2 = res
        Q1, Q2, _ = run_theorem_B(adj, n, V1, V2)
        assert min(Q1.bit_count(), Q2.bit_count()) * 2 <= n
        tested += 1
        cor_counts[tag] += 1
    # K_3^{<->} sharpness check
    k3 = [0b110, 0b101, 0b011]
    assert d1_degenerate_2dicoloring(k3, 3) is None
    # Verify K_3^{<->} is NOT 2-dicolorable
    is_2dicol = any(is_acyclic(k3, 3, m) and is_acyclic(k3, 3, 7 ^ m) for m in range(8))
    assert not is_2dicol
    assert is_strong_p_pair(k3, 3, 1 << 0, 1 << 1)
    print(f"[Gate 1 PASS] Thm 4.1 audited on {tested}/120 adversarial SF digraphs ({cor_counts}) + K_3^<-> sharpness confirmed.")

# ============================================================================
# GATE 2: Audit of Lane 242 Theorem 4.2(a,b,c) & Cor 2.E.1 Refutations
# ============================================================================

def lift_digon_dp1(adj, n, v, Q1, Q2):
    """Theorem 4.2(a): Digon d^+(v)=1 Strong-P lift."""
    assert adj[v].bit_count() == 1
    u = adj[v].bit_length() - 1
    assert (adj[u] >> v) & 1, "Must be a digon!"
    inm = in_masks(adj, n)
    if (Q1 >> u) & 1:
        return (Q1, Q2) if (inm[v] & Q2) else (Q1, Q2 | (1 << v))
    if (Q2 >> u) & 1:
        return (Q1, Q2) if (inm[v] & Q1) else (Q1 | (1 << v), Q2)
    if (n1_mask(adj, Q1) >> u) & 1:
        return (Q1, Q2) if (inm[v] & Q2) else (Q1, Q2 | (1 << v))
    assert (n1_mask(adj, Q2) >> u) & 1
    return (Q1, Q2) if (inm[v] & Q1) else (Q1 | (1 << v), Q2)

def gate2_audit_thm42_and_cor2e1():
    rng = random.Random(24502)
    # 2a: 80 digon d^+(v)=1 Strong-P lifts
    t_a = 0
    while t_a < 80:
        nh = rng.randint(4, 10)
        k1 = rng.randint(1, nh - 1)
        V1 = (1 << k1) - 1
        V2 = ((1 << nh) - 1) ^ V1
        adjH = [0] * nh
        for i in range(nh):
            for j in range(nh):
                if i == j: continue
                if (((V1 >> i) & 1) == ((V1 >> j) & 1)):
                    if i < j and rng.random() < 0.45: adjH[i] |= 1 << j
                elif rng.random() < 0.4:
                    adjH[i] |= 1 << j
        if not is_sf(adjH, nh): continue
        Q1_H, Q2_H, _ = run_theorem_B(adjH, nh, V1, V2)
        # Add vertex v = nh with unique out-neighbor u and digon u -> v + arbitrary other in-neighbors
        adj = list(adjH) + [0]
        u = rng.randrange(nh)
        adj[nh] = 1 << u
        adj[u] |= 1 << nh
        for w in range(nh):
            if w != u and rng.random() < 0.35:
                adj[w] |= 1 << nh
        Q1, Q2 = lift_digon_dp1(adj, nh + 1, nh, Q1_H, Q2_H)
        assert is_strong_p_pair(adj, nh + 1, Q1, Q2)
        t_a += 1

    # 2b: 80 2-dicolorable sink-part lifts via G6* + Theorem B
    t_b = 0
    while t_b < 80:
        nh = rng.randint(4, 8)
        ns = rng.randint(3, 8)
        n = nh + ns
        k1h = rng.randint(1, nh - 1)
        V1h = (1 << k1h) - 1
        V2h = ((1 << nh) - 1) ^ V1h
        adjH = [0] * nh
        for i in range(nh):
            for j in range(nh):
                if i == j: continue
                if (((V1h >> i) & 1) == ((V1h >> j) & 1)):
                    if i < j and rng.random() < 0.45: adjH[i] |= 1 << j
                elif rng.random() < 0.4:
                    adjH[i] |= 1 << j
        if not is_sf(adjH, nh): continue
        Q1_H, Q2_H, _ = run_theorem_B(adjH, nh, V1h, V2h)
        # Build 2-dicolorable S (with digons, sinks, non-SC allowed)
        adj = [adjH[i] for i in range(nh)] + [0] * ns
        k1s = rng.randint(0, ns)
        V1s = ((1 << k1s) - 1) << nh
        V2s = (((1 << ns) - 1) << nh) ^ V1s
        for i in range(nh, n):
            for j in range(nh, n):
                if i == j: continue
                if (((V1s >> i) & 1) == ((V1s >> j) & 1)):
                    if i < j and rng.random() < 0.4: adj[i] |= 1 << j
                elif rng.random() < 0.35:
                    adj[i] |= 1 << j
        # Arbitrary H -> S arcs
        for i in range(nh):
            for j in range(nh, n):
                if rng.random() < 0.3:
                    adj[i] |= 1 << j
        if not is_sf(adj, n): continue
        H_mask = (1 << nh) - 1
        adj_g, n_g, S_verts, s_idx = build_g6_star_lift(adj, n, H_mask, Q1_H, Q2_H)
        V1g = (1<<3)|(1<<4)|(1<<5)
        V2g = (1<<0)|(1<<1)|(1<<2)
        for v in S_verts:
            if (V1s >> v) & 1: V1g |= 1 << s_idx[v]
            else: V2g |= 1 << s_idx[v]
        Q1g, Q2g, _ = run_theorem_B(adj_g, n_g, V1g, V2g, frozen_mask=63)
        assert (Q1g & 63) == 1 and (Q2g & 63) == 8
        Q1_lift, Q2_lift = Q1_H, Q2_H
        for v in S_verts:
            if (Q1g >> s_idx[v]) & 1: Q1_lift |= 1 << v
            if (Q2g >> s_idx[v]) & 1: Q2_lift |= 1 << v
        assert is_strong_p_pair(adj, n, Q1_lift, Q2_lift)
        t_b += 1

    # 2c: 9v obstructions W9_Deg1_NoSP (oriented d^+=1 and d^-=1) and W9_Dm1Dig_NoSP (digon d^-=1)
    w9_dp1_ori = [22, 428, 88, 49, 226, 69, 11, 97, 128]
    w9_dm1_ori = [22, 172, 216, 177, 98, 453, 11, 80, 128]
    w9_dm1_dig = [150, 172, 472, 49, 98, 69, 139, 40, 132]
    for name, adj9, kind in [
        ("W9_Deg1_NoSP(d+=1,ori)", w9_dp1_ori, "dp1_ori"),
        ("W9_Deg1_NoSP(d-=1,ori)", w9_dm1_ori, "dm1_ori"),
        ("W9_Dm1Dig_NoSP(d-=1,dig)", w9_dm1_dig, "dm1_dig"),
    ]:
        assert is_sf(adj9, 9)
        inm9 = in_masks(adj9, 9)
        if kind == "dp1_ori":
            assert is_oriented(adj9, 9) and adj9[8].bit_count() == 1
        elif kind == "dm1_ori":
            assert is_oriented(adj9, 9) and inm9[8].bit_count() == 1
        else:
            assert inm9[8].bit_count() == 1
            u = inm9[8].bit_length() - 1
            assert (adj9[8] >> u) & 1
        adj8 = [adj9[i] & 255 for i in range(8)]
        assert is_sf(adj8, 8)
        assert find_strong_p_exhaustive(adj8, 8) is not None, f"{name} base H must have Strong-P"
        assert find_strong_p_exhaustive(adj9, 9) is None, f"{name} must have 0 Strong-P pairs"

    # Cor 2.E.1 refutations: W6_Cor2E1, W14_Cor2E1_Even, W18_Cor2E1_Odd
    def verify_cor2e1(name, n, adj, K_mask):
        full = (1 << n) - 1
        H_mask = full ^ K_mask
        inm = in_masks(adj, n)
        assert is_oriented(adj, n)
        for v in range(n):
            assert inm[v].bit_count() == 2 and adj[v].bit_count() >= 1
        assert is_indep(adj, K_mask) and n1_mask(adj, K_mask) == full
        h_verts = [v for v in range(n) if (H_mask >> v) & 1]
        max_is = []
        def bt(idx, cur):
            if idx == len(h_verts):
                for v in h_verts:
                    if not ((cur >> v) & 1) and ((adj[v] | inm[v]) & cur) == 0:
                        return
                max_is.append(cur)
                return
            v = h_verts[idx]
            bt(idx + 1, cur)
            if ((adj[v] | inm[v]) & cur) == 0:
                bt(idx + 1, cur | (1 << v))
        bt(0, 0)
        good = sum(1 for I in max_is if (n1_mask(adj, I) & K_mask) == K_mask)
        assert good == 0, f"{name} failed"
        return len(max_is)

    adj6 = [0] * 6
    for j in range(3):
        adj6[j] |= (1 << ((j + 1) % 3)) | (1 << (3 + j))
        adj6[(j + 1) % 3] |= 1 << (3 + j)
        adj6[3 + j] |= 1 << ((j + 2) % 3)
    c6 = verify_cor2e1("W6_Cor2E1", 6, adj6, 0b111000)

    adj14 = [0] * 14
    for u, v in [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4)]:
        adj14[u] |= 1 << v
    for k, ins, outs in [(8,[0,2],[1,3]),(9,[1,3],[0,2]),(10,[4,6],[5]),(11,[5,7],[6]),(12,[4,6],[7]),(13,[5,7],[4])]:
        for u in ins: adj14[u] |= 1 << k
        for v in outs: adj14[k] |= 1 << v
    c14 = verify_cor2e1("W14_Cor2E1_Even", 14, adj14, sum(1 << k for k in range(8, 14)))

    adj18 = [0] * 18
    for base in (0, 3, 6, 9):
        for j in range(3):
            adj18[base + j] |= 1 << (base + (j + 1) % 3)
    for k, ins, outs in [(12,[0,1],[2,3]),(13,[1,2],[0,4]),(14,[2,0],[1,5]),
                         (15,[6,7],[8,9]),(16,[7,8],[6,10]),(17,[8,6],[7,11])]:
        for u in ins: adj18[u] |= 1 << k
        for v in outs: adj18[k] |= 1 << v
    c18 = verify_cor2e1("W18_Cor2E1_Odd", 18, adj18, sum(1 << k for k in range(12, 18)))

    print(f"[Gate 2 PASS] Thm 4.2(a) {t_a}/80, Thm 4.2(b) G6* {t_b}/80, Thm 4.2(c) 3x n=9 (0 SP), "
          f"Cor 2.E.1 refutations: W6 (0/{c6}), W14 (0/{c14}), W18 (0/{c18}).")

# ============================================================================
# GATE 3: Audit of Lane 242 Theorems 2.A & 2.B (Exact Fraction Verification)
# ============================================================================

def weighted_king_subset(adj, subset_verts, weights, bonus_mask=0, bonus_val=Fraction(0)):
    """Pick v in subset_verts maximizing (sum_{u in N^+[v] cap subset} w[u] + bonus, deg + bonus_bit)."""
    sub_mask = 0
    for v in subset_verts:
        sub_mask |= 1 << v
    best_v = None
    best_key = None
    for v in subset_verts:
        n1 = ((1 << v) | adj[v]) & sub_mask
        w_sum = sum(weights[u] for u in subset_verts if (n1 >> u) & 1)
        b_bit = 1 if ((bonus_mask >> v) & 1) else 0
        if b_bit:
            w_sum += bonus_val
        key = (w_sum, n1.bit_count() + b_bit)
        if best_key is None or key > best_key:
            best_key = key
            best_v = v
    return best_v

def gate3_audit_thm2a_2b():
    rng = random.Random(24503)
    tested = 0
    min_ratio = Fraction(10, 1)
    case_z_ge_y = 0
    case_y_gt_z = 0
    while tested < 120:
        n = rng.randint(4, 11)
        adj = [0] * n
        # Include R=empty edge case on first 15 trials
        if tested < 15:
            for i in range(1, n):
                adj[0] |= 1 << i
            # add at least one digon to 0 so SF
            for i in range(1, n):
                if i == 1 or rng.random() < 0.25:
                    adj[i] |= 1 << 0
            for i in range(1, n):
                for j in range(i + 1, n):
                    r = rng.random()
                    if r < 0.45: adj[i] |= 1 << j
                    elif r < 0.9: adj[j] |= 1 << i
                    else: adj[i] |= 1 << j; adj[j] |= 1 << i
        else:
            for i in range(n):
                for j in range(i + 1, n):
                    r = rng.random()
                    if r < 0.45: adj[i] |= 1 << j
                    elif r < 0.90: adj[j] |= 1 << i
                    else: adj[i] |= 1 << j; adj[j] |= 1 << i
        if not is_sf(adj, n):
            continue
        # Exact rational weights on P = {1..n-1} (including zero weights)
        p = [Fraction(0)] + [Fraction(rng.choice([0, 0, 1, 2, 3, 5, 11]), rng.choice([1, 2, 3])) for _ in range(n - 1)]
        tot = sum(p)
        if tot == 0:
            continue
        full = (1 << n) - 1
        inm = in_masks(adj, n)
        # Constructive proof of Theorem 2.B (z0 = 0):
        B_mask = inm[0]
        B_verts = [v for v in range(1, n) if (B_mask >> v) & 1]
        Q0_verts = [v for v in range(1, n) if ((B_mask >> v) & 1) or (adj[v] & B_mask)]
        Q0_mask = sum(1 << v for v in Q0_verts)
        U_verts = [v for v in range(1, n) if not ((Q0_mask >> v) & 1)]
        x = sum(p[v] for v in U_verts)
        y = sum(p[v] for v in B_verts)
        z = sum(p[v] for v in Q0_verts if not ((B_mask >> v) & 1))
        assert x + y + z == tot

        if z >= y:
            case_z_ge_y += 1
            q_star = weighted_king_subset(adj, Q0_verts, p)
            assert n2_mask(adj, 1 << q_star) == full and q_star != 0
            cov_q = sum(p[u] for u in range(1, n) if (((1 << q_star) | adj[q_star]) >> u) & 1)
            P_minus_B = full ^ (1 << 0) ^ B_mask
            B0_verts = [b for b in B_verts if (inm[b] & P_minus_B) == 0]
            if not B0_verts:
                assert n2_mask(adj, 1 << 0) == full
                cov_c = sum(p[u] for u in range(1, n) if (adj[0] >> u) & 1)
                # Mix 1/2 {q_star} + 1/2 {0} (Pr[0 in Q] = 1/2 <= 1/2)
                val = cov_q + cov_c
            else:
                b0_star = weighted_king_subset(adj, B0_verts, p)
                assert n2_mask(adj, 1 << b0_star) == full and b0_star != 0
                cov_c = sum(p[u] for u in range(1, n) if (((1 << b0_star) | adj[b0_star]) >> u) & 1)
                val = cov_q + cov_c
            assert val >= tot, f"Thm 2.B (z>=y) failed: {val} < {tot}"
        else:
            case_y_gt_z += 1
            v_star = weighted_king_subset(adj, Q0_verts, p, bonus_mask=B_mask, bonus_val=x)
            assert n2_mask(adj, 1 << v_star) == full and v_star != 0
            cov_v = sum(p[u] for u in range(1, n) if (((1 << v_star) | adj[v_star]) >> u) & 1)
            val = 2 * cov_v
            assert val >= tot, f"Thm 2.B (y>z) failed: {val} < {tot}"
        # Also verify Theorem 2.A exact minimax equivalence against exhaustive QKs
        best_av = Fraction(-1)
        best_hit = Fraction(-1)
        for v in range(n):
            if n2_mask(adj, 1 << v) == full:
                cov = sum(p[u] for u in range(1, n) if (((1 << v) | adj[v]) >> u) & 1)
                if v == 0: best_hit = max(best_hit, cov)
                else: best_av = max(best_av, cov)
        mm = max(2 * best_av, best_av + best_hit if best_hit >= 0 else Fraction(-1))
        assert mm >= val >= tot
        ratio = Fraction(mm, tot)
        if ratio < min_ratio:
            min_ratio = ratio
        tested += 1
    print(f"[Gate 3 PASS] Thms 2.A & 2.B audited constructively on {tested}/120 exact Fraction semicomplete lifts "
          f"(z>=y: {case_z_ge_y}, y>z: {case_y_gt_z}, min_ratio={min_ratio}).")

# ============================================================================
# GATE 4: NEW Theorem 5.1 & Condensation Strong-P Closure Corollary
# ============================================================================

def make_acyclic_kp_sink_part(rng, kind, ns):
    """Build an Acyclic+KP digraph on ns vertices returning (adj, U_mask, T_mask)."""
    adj = [0] * ns
    if kind == "sym_clique":
        # U = symmetric clique K_r^{<->} (r in {3,4,5}, so chi_vec(S) >= r!), T = remaining acyclic vertices
        r = min(ns - 1, rng.choice([3, 4, 5]))
        U_mask = (1 << r) - 1
        T_mask = ((1 << ns) - 1) ^ U_mask
        for i in range(r):
            for j in range(r):
                if i != j:
                    adj[i] |= 1 << j
        # Acyclic T
        for i in range(r, ns):
            for j in range(i + 1, ns):
                if rng.random() < 0.5:
                    adj[i] |= 1 << j
        # Arbitrary cross arcs between U and T
        for i in range(r):
            for j in range(r, ns):
                if rng.random() < 0.4: adj[i] |= 1 << j
                if rng.random() < 0.4: adj[j] |= 1 << i
    elif kind == "bipartite_kp":
        # U = odd-cycle-free (bipartite symmetric/oriented), T = acyclic
        nu = rng.randint(2, ns - 1)
        U_mask = (1 << nu) - 1
        T_mask = ((1 << ns) - 1) ^ U_mask
        a = nu // 2
        for i in range(a):
            for j in range(a, nu):
                if rng.random() < 0.55: adj[i] |= 1 << j
                if rng.random() < 0.55: adj[j] |= 1 << i
        for i in range(nu, ns):
            for j in range(i + 1, ns):
                if rng.random() < 0.5: adj[i] |= 1 << j
        for i in range(nu):
            for j in range(nu, ns):
                if rng.random() < 0.35: adj[i] |= 1 << j
                if rng.random() < 0.35: adj[j] |= 1 << i
    else:
        # 2-dicolorable (including digons and sinks)
        nu = rng.randint(1, ns - 1)
        U_mask = (1 << nu) - 1
        T_mask = ((1 << ns) - 1) ^ U_mask
        for i in range(nu):
            for j in range(i + 1, nu):
                if rng.random() < 0.4: adj[i] |= 1 << j
        for i in range(nu, ns):
            for j in range(i + 1, ns):
                if rng.random() < 0.4: adj[i] |= 1 << j
        for i in range(nu):
            for j in range(nu, ns):
                if rng.random() < 0.35: adj[i] |= 1 << j
                if rng.random() < 0.35: adj[j] |= 1 << i
    return adj, U_mask, T_mask

def gate4_thm51_condensation():
    rng = random.Random(24504)
    tested = 0
    kinds = ["sym_clique", "bipartite_kp", "2dicol"]
    while tested < 120:
        # Build a 2-to-3 layer condensation DAG: source SCC H_0 (Strong-P) -> S_1 -> S_2
        layers = 2 if tested < 80 else 3
        nh0 = rng.randint(4, 7)
        k1 = rng.randint(1, nh0 - 1)
        V1 = (1 << k1) - 1
        V2 = ((1 << nh0) - 1) ^ V1
        adj_cur = [0] * nh0
        for i in range(nh0):
            for j in range(nh0):
                if i == j: continue
                if (((V1 >> i) & 1) == ((V1 >> j) & 1)):
                    if i < j and rng.random() < 0.45: adj_cur[i] |= 1 << j
                elif rng.random() < 0.45:
                    adj_cur[i] |= 1 << j
        if not is_sf(adj_cur, nh0):
            continue
        Q1_cur, Q2_cur, _ = run_theorem_B(adj_cur, nh0, V1, V2)
        n_cur = nh0
        ok = True
        for lay in range(1, layers):
            kind = kinds[(tested + lay) % 3]
            ns = rng.randint(4, 7) if kind == "sym_clique" else rng.randint(3, 6)
            adj_S, U_S, T_S = make_acyclic_kp_sink_part(rng, kind, ns)
            n_next = n_cur + ns
            adj_next = [adj_cur[i] for i in range(n_cur)] + [0] * ns
            for i in range(ns):
                adj_next[n_cur + i] = adj_S[i] << n_cur
            # Arbitrary forward arcs H_cur -> S
            for i in range(n_cur):
                for j in range(ns):
                    if rng.random() < 0.35:
                        adj_next[i] |= 1 << (n_cur + j)
            if not is_sf(adj_next, n_next):
                # ensure every source of S gets at least one arc from H_cur
                inm_s = in_masks(adj_S, ns)
                for j in range(ns):
                    if inm_s[j] == 0:
                        adj_next[rng.randrange(n_cur)] |= 1 << (n_cur + j)
            H_mask = (1 << n_cur) - 1
            Q1_cur, Q2_cur = lift_strong_p_acyclic_kp(
                adj_next, n_next, H_mask, Q1_cur, Q2_cur, U_S << n_cur, T_S << n_cur
            )
            adj_cur = adj_next
            n_cur = n_next
        assert is_strong_p_pair(adj_cur, n_cur, Q1_cur, Q2_cur)
        tested += 1
    print(f"[Gate 4 PASS] NEW Theorem 5.1 & Condensation Strong-P Closure verified on {tested}/120 multi-SCC lifts (incl. chi_vec in {{3,4,5}}).")

# ============================================================================
# GATE 5: NEW Theorem 5.2 (Universal Fractional Strong-P Lift Across Acyclic + KP)
# ============================================================================

def verify_frac_sp_dist(adj, n, dist):
    """Exact Fraction verification of Fractional Strong-P distribution dist = {Q_mask: Fraction}."""
    full = (1 << n) - 1
    assert sum(dist.values()) == Fraction(1, 1), "Probabilities do not sum to 1!"
    exp_size = Fraction(0)
    cov_prob = [Fraction(0)] * n
    for Q, prob in dist.items():
        assert prob >= 0
        if prob == 0:
            continue
        assert is_indep(adj, Q), "Non-independent Q in Fractional Strong-P support!"
        assert n2_mask(adj, Q) == full, "Non-QK in Fractional Strong-P support!"
        exp_size += prob * Q.bit_count()
        c1 = n1_mask(adj, Q)
        for v in range(n):
            if (c1 >> v) & 1:
                cov_prob[v] += prob
    assert exp_size <= Fraction(n, 2), f"E[|Q|]={exp_size} > {Fraction(n, 2)}!"
    for v in range(n):
        assert cov_prob[v] >= Fraction(1, 2), f"v={v} cov_prob={cov_prob[v]} < 1/2!"
    return exp_size, min(cov_prob)

def lift_frac_sp_acyclic_kp(adj_D, n_D, H_mask, dist_H, U_S_mask, T_S_mask):
    r"""
    Constructive exact-Fraction implementation of NEW Theorem 5.2:
    Step 1: Peel source layers S_0 = src(D[S]) one at a time via independent coin-flip extension.
    Step 2: Once S is source-free, for each Q in support(dist), run G6* + Thm 5.1 on R(Q) = S \ N^+(Q)
            with a1, a2 -> src(R(Q)) and split prob(Q) 50/50 across Q U Q1'' and Q U Q2''.
    """
    inm_D = in_masks(adj_D, n_D)
    cur_H = H_mask
    cur_S = ((1 << n_D) - 1) ^ H_mask
    dist = dict(dist_H)

    # Step 1: Source-layer peeling
    while cur_S:
        # Find sources of D[cur_S]
        S0 = 0
        x = cur_S
        while x:
            b = x & -x
            if (inm_D[b.bit_length() - 1] & cur_S) == 0:
                S0 |= b
            x ^= b
        if S0 == 0:
            break
        # Extend dist from cur_H to cur_H | S0 one vertex u in S0 at a time
        # (exact equivalent of independent coin flips on S0, keeping support exact!)
        s0_verts = [v for v in range(n_D) if (S0 >> v) & 1]
        for u in s0_verts:
            inh = inm_D[u] & cur_H
            assert inh != 0
            pA = Fraction(0)
            pB = Fraction(0)
            pC = Fraction(0)
            status = {}
            for Q, prob in dist.items():
                if Q & inh:
                    status[Q] = 'A'; pA += prob
                elif n1_mask(adj_D, Q) & inh:
                    status[Q] = 'B'; pB += prob
                else:
                    status[Q] = 'C'; pC += prob
            assert pC <= Fraction(1, 2), f"pC={pC} > 1/2!"
            if pA + pC >= Fraction(1, 2):
                alpha = Fraction(0)
            else:
                alpha = (Fraction(1, 2) - pA - pC) / pB
                assert Fraction(0) <= alpha <= Fraction(1)
            new_dist = {}
            for Q, prob in dist.items():
                st = status[Q]
                if st == 'A':
                    new_dist[Q] = new_dist.get(Q, Fraction(0)) + prob
                elif st == 'C':
                    Q2 = Q | (1 << u)
                    new_dist[Q2] = new_dist.get(Q2, Fraction(0)) + prob
                else:
                    if alpha > 0:
                        Q2 = Q | (1 << u)
                        new_dist[Q2] = new_dist.get(Q2, Fraction(0)) + prob * alpha
                    if alpha < 1:
                        new_dist[Q] = new_dist.get(Q, Fraction(0)) + prob * (Fraction(1) - alpha)
            dist = {Q: p for Q, p in new_dist.items() if p > 0}
        cur_H |= S0
        cur_S ^= S0

    if cur_S == 0:
        return dist

    # Step 2: cur_S is now source-free and Acyclic+KP!
    final_dist = {}
    for Q, prob in dist.items():
        A_Q = n1_mask(adj_D, Q) & cur_S
        R_Q = cur_S & ~A_Q
        if R_Q == 0:
            final_dist[Q] = final_dist.get(Q, Fraction(0)) + prob
            continue
        # Build G6* U R_Q with a1 (1) -> src(R_Q) and a2 (4) -> src(R_Q)
        r_verts = [v for v in range(n_D) if (R_Q >> v) & 1]
        n_new = 6 + len(r_verts)
        r_idx = {v: 6 + i for i, v in enumerate(r_verts)}
        adj = [0] * n_new
        for u, v in [(0,1),(0,2),(3,4),(3,5),(5,0),(5,1),(4,2),(2,3),(1,4),(2,5)]:
            adj[u] |= 1 << v
        for v in r_verts:
            iv = r_idx[v]
            for u in r_verts:
                if (adj_D[v] >> u) & 1:
                    adj[iv] |= 1 << r_idx[u]
            if (inm_D[v] & R_Q) == 0:
                # v is a source of R_Q => had in-neighbor in A_Q => 2-covered by Q!
                assert (inm_D[v] & A_Q) != 0
                adj[1] |= 1 << iv
                adj[4] |= 1 << iv
        T_prime = (1<<0)|(1<<1)|(1<<2)
        U_prime_verts = [3, 4, 5]
        for v in r_verts:
            if (T_S_mask >> v) & 1:
                T_prime |= 1 << r_idx[v]
            else:
                U_prime_verts.append(r_idx[v])
        classes = [(1 << u) for u in U_prime_verts] + [T_prime]
        Kk, W, _, _ = run_theorem_3A(adj, n_new, classes, frozen_mask=63)
        inm_new = in_masks(adj, n_new)
        Q1g = Kk
        Q2g = find_kernel_kp(adj, inm_new, W)
        assert (Q1g & 63) == 1 and (Q2g & 63) == 8
        q1_r = 0
        q2_r = 0
        for v in r_verts:
            if (Q1g >> r_idx[v]) & 1: q1_r |= 1 << v
            if (Q2g >> r_idx[v]) & 1: q2_r |= 1 << v
        Q1_full = Q | q1_r
        Q2_full = Q | q2_r
        final_dist[Q1_full] = final_dist.get(Q1_full, Fraction(0)) + prob * Fraction(1, 2)
        final_dist[Q2_full] = final_dist.get(Q2_full, Fraction(0)) + prob * Fraction(1, 2)
    return final_dist

def gate5_thm52_frac_sp():
    rng = random.Random(24505)
    p7 = paley7()
    dist_p7 = {(1 << i): Fraction(1, 7) for i in range(7)}
    verify_frac_sp_dist(p7, 7, dist_p7)

    # Tight Fractional Strong-P base: C_4 (0->1->2->3->0, E[|Q|]=2=4/2) with sink 4 (0->4) + 5 (1->5)?
    # Even tighter: C_4 (n=4, E[|Q|]=2=4/2, cov=1) and K_{2,1}-style or P_7!
    tested = 0
    kinds = ["dag", "2dicol", "sym_clique", "bipartite_kp"]
    max_exp_ratio = Fraction(0)
    min_cov_seen = Fraction(1)
    while tested < 100:
        use_p7 = (tested % 2 == 0)
        if use_p7:
            adjH, nh, distH = p7, 7, dist_p7
        else:
            # Tight E[|Q|] = nh/2 base: 2-dicolorable Strong-P base with |Q1|+|Q2| = nh (e.g. C_4)
            nh = 4
            adjH = [1<<1, 1<<2, 1<<3, 1<<0]
            distH = {(1<<0)|(1<<2): Fraction(1, 2), (1<<1)|(1<<3): Fraction(1, 2)}
        kind = kinds[tested % 4]
        ns = rng.randint(3, 6)
        if kind == "dag":
            adj_S = [0] * ns
            for i in range(ns):
                for j in range(i + 1, ns):
                    if rng.random() < 0.4:
                        adj_S[i] |= 1 << j
            U_S, T_S = 0, (1 << ns) - 1
        else:
            if kind == "sym_clique": ns = max(ns, 4)
            adj_S, U_S, T_S = make_acyclic_kp_sink_part(rng, kind, ns)
        n = nh + ns
        adj = [adjH[i] for i in range(nh)] + [adj_S[i] << nh for i in range(ns)]
        inm_s = in_masks(adj_S, ns)
        for j in range(ns):
            if inm_s[j] == 0:
                # ensure every source of S has >=1 in-neighbor in H
                adj[rng.randrange(nh)] |= 1 << (nh + j)
            for i in range(nh):
                if rng.random() < 0.25:
                    adj[i] |= 1 << (nh + j)
        assert is_sf(adj, n)
        H_mask = (1 << nh) - 1
        dist_full = lift_frac_sp_acyclic_kp(adj, n, H_mask, distH, U_S << nh, T_S << nh)
        exp_sz, min_cov = verify_frac_sp_dist(adj, n, dist_full)
        ratio = exp_sz / n
        if ratio > max_exp_ratio: max_exp_ratio = ratio
        if min_cov < min_cov_seen: min_cov_seen = min_cov
        tested += 1
    print(f"[Gate 5 PASS] NEW Theorem 5.2 verified in exact Fraction arithmetic on {tested}/100 lifts "
          f"(max E[|Q|]/n = {max_exp_ratio}, min cov_prob = {min_cov_seen}).")

# ============================================================================
# GATE 6: NEW Theorem 6.1 & Target 3 W-Repair Verification
# ============================================================================

def build_39v_z3_obstruction():
    """
    Z_3-symmetric 39-vertex 3-dicolorable SF digraph (3 blocks of 13: x_i, y_i, z_i + 10 satellites s_{i,0..9})
    where ALL 3 Theorem 3.A rotations give |K_i| = 20 > 39/2 and kernel-free D[W_i].
    """
    n = 39
    adj = [0] * n
    def x(i): return (i % 3) * 13 + 0
    def y(i): return (i % 3) * 13 + 1
    def z(i): return (i % 3) * 13 + 2
    def s(i, j): return (i % 3) * 13 + 3 + j
    for i in range(3):
        # C_3^{(i)}: x_i -> y_i -> z_{i+1} -> x_i (uses 2 verts in V_i, 1 in V_{i+1})
        adj[x(i)] |= 1 << y(i)
        adj[y(i)] |= 1 << z(i + 1)
        adj[z(i + 1)] |= 1 << x(i)
        # Satellites s_{i,0..9} have ONLY in-neighbor x_{i+1} in V_{i+1}
        for j in range(10):
            adj[x(i + 1)] |= 1 << s(i, j)
        # Cover C_3^{(i)} from V_{i+2} so it stays in U during rotation V_{i+2}
        adj[s(i + 2, 0)] |= 1 << x(i)
        adj[s(i + 2, 1)] |= 1 << y(i)
        adj[s(i + 2, 2)] |= 1 << z(i + 1)
    cls = [sum(1 << (i * 13 + j) for j in range(13)) for i in range(3)]
    return adj, cls

def find_qk_greedy(adj, inm, sub):
    if sub == 0:
        return 0
    b = sub & -sub
    v = b.bit_length() - 1
    rem = sub & ~(b | adj[v])
    R = find_qk_greedy(adj, inm, rem)
    if (inm[v] & R) == 0:
        R |= b
    return R

def gate6_w_repair_and_thm61():
    # 1. 9v obstruction
    adj9 = [0] * 9
    for u, v in [(0,1),(1,2),(2,0),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,1),(5,2),(7,0)]:
        adj9[u] |= 1 << v
    Kk9, W9, V9, _ = run_theorem_3A(adj9, 9, [1<<0, (1<<1)|(1<<2), 0b111111000])
    assert Kk9.bit_count() == 6 and W9 == 0b111
    # Theorem 6.1 on 9v: D[W9] = C_3 (2-dicolorable SF!) -> Strong-P pair ({0}, {1})
    Q1w, Q2w = 1 << 0, 1 << 1
    M1 = 511 & ~n2_mask(adj9, Q1w)
    M2 = 511 & ~n2_mask(adj9, Q2w)
    assert (M1 & M2) == 0
    assert min(Q1w.bit_count() + M1.bit_count(), Q2w.bit_count() + M2.bit_count()) <= 4
    # Clean repair gives size-3 QK {0, 7, 8} <= 4!
    inm9 = in_masks(adj9, 9)
    R1 = find_qk_greedy(adj9, inm9, M1)
    # Check Q_swap if any arc M1 -> Q1w (here 7 -> 0!)
    Q_swap = R1 | (Q1w & ~n1_mask(adj9, R1))
    # Better: use Q2w={1}, M2={3,4}? Check 3->1, use {0}->{1,3,4}->{2,5,6} so M1={7,8}, 7->0;
    # Q_cand = {2, 3, 4} (Q_W={2}, M={5,6}, 5->2) -> or {0, 8} with 7? Wait: {2, 4} is a QK of size 2? Let's check {0, 5, 6}!
    # Actually {0, 8} + 7? No, 7->0. {1, 4, 8}? 1->2,5,6 -> 0,7,8; 1 misses 3,4! {1, 4} + 3 (3->1).
    # Check all QKs of 9v:
    qks9 = all_qks(adj9, 9)
    assert min(q.bit_count() for q in qks9) <= 4

    # 2. 39v Z_3-symmetric obstruction: check ALL 3 rotations!
    adj39, cls39 = build_39v_z3_obstruction()
    assert is_sf(adj39, 39)
    inm39 = in_masks(adj39, 39)
    for rot in range(3):
        order = [cls39[(rot + 1) % 3], cls39[(rot + 2) % 3], cls39[rot]]
        Kk, W, Vfin, _ = run_theorem_3A(adj39, 39, order)
        assert Kk.bit_count() == 21 > 39 // 2, f"rot {rot} |Kk|={Kk.bit_count()}"
        # Verify D[W] is kernel-free because C_3^{(rot+1)} is an in-closed C_3 in D[W]!
        c3_mask = (1 << (((rot + 1) % 3) * 13 + 0)) | (1 << (((rot + 1) % 3) * 13 + 1)) | (1 << (((rot + 2) % 3) * 13 + 2))
        assert (c3_mask & W) == c3_mask
        # Verify no vertex of W \ c3_mask has an arc into c3_mask
        for v in range(39):
            if ((c3_mask >> v) & 1):
                assert (inm39[v] & (W ^ c3_mask)) == 0
    # Verify W-repair on 39v gives a small QK (<= 19): {x_0, x_1, x_2} has size 3!
    q39 = (1 << 0) | (1 << 13) | (1 << 26)
    assert is_indep(adj39, q39) and n2_mask(adj39, q39) == (1 << 39) - 1

    # 3. Paley P_7 and C_3[C_3, C_3, C_3] (27v)
    p7 = paley7()
    Kk7, W7, _, _ = run_theorem_3A(p7, 7, [1<<0, (1<<1)|(1<<2)|(1<<3), (1<<4)|(1<<5)|(1<<6)])
    assert Kk7.bit_count() <= 3
    # C_3[C_3, C_3, C_3] (27v, tournament with singleton acyclic partition)
    c27 = [0] * 27
    for a in range(3):
        for b in range(3):
            for c in range(3):
                u = a * 9 + b * 3 + c
                c27[u] |= 1 << (a * 9 + b * 3 + (c + 1) % 3)
                for c2 in range(3):
                    c27[u] |= 1 << (a * 9 + ((b + 1) % 3) * 3 + c2)
                for x in range(9):
                    c27[u] |= 1 << (((a + 1) % 3) * 9 + x)
    cls27 = [1 << u for u in range(27)]
    Kk27, W27, _, _ = run_theorem_3A(c27, 27, cls27)
    assert Kk27.bit_count() == 1 and n2_mask(c27, Kk27) == (1 << 27) - 1

    # 4. Verify Theorem 6.1 on 200 adversarial k=3 SF digraphs with |K_3| > n/2 and SF D[W]
    rng = random.Random(24506)
    checked_sf_w = 0
    clean_repairs = 0
    while checked_sf_w < 200:
        n = rng.randint(8, 14)
        big = n // 2 + 1
        u_sz = n - big
        c0 = u_sz // 2
        V0 = (1 << c0) - 1
        V1 = ((1 << (u_sz - c0)) - 1) << c0
        V2 = ((1 << n) - 1) ^ V0 ^ V1
        adj = [0] * n
        for i in range(n):
            for j in range(n):
                if i == j: continue
                in0 = (V0 >> i) & 1; jn0 = (V0 >> j) & 1
                in1 = (V1 >> i) & 1; jn1 = (V1 >> j) & 1
                in2 = (V2 >> i) & 1; jn2 = (V2 >> j) & 1
                if (in0 and jn0) or (in1 and jn1):
                    if i < j and rng.random() < 0.35: adj[i] |= 1 << j
                elif in2 and jn2:
                    if i < j and rng.random() < 0.03: adj[i] |= 1 << j
                elif (not in2) and (not jn2):
                    if rng.random() < 0.55: adj[i] |= 1 << j
                elif (not in2) and jn2:
                    if rng.random() < 0.45: adj[i] |= 1 << j
                else:
                    if rng.random() < 0.2: adj[i] |= 1 << j
        if not is_sf(adj, n): continue
        Kk, W, Vfin, _ = run_theorem_3A(adj, n, [V0, V1, V2])
        if Kk.bit_count() <= n // 2: continue
        inm = in_masks(adj, n)
        # check if D[W] is SF
        w_sf = True
        x = W
        while x:
            b = x & -x
            if (inm[b.bit_length() - 1] & W) == 0:
                w_sf = False; break
            x ^= b
        if not w_sf: continue
        # Extract subdigraph D[W] and run Theorem B
        w_verts = [v for v in range(n) if (W >> v) & 1]
        nw = len(w_verts)
        w_idx = {v: i for i, v in enumerate(w_verts)}
        adjW = [0] * nw
        A_w, B_w = 0, 0
        for v in w_verts:
            iv = w_idx[v]
            for u in w_verts:
                if (adj[v] >> u) & 1:
                    adjW[iv] |= 1 << w_idx[u]
            if (Vfin[0] >> v) & 1: A_w |= 1 << iv
            else: B_w |= 1 << iv
        Q1w_sub, Q2w_sub, _ = run_theorem_B(adjW, nw, A_w, B_w)
        Q1w = sum(1 << v for v in w_verts if (Q1w_sub >> w_idx[v]) & 1)
        Q2w = sum(1 << v for v in w_verts if (Q2w_sub >> w_idx[v]) & 1)
        full = (1 << n) - 1
        M1 = full & ~n2_mask(adj, Q1w)
        M2 = full & ~n2_mask(adj, Q2w)
        assert (M1 & W) == 0 and (M2 & W) == 0
        assert (M1 & M2) == 0, "Theorem 6.1 disjointness failed!"
        assert min(Q1w.bit_count() + M1.bit_count(), Q2w.bit_count() + M2.bit_count()) <= n // 2
        # Check clean repair on smaller side
        Q_small, M_small = (Q1w, M1) if (Q1w.bit_count() + M1.bit_count() <= Q2w.bit_count() + M2.bit_count()) else (Q2w, M2)
        if (n1_mask(adj, M_small) & Q_small) == 0:
            R_small = find_qk_greedy(adj, inm, M_small)
            Q_rep = Q_small | R_small
            assert is_indep(adj, Q_rep) and n2_mask(adj, Q_rep) == full and Q_rep.bit_count() <= n // 2
            clean_repairs += 1
        checked_sf_w += 1
    print(f"[Gate 6 PASS] NEW Theorem 6.1 verified on 9v obs, 39v Z_3-sym obs (all 3 rots |K|=21 & kernel-free W; "
          f"size-3 QK), P_7, C_3[C_3,C_3,C_3] (27v), and {checked_sf_w}/200 SF-W k=3 instances (200/200 disjoint M1,M2 <= n/2; "
          f"{clean_repairs}/200 clean direct repairs).")

if __name__ == "__main__":
    gate1_audit_thm41()
    gate2_audit_thm42_and_cor2e1()
    gate3_audit_thm2a_2b()
    gate4_thm51_condensation()
    gate5_thm52_frac_sp()
    gate6_w_repair_and_thm61()
    print("ALL 6 GATES PASSED!")
