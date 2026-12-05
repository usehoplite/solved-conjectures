#!/usr/bin/env python3
"""
SQK Lane 248 Exact Verification Suite (exact integer & fractions.Fraction arithmetic).

Gates:
  1. Audit of Lane 246 Theorem 2.A (Iterated OKP-Absorption => Universal D2 & SQK) on 260 adversarial instances.
  2. Audit of Lane 246 Theorem 2.B (D14_sink: oriented, SF, Delta^-=3, Delta^+=4, (1,2)-dicol, 56 QKs, 0 D2, FSP).
  3. Audit of Lane 246 Lemma 3.B, Theorem 3.A (Delta^+/- <= 2 => Two-KP), & Theorem 3.C (n <= 6 => Two-KP; sharp at P7).
  4. NEW Theorem 2.C (Universal Sink-Deletion for Fractional Strong-P: 5-line exact Fraction lift, 110+ lifts).
  5. NEW Theorem 2.D (D15_SC: 15v oriented strongly connected (1,2)-dicolorable D2 refutation + FSP) & 520 (1,2)-dicol SF src(H)!=empty FSP checks.
  6. NEW Theorem 3.E (Universal Zero-Induction D2 for ALL n <= 8 SF digraphs via Thm 2.A), Cor 3.E.1 (n=9, delta^->=3 incl. C3[C3,C3,C3]), & NEW Theorem 3.F (Delta^+/- <= 3 => Three-KP).
"""

import random
from fractions import Fraction

# =============================================================================
# Core Exact Digraph Utilities (bitmask representation)
# =============================================================================

def build_in_adj(n, adj):
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lb
    return in_adj

def is_sf(n, adj, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    in_adj = build_in_adj(n, adj)
    m = mask
    while m:
        lb = m & -m
        v = lb.bit_length() - 1
        if (in_adj[v] & mask) == 0:
            return False
        m ^= lb
    return True

def is_sink_free(n, adj):
    return all(adj[u] != 0 for u in range(n))

def is_oriented(n, adj):
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                return False
    return True

def is_sc(n, adj):
    all_mask = (1 << n) - 1
    for start in range(n):
        vis = 1 << start
        stack = [start]
        while stack:
            u = stack.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                stack.append(v)
                nxt ^= lb
        if vis != all_mask:
            return False
    return True

def is_independent(n, adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return True

def is_acyclic(n, adj, mask):
    in_adj = build_in_adj(n, adj)
    rem = mask
    while rem:
        found = 0
        m = rem
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            if (in_adj[v] & rem) == 0:
                found |= lb
            m ^= lb
        if found == 0:
            return False
        rem ^= found
    return True

def closed_out_nbr(adj, mask):
    cov = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        cov |= adj[u]
        m ^= lb
    return cov

def is_qk(n, adj, q, domain=None):
    if domain is None:
        domain = (1 << n) - 1
    if (q & ~domain) != 0:
        return False
    if not is_independent(n, adj, q):
        return False
    n1 = closed_out_nbr(adj, q) & domain
    n2 = closed_out_nbr(adj, n1) & domain
    return n2 == domain

def find_out_kernel(n, adj, mask):
    """Return an out-kernel bitmask of D[mask], or None if none exists."""
    if mask == 0:
        return 0
    in_adj = build_in_adj(n, adj)
    vs = [v for v in range(n) if (mask >> v) & 1]
    k = len(vs)
    # Order by out-degree inside mask descending for speed
    vs.sort(key=lambda v: bin(adj[v] & mask).count('1'), reverse=True)

    def dfs(idx, cur, blocked, cov):
        if cov == mask:
            return cur
        if idx == k:
            return None
        # Quick feasibility check: can remaining unblocked vertices cover mask \ cov?
        v = vs[idx]
        if not ((blocked >> v) & 1):
            res = dfs(
                idx + 1,
                cur | (1 << v),
                blocked | adj[v] | in_adj[v] | (1 << v),
                cov | (1 << v) | (adj[v] & mask),
            )
            if res is not None:
                return res
        return dfs(idx + 1, cur, blocked, cov)

    return dfs(0, 0, 0, 0)

def is_okp(n, adj, mask):
    """Exact check that every induced subdigraph of D[mask] has an out-kernel."""
    in_adj = build_in_adj(n, adj)
    sub = mask
    while sub:
        if bin(sub).count('1') >= 3:
            # Only source-free subdigraphs can lack an out-kernel (by induction on |sub|)
            sf = True
            m = sub
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                if (in_adj[v] & sub) == 0:
                    sf = False
                    break
                m ^= lb
            if sf and find_out_kernel(n, adj, sub) is None:
                return False
        sub = (sub - 1) & mask
    return True

def all_qks(n, adj):
    in_adj = build_in_adj(n, adj)
    all_mask = (1 << n) - 1
    qks = []
    def dfs(idx, cur, blocked):
        if idx == n:
            n1 = closed_out_nbr(adj, cur)
            n2 = closed_out_nbr(adj, n1)
            if n2 == all_mask:
                qks.append(cur)
            return
        dfs(idx + 1, cur, blocked)
        if not ((blocked >> idx) & 1):
            dfs(idx + 1, cur | (1 << idx), blocked | adj[idx] | in_adj[idx] | (1 << idx))
    dfs(0, 0, 0)
    return qks

def make_P7():
    adj = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            adj[i] |= 1 << ((i + d) % 7)
    return adj

# =============================================================================
# Lane 243 Theorem 2.2 (Two-KP => Strong-P) & Lane 246 Theorem 2.A (Iterated OKP-Absorption)
# =============================================================================

def run_thm22_two_kp(n, adj, domain, U0, T0):
    """
    Run Lane 243 Theorem 2.2 on D[domain] given Two-KP partition (U0, T0).
    Returns (U_star, T_star, Q1, Q2) where Q1, Q2 is a Strong-P pair of D[domain]
    and T_star subset N+[Q1], U_star subset N+[Q2].
    """
    assert (U0 & T0) == 0 and (U0 | T0) == domain
    in_adj = build_in_adj(n, adj)

    # One-sided CIC initialization: move any u in U with N-(u) cap T == empty into T
    U, T = U0, T0
    while True:
        move = 0
        m = U
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if (in_adj[u] & T) == 0:
                move |= lb
            m ^= lb
        if move == 0:
            break
        U ^= move
        T |= move

    steps = 0
    max_steps = bin(domain).count('1') + 1
    while True:
        # X = {t in T : N-(t) cap U == empty}
        X = 0
        m = T
        while m:
            lb = m & -m
            t = lb.bit_length() - 1
            if (in_adj[t] & U) == 0:
                X |= lb
            m ^= lb
        K2 = find_out_kernel(n, adj, T)
        assert K2 is not None, "T lost OKP!"
        # src(D[X])
        src_X = 0
        m = X
        while m:
            lb = m & -m
            x = lb.bit_length() - 1
            if (in_adj[x] & X) == 0:
                src_X |= lb
            m ^= lb
        P = K2 & src_X
        if P == 0:
            # Terminal! Construct Strong-P pair (Q1, Q2)
            Q1 = K2
            Q2_dom = U | (X & ~K2)
            Q2 = find_out_kernel(n, adj, Q2_dom)
            assert Q2 is not None, "U | (X \\ K2) lost OKP!"
            assert (Q1 & Q2) == 0
            assert is_qk(n, adj, Q1, domain) and is_qk(n, adj, Q2, domain)
            assert ((closed_out_nbr(adj, Q1) | closed_out_nbr(adj, Q2)) & domain) == domain
            assert (T & ~(closed_out_nbr(adj, Q1))) == 0
            assert (U & ~(closed_out_nbr(adj, Q2))) == 0
            return U, T, Q1, Q2
        # One-shot Block-Swap: move P from T to U, then move S = {u in U : N-(u) cap (T\P) == empty} from U to T\P
        T_rem = T ^ P
        S = 0
        m = U
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if (in_adj[u] & T_rem) == 0:
                S |= lb
            m ^= lb
        U = (U ^ S) | P
        T = T_rem | S
        steps += 1
        assert steps <= max_steps, "Theorem 2.2 exceeded step bound!"

def run_thm2A(n, adj, I_mask, U0, T0, check_okp_each_step=False):
    """
    Run Lane 246 Theorem 2.A (Iterated OKP-Absorption).
    Returns (Q1, Q2, absorption_steps).
    """
    all_mask = (1 << n) - 1
    H = all_mask ^ I_mask
    assert (U0 & T0) == 0 and (U0 | T0) == H
    in_adj = build_in_adj(n, adj)
    R = I_mask
    U_cur, T_cur = U0, T0
    abs_steps = 0
    I_size = bin(I_mask).count('1')
    while True:
        U_star, T_star, Q1, Q2 = run_thm22_two_kp(n, adj, H, U_cur, T_cur)
        A = 0
        B = 0
        m = R
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            if (in_adj[v] & U_star) == 0:
                A |= lb
            if (in_adj[v] & T_star) == 0:
                B |= lb
            m ^= lb
        # Crucial invariant: A cap B == empty
        assert (A & B) == 0, "A_k cap B_k != empty!"
        if A == 0 and B == 0:
            # Both Q1 and Q2 are disjoint independent QKs of ALL of D!
            assert (Q1 & Q2) == 0
            assert is_qk(n, adj, Q1) and is_qk(n, adj, Q2)
            assert 2 * min(bin(Q1).count('1'), bin(Q2).count('1')) <= n
            assert abs_steps <= I_size
            return Q1, Q2, abs_steps
        U_cur = U_star | A
        T_cur = T_star | B
        H = H | A | B
        R = R ^ (A | B)
        abs_steps += 1
        assert is_sf(n, adj, H), "H_{k+1} not SF!"
        if check_okp_each_step:
            assert is_okp(n, adj, U_cur) and is_okp(n, adj, T_cur), "OKP lost!"

# =============================================================================
# Gate 1: Audit of Lane 246 Theorem 2.A (260 adversarial instances)
# =============================================================================

def gate1_audit_thm2A():
    rng = random.Random(202601)
    tested = 0
    multi_step = 0
    max_steps = 0
    # 5 adversarial families:
    # 0: Independent I + Two-KP H (with digons & sinks)
    # 1: Acyclic non-independent I + Two-KP H
    # 2: Symmetric (digon-rich) OKP I + Two-KP H
    # 3: Forced multi-step absorption (chain-like in-neighbors from U/T)
    # 4: Disconnected / non-SC with sinks in I and H
    for fam in range(5):
        count = 0
        attempts = 0
        while count < 52 and attempts < 500:
            attempts += 1
            n = rng.randint(8, 14)
            sz_I = rng.randint(2, min(6, n - 4))
            sz_H = n - sz_I
            sz_U = rng.randint(1, sz_H - 1)
            # Vertices: 0..sz_U-1 in U0, sz_U..sz_H-1 in T0, sz_H..n-1 in I
            adj = [0] * n
            # Build OKP U0 and OKP T0 (mix of acyclic and symmetric)
            for part in (range(0, sz_U), range(sz_U, sz_H)):
                part = list(part)
                if rng.random() < 0.4:
                    # symmetric (OKP)
                    for i in range(len(part)):
                        for j in range(i + 1, len(part)):
                            if rng.random() < 0.45:
                                adj[part[i]] |= 1 << part[j]
                                adj[part[j]] |= 1 << part[i]
                else:
                    # acyclic (OKP)
                    for i in range(len(part)):
                        for j in range(i + 1, len(part)):
                            if rng.random() < 0.5:
                                adj[part[i]] |= 1 << part[j]
            # Cross arcs between U0 and T0
            for u in range(0, sz_U):
                for t in range(sz_U, sz_H):
                    if rng.random() < 0.45:
                        adj[u] |= 1 << t
                    if rng.random() < 0.45:
                        adj[t] |= 1 << u
            # Ensure H is SF
            for v in range(sz_H):
                if all(not ((adj[u] >> v) & 1) for u in range(sz_H)):
                    u = rng.choice([x for x in range(sz_H) if x != v])
                    # preserve OKP inside U0/T0 by picking from other part if possible
                    if v < sz_U:
                        u = rng.randrange(sz_U, sz_H)
                    else:
                        u = rng.randrange(0, sz_U)
                    adj[u] |= 1 << v
            # Build OKP I according to family
            I_vs = list(range(sz_H, n))
            if fam == 0:
                pass  # independent I
            elif fam == 1:
                for i in range(len(I_vs)):
                    for j in range(i + 1, len(I_vs)):
                        if rng.random() < 0.6:
                            adj[I_vs[i]] |= 1 << I_vs[j]
            elif fam == 2:
                for i in range(len(I_vs)):
                    for j in range(i + 1, len(I_vs)):
                        if rng.random() < 0.6:
                            adj[I_vs[i]] |= 1 << I_vs[j]
                            adj[I_vs[j]] |= 1 << I_vs[i]
            elif fam == 3:
                # Force multi-step: v0 only gets in-arc from U0, v1 gets in-arc from U0 and v0, etc.
                for i in range(len(I_vs)):
                    for j in range(i + 1, len(I_vs)):
                        if rng.random() < 0.5:
                            adj[I_vs[i]] |= 1 << I_vs[j]
            elif fam == 4:
                # Disconnected / sinks: leave half of I as sinks
                for i in range(0, len(I_vs), 2):
                    if i + 1 < len(I_vs):
                        adj[I_vs[i]] |= 1 << I_vs[i + 1]

            # Connect H -> I (every v in I has at least one in-neighbor in H)
            for idx, v in enumerate(I_vs):
                if fam == 3:
                    if idx % 2 == 0:
                        adj[rng.randrange(0, sz_U)] |= 1 << v
                        # Feed back into H so absorbing v can trigger a pivot in H_1
                        adj[v] |= 1 << rng.randrange(0, sz_H)
                        adj[v] |= 1 << rng.randrange(0, sz_H)
                    else:
                        # In-neighbors in BOTH U0 and T0 initially
                        adj[rng.randrange(0, sz_U)] |= 1 << v
                        adj[rng.randrange(sz_U, sz_H)] |= 1 << v
                else:
                    adj[rng.randrange(0, sz_H)] |= 1 << v
                    for h in range(sz_H):
                        if rng.random() < 0.25:
                            adj[h] |= 1 << v
                # Optional arcs I -> H (none for sinks in fam 4)
                if fam != 4 or idx % 2 == 1:
                    for h in range(sz_H):
                        if rng.random() < 0.2:
                            adj[v] |= 1 << h

            I_mask = sum(1 << v for v in I_vs)
            U0 = sum(1 << v for v in range(0, sz_U))
            T0 = sum(1 << v for v in range(sz_U, sz_H))
            Q1, Q2, steps = run_thm2A(n, adj, I_mask, U0, T0, check_okp_each_step=(n <= 10))
            count += 1
            tested += 1
            if steps >= 2:
                multi_step += 1
            max_steps = max(max_steps, steps)

    assert tested == 260 and multi_step >= 1
    print(f"[Gate 1 PASS] Lane 246 Thm 2.A audited on {tested}/260 adversarial instances (multi-step={multi_step}, max_abs_steps={max_steps}).")

# =============================================================================
# Gate 2: Audit of Lane 246 Theorem 2.B (D14_sink)
# =============================================================================

def gate2_audit_d14_sink():
    n = 14
    adj = [0] * n
    for i in range(7):
        for d in (1, 2, 4):
            adj[i] |= 1 << ((i + d) % 7)
        adj[i] |= 1 << (i + 7)
    in_adj = build_in_adj(n, adj)
    assert is_oriented(n, adj) and is_sf(n, adj)
    delta_minus = max(bin(in_adj[v]).count('1') for v in range(n))
    delta_plus = max(bin(adj[v]).count('1') for v in range(n))
    assert delta_minus == 3 and delta_plus == 4

    # Explicit (1,2)-dicoloring: I={0,8..13}, U={1,2,3,7}, T={4,5,6}
    I = sum(1 << v for v in [0, 8, 9, 10, 11, 12, 13])
    U = sum(1 << v for v in [1, 2, 3, 7])
    T = sum(1 << v for v in [4, 5, 6])
    assert (I | U | T) == (1 << n) - 1 and (I & U) == 0 and (I & T) == 0 and (U & T) == 0
    assert is_independent(n, adj, I) and is_acyclic(n, adj, U) and is_acyclic(n, adj, T)

    qks = all_qks(n, adj)
    assert len(qks) == 56
    d2_pairs = sum(1 for i in range(len(qks)) for j in range(i + 1, len(qks)) if (qks[i] & qks[j]) == 0)
    assert d2_pairs == 0
    min_qk = min(bin(q).count('1') for q in qks)
    assert min_qk == 4 and 2 * min_qk <= n

    # Verify exact Fraction Fractional Strong-P (uniform over the 7 minimal QKs of size 4)
    min_qks = [q for q in qks if bin(q).count('1') == 4]
    assert len(min_qks) == 7
    exp_sz = sum(Fraction(bin(q).count('1'), 7) for q in min_qks)
    min_cov = min(sum(Fraction(1, 7) for q in min_qks if (closed_out_nbr(adj, q) >> v) & 1) for v in range(n))
    assert exp_sz == Fraction(4, 1) <= Fraction(n, 2)
    assert min_cov == Fraction(4, 7) >= Fraction(1, 2)
    print(f"[Gate 2 PASS] Lane 246 Thm 2.B (D14_sink): oriented, SF, Delta^-={delta_minus}, Delta^+={delta_plus}, (1,2)-dicol, 56 QKs, 0 D2 pairs, |Q_min|={min_qk}, FSP E={exp_sz}, min_cov={min_cov}.")

# =============================================================================
# Gate 3: Audit of Lane 246 Lemma 3.B, Theorem 3.A, & Theorem 3.C
# =============================================================================

def two_dicolor_no_odd_sym_cycle(n, adj, mask):
    """Backtracking exact 2-dicoloring of D[mask] (for small n <= 12)."""
    vs = [v for v in range(n) if (mask >> v) & 1]
    k = len(vs)
    if k == 0:
        return 0, 0
    for s in range(1 << (k - 1)):
        U = 0
        for i in range(k - 1):
            if (s >> i) & 1:
                U |= 1 << vs[i]
        T = mask ^ U
        if is_acyclic(n, adj, U) and is_acyclic(n, adj, T):
            return U, T
    return None

def find_odd_sym_cycles_mask(n, adj):
    """Find union of all symmetric odd cycles C_{2k+1}^{<->} in a Delta^+<=2 or Delta^-<=2 digraph."""
    # Symmetric edge graph has max degree <= 2 -> disjoint union of paths and cycles
    sym = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                sym[u] |= 1 << v
    vis = 0
    S = 0
    for start in range(n):
        if (vis >> start) & 1:
            continue
        comp = []
        stack = [start]
        vis |= 1 << start
        while stack:
            u = stack.pop()
            comp.append(u)
            nxt = sym[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                stack.append(v)
                nxt ^= lb
        if len(comp) >= 3 and len(comp) % 2 == 1 and all(bin(sym[u]).count('1') == 2 for u in comp):
            for u in comp:
                S |= 1 << u
    return S

def gate3_audit_thm3A_3C():
    rng = random.Random(202603)
    # Part A: Theorem 3.A (Delta^+ <= 2 or Delta^- <= 2 => Two-KP) on 100 instances
    t3a_tested = 0
    for mode in (0, 1):  # 0: Delta^+ <= 2, 1: Delta^- <= 2
        for trial in range(50):
            n = rng.randint(6, 10)
            adj = [0] * n
            # Inject a C_3^{<->} or C_5^{<->} on half of the trials
            start_free = 0
            if trial % 2 == 0:
                cyc = 3 if trial % 4 == 0 else 5
                if cyc <= n:
                    for i in range(cyc):
                        adj[i] |= 1 << ((i + 1) % cyc)
                        adj[(i + 1) % cyc] |= 1 << i
                    start_free = cyc
            for u in range(start_free, n):
                deg = rng.randint(1, 2)
                cands = [v for v in range(n) if v != u]
                for v in rng.sample(cands, deg):
                    if mode == 0:
                        adj[u] |= 1 << v
                    else:
                        adj[v] |= 1 << u
            if mode == 1:
                # ensure Delta^- <= 2
                in_adj = build_in_adj(n, adj)
                # rebuild cleanly for Delta^- <= 2
                adj = [0] * n
                if start_free > 0:
                    for i in range(start_free):
                        adj[i] |= 1 << ((i + 1) % start_free)
                        adj[(i + 1) % start_free] |= 1 << i
                for v in range(start_free, n):
                    deg = rng.randint(1, 2)
                    cands = [u for u in range(n) if u != v]
                    for u in rng.sample(cands, deg):
                        adj[u] |= 1 << v
            # Construct Two-KP via Theorem 3.A proof: S = odd sym cycles, 2-dicolor D - S, absorb S into T
            S = find_odd_sym_cycles_mask(n, adj)
            all_mask = (1 << n) - 1
            res = two_dicolor_no_odd_sym_cycle(n, adj, all_mask ^ S)
            assert res is not None, "D - S failed 2-dicoloring!"
            U0, T0 = res
            U, T = U0, T0 | S
            assert is_okp(n, adj, U) and is_okp(n, adj, T)
            t3a_tested += 1

    # Part B: Theorem 3.C (Every n <= 6 digraph is Two-KP via Moon's formula c3 <= 8 < 10; sharp at P7)
    t3c_tested = 0
    all6 = (1 << 6) - 1
    # Precompute the 10 complementary 3-subset pairs of {0..5}
    comp_pairs = []
    for a in range(1, 6):
        for b in range(a + 1, 6):
            A = 1 | (1 << a) | (1 << b)
            comp_pairs.append((A, all6 ^ A))
    assert len(comp_pairs) == 10

    for trial in range(180):
        adj = [0] * 6
        if trial < 60:
            # Random tournament
            for u in range(6):
                for v in range(u + 1, 6):
                    if rng.random() < 0.5:
                        adj[u] |= 1 << v
                    else:
                        adj[v] |= 1 << u
        else:
            # Arbitrary digraph with digons and non-edges
            p = rng.uniform(0.15, 0.85)
            for u in range(6):
                for v in range(6):
                    if u != v and rng.random() < p:
                        adj[u] |= 1 << v
        # Count induced oriented C3's
        c3 = 0
        for a in range(6):
            for b in range(a + 1, 6):
                for c in range(b + 1, 6):
                    m = (1 << a) | (1 << b) | (1 << c)
                    if not is_okp(6, adj, m):
                        c3 += 1
        assert c3 <= 8, f"Moon bound violated: c3={c3}"
        good_pairs = [(A, B) for (A, B) in comp_pairs if is_okp(6, adj, A) and is_okp(6, adj, B)]
        assert len(good_pairs) >= 10 - c3 >= 2
        t3c_tested += 1

    # Sharpness at P7
    p7 = make_P7()
    c3_p7 = sum(
        1 for a in range(7) for b in range(a + 1, 7) for c in range(b + 1, 7)
        if not is_okp(7, p7, (1 << a) | (1 << b) | (1 << c))
    )
    assert c3_p7 == 14
    # Check P7 is NOT Two-KP
    p7_two_kp = any(
        is_okp(7, p7, U) and is_okp(7, p7, ((1 << 7) - 1) ^ U)
        for U in range(1 << 6)
    )
    assert not p7_two_kp
    print(f"[Gate 3 PASS] Lane 246 Thm 3.A ({t3a_tested}/100 Delta^+/-<=2) & Thm 3.C ({t3c_tested}/180 n=6, all c3<=8<10; P7 c3=14 non-Two-KP).")

# =============================================================================
# Gate 4: NEW Theorem 2.C — Universal Sink-Deletion for Fractional Strong-P
# =============================================================================

def verify_fsp(n, adj, dist):
    """Exact Fraction verification of a Fractional Strong-P distribution dist = {qk_mask: Fraction}."""
    assert sum(dist.values()) == Fraction(1, 1)
    for q, w in dist.items():
        assert w >= 0
        assert is_qk(n, adj, q)
    exp_sz = sum(w * bin(q).count('1') for q, w in dist.items())
    assert exp_sz <= Fraction(n, 2), f"E[|Q|]={exp_sz} > {n}/2"
    for v in range(n):
        cov_p = sum(w for q, w in dist.items() if (closed_out_nbr(adj, q) >> v) & 1)
        assert cov_p >= Fraction(1, 2), f"cov({v})={cov_p} < 1/2"
    return exp_sz

def lift_fsp_sink(n, adj, z, dist_minus_z):
    """
    Exact 5-line Universal Sink-Deletion lift (Theorem 2.C):
    Given sink z (adj[z] == 0) in SF digraph D and FSP distribution dist_minus_z on D - z,
    return exact Fraction FSP distribution on D.
    """
    assert adj[z] == 0, "z is not a sink!"
    in_adj = build_in_adj(n, adj)
    in_z = in_adj[z]
    assert in_z != 0, "D is not SF at z!"
    E1, E2, E3 = [], [], []
    p1 = Fraction(0)
    p2 = Fraction(0)
    p3 = Fraction(0)
    for q, w in dist_minus_z.items():
        if q & in_z:
            E1.append((q, w)); p1 += w
        elif closed_out_nbr(adj, q) & in_z:
            E2.append((q, w)); p2 += w
        else:
            E3.append((q, w)); p3 += w
    assert p1 + p2 + p3 == Fraction(1)
    assert p3 <= Fraction(1, 2), f"p3={p3} > 1/2!"
    if p1 + p3 >= Fraction(1, 2):
        alpha = Fraction(0)
    else:
        alpha = (Fraction(1, 2) - (p1 + p3)) / p2
        assert Fraction(0) < alpha < Fraction(1)
    new_dist = {}
    def add_w(q, w):
        if w > 0:
            new_dist[q] = new_dist.get(q, Fraction(0)) + w
    for q, w in E1:
        add_w(q, w)
    for q, w in E3:
        add_w(q | (1 << z), w)
    for q, w in E2:
        add_w(q | (1 << z), w * alpha)
        add_w(q, w * (Fraction(1) - alpha))
    return new_dist

def gate4_universal_sink_deletion_fsp():
    # 1. Iterative 7-step lift from P7 to D14_sink!
    adj = make_P7()
    dist = {1 << i: Fraction(1, 7) for i in range(7)}
    verify_fsp(7, adj, dist)
    for step in range(7):
        n_new = 7 + step + 1
        adj.append(0)  # new sink z = 7 + step
        adj[step] |= 1 << (7 + step)
        dist = lift_fsp_sink(n_new, adj, 7 + step, dist)
        verify_fsp(n_new, adj, dist)

    # 2. 105 randomized exact Fraction sink lifts (adding 1..5 sinks to arbitrary SF cores with digons/cycles)
    rng = random.Random(202604)
    lifts = 7
    for trial in range(35):
        # Start from a random n=6 Two-KP SF core (Strong-P => FSP with 1/2, 1/2)
        n = 6
        while True:
            core = [0] * n
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < 0.4:
                        core[u] |= 1 << v
            if is_sf(n, core):
                break
        # Find Two-KP split of core (exists by Thm 3.C) and get Strong-P pair via Thm 2.2
        all6 = (1 << 6) - 1
        U0 = T0 = None
        for s in range(1 << 5):
            if is_okp(6, core, s) and is_okp(6, core, all6 ^ s):
                U0, T0 = s, all6 ^ s
                break
        _, _, Q1, Q2 = run_thm22_two_kp(6, core, all6, U0, T0)
        dist = {Q1: Fraction(1, 2), Q2: Fraction(1, 2)}
        verify_fsp(6, core, dist)
        # Iteratively attach 3 sinks (each with 1..3 in-neighbors from existing vertices, including previous sinks!)
        cur_adj = list(core)
        for k in range(3):
            z = len(cur_adj)
            cur_adj.append(0)
            deg = rng.randint(1, 3)
            for u in rng.sample(range(z), deg):
                cur_adj[u] |= 1 << z
            dist = lift_fsp_sink(z + 1, cur_adj, z, dist)
            verify_fsp(z + 1, cur_adj, dist)
            lifts += 1
    assert lifts == 112
    print(f"[Gate 4 PASS] NEW Thm 2.C (Universal Sink-Deletion for FSP): {lifts}/112 exact Fraction lifts (incl. 7-step P7 -> D14_sink).")

# =============================================================================
# Gate 5: NEW Theorem 2.D (D15_SC) & 520 (1,2)-Dicolorable SF src(H)!=empty FSP
# =============================================================================

def find_fsp_mwu(n, adj, qks):
    m = len(qks)
    sizes = [bin(q).count('1') for q in qks]
    covs = [closed_out_nbr(adj, q) for q in qks]
    all_mask = (1 << n) - 1
    for i in range(m):
        for j in range(i + 1, m):
            if (qks[i] & qks[j]) == 0 and (covs[i] | covs[j]) == all_mask:
                return {qks[i]: Fraction(1, 2), qks[j]: Fraction(1, 2)}
    small = [i for i in range(m) if 2 * sizes[i] <= n]
    if small and all(2 * sum(1 for i in small if (covs[i] >> v) & 1) >= len(small) for v in range(n)):
        return {qks[i]: Fraction(1, len(small)) for i in small}
    weights = [1.0] * (n + 1)
    counts = [0] * m
    total = 0
    cov_sum = [0] * n
    size_sum = 0
    for _ in range(600):
        best_i = 0
        best_sc = -1e18
        for i in range(m):
            sc = weights[n] * (n - 2 * sizes[i])
            c = covs[i]
            for v in range(n):
                sc += weights[v] * (1.0 if ((c >> v) & 1) else -1.0)
            if sc > best_sc:
                best_sc = sc
                best_i = i
        counts[best_i] += 1
        total += 1
        size_sum += sizes[best_i]
        c = covs[best_i]
        for v in range(n):
            if (c >> v) & 1:
                cov_sum[v] += 1
        if 2 * size_sum <= n * total and all(2 * cov_sum[v] >= total for v in range(n)):
            return {qks[i]: Fraction(counts[i], total) for i in range(m) if counts[i] > 0}
        eta = 0.25
        for v in range(n):
            weights[v] *= (2.718281828 ** (-eta * (1.0 if ((c >> v) & 1) else -1.0)))
        weights[n] *= (2.718281828 ** (-eta * (n - 2 * sizes[best_i]) / max(1, n)))
        s = sum(weights)
        weights = [w / s for w in weights]
    return None

def gate5_d15_sc_and_520_fsp():
    # 1. Verify D15_SC (NEW Theorem 2.D)
    n = 15
    adj = [0] * n
    for i in range(7):
        for d in (1, 2, 4):
            adj[i] |= 1 << ((i + d) % 7)
        adj[i] |= 1 << (i + 7)
        adj[i + 7] |= 1 << 14
    adj[14] |= 1 << 0
    for i in range(1, 7):
        adj[i] |= 1 << 14

    assert is_oriented(n, adj) and is_sc(n, adj) and is_sf(n, adj) and is_sink_free(n, adj)
    I = sum(1 << v for v in [0, 8, 9, 10, 11, 12, 13])
    U = sum(1 << v for v in [1, 2, 3, 7, 14])
    T = sum(1 << v for v in [4, 5, 6])
    assert (I | U | T) == (1 << n) - 1 and (I & U) == 0 and (I & T) == 0 and (U & T) == 0
    assert is_independent(n, adj, I) and is_acyclic(n, adj, U) and is_acyclic(n, adj, T)

    qks = all_qks(n, adj)
    assert len(qks) == 56
    assert all(((q >> 14) & 1) == 0 for q in qks)
    d2_pairs = sum(1 for i in range(len(qks)) for j in range(i + 1, len(qks)) if (qks[i] & qks[j]) == 0)
    assert d2_pairs == 0
    min_qks = [q for q in qks if bin(q).count('1') == 4]
    assert len(min_qks) == 7
    dist15 = {q: Fraction(1, 7) for q in min_qks}
    exp15 = verify_fsp(n, adj, dist15)
    min_cov15 = min(sum(Fraction(1, 7) for q in min_qks if (closed_out_nbr(adj, q) >> v) & 1) for v in range(n))
    assert exp15 == Fraction(4, 1) and min_cov15 == Fraction(4, 7)

    # Also verify D16_sf (sink-free with C2) has 0 D2 pairs
    adj16 = [0] * 16
    for i in range(7):
        for d in (1, 2, 4):
            adj16[i] |= 1 << ((i + d) % 7)
        adj16[i] |= 1 << (i + 7)
        adj16[i + 7] |= (1 << 14) | (1 << 15)
    adj16[14] |= 1 << 15
    adj16[15] |= 1 << 14
    assert is_sf(16, adj16) and is_sink_free(16, adj16)
    qks16 = all_qks(16, adj16)
    assert sum(1 for i in range(len(qks16)) for j in range(i + 1, len(qks16)) if (qks16[i] & qks16[j]) == 0) == 0

    # 2. Verify 520 (1,2)-dicolorable SF digraphs with src(H) != empty satisfy exact Fraction FSP
    rng = random.Random(202605)
    tested = 0
    for _ in range(5000):
        if tested >= 520:
            break
        m = rng.randint(7, 11)
        a = rng.randint(1, m // 2)
        b = rng.randint(a + 1, m - 1)
        g = [0] * m
        p = rng.uniform(0.2, 0.65)
        for u in range(m):
            for v in range(m):
                if u == v: continue
                if u < a and v < a: continue
                if a <= u < b and a <= v < b and u > v: continue
                if u >= b and v >= b and u > v: continue
                if rng.random() < p:
                    g[u] |= 1 << v
        if not is_sf(m, g):
            continue
        H_mask = ((1 << m) - 1) ^ ((1 << a) - 1)
        if is_sf(m, g, H_mask):
            continue  # require src(H) != empty
        qs = all_qks(m, g)
        dist = find_fsp_mwu(m, g, qs)
        assert dist is not None, "FSP failed on (1,2)-dicol SF digraph!"
        verify_fsp(m, g, dist)
        tested += 1
    assert tested == 520
    print(f"[Gate 5 PASS] NEW Thm 2.D (D15_SC: 15v oriented SC (1,2)-dicol, 56 QKs, 0 D2, FSP E={exp15}, min_cov={min_cov15}; D16_sf: 0 D2) + {tested}/520 (1,2)-dicol SF src(H)!=empty exact Fraction FSP PASS.")

# =============================================================================
# Gate 6: NEW Theorem 3.E (n <= 8 SF => Thm 2.A), Cor 3.E.1 (n=9, delta^->=3), & NEW Theorem 3.F (Delta^+/-<=3 => Three-KP)
# =============================================================================

def two_dicolor_at_most_2_high_indeg(n, adj):
    r"""Constructive 2-dicoloring for Theorem 3.E Case 1 (|V \ W1| <= 2)."""
    in_adj = build_in_adj(n, adj)
    W1 = [v for v in range(n) if bin(in_adj[v]).count('1') == 1]
    high = [v for v in range(n) if bin(in_adj[v]).count('1') >= 2]
    assert len(high) <= 2
    color = {}
    for idx, v in enumerate(high):
        color[v] = idx  # distinct colors (0 and 1)
    # Unique in-neighbor map on W1
    par = {v: (in_adj[v] & -in_adj[v]).bit_length() - 1 for v in W1}
    # Propagate from high into rooted out-trees
    changed = True
    while changed:
        changed = False
        for v in W1:
            if v not in color and par[v] in color:
                color[v] = 1 - color[par[v]]
                changed = True
    # Remaining uncolored vertices in W1 form unicyclic components
    for v in W1:
        if v in color:
            continue
        # Walk backwards along par to find the directed cycle
        seen = {}
        cur = v
        path = []
        while cur not in seen:
            seen[cur] = len(path)
            path.append(cur)
            cur = par[cur]
        cyc = path[seen[cur]:]
        assert len(cyc) >= 2
        color[cyc[0]] = 0
        for u in cyc[1:]:
            color[u] = 1
        # Propagate down hanging out-trees
        ch = True
        while ch:
            ch = False
            for w in W1:
                if w not in color and par[w] in color:
                    color[w] = 1 - color[par[w]]
                    ch = True
    U = sum(1 << v for v in range(n) if color[v] == 0)
    T = sum(1 << v for v in range(n) if color[v] == 1)
    assert is_acyclic(n, adj, U) and is_acyclic(n, adj, T)
    return U, T

def constructive_thm3E_n8(adj):
    """Constructive proof of Theorem 3.E for ANY 8-vertex SF digraph -> exact D2 pair via Thm 2.A."""
    n = 8
    all8 = (1 << 8) - 1
    in_adj = build_in_adj(n, adj)
    W1 = [v for v in range(n) if bin(in_adj[v]).count('1') == 1]
    m = n - len(W1)
    if m <= 2:
        U, T = two_dicolor_at_most_2_high_indeg(n, adj)
        return run_thm2A(n, adj, 0, U, T)
    # Find forbidden vertices F = {unique in-neighbor of w in W1}
    F = set((in_adj[w] & -in_adj[w]).bit_length() - 1 for w in W1)
    A = [v for v in range(n) if v not in F]
    assert len(A) >= m
    # Forbidden pairs = {N-(w) : d-(w) == 2}
    forb_pairs = set(in_adj[w] for w in range(n) if bin(in_adj[w]).count('1') == 2)
    valid_I = None
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            pair = (1 << A[i]) | (1 << A[j])
            if pair not in forb_pairs:
                valid_I = pair
                break
        if valid_I is not None:
            break
    if valid_I is not None:
        H = all8 ^ valid_I
        assert bin(H).count('1') == 6 and is_sf(n, adj, H)
        # Theorem 3.C guarantees Two-KP partition of 6-vertex H
        h_vs = [v for v in range(n) if (H >> v) & 1]
        U0 = T0 = None
        for s in range(1 << 5):
            U_cand = sum(1 << h_vs[i] for i in range(5) if (s >> i) & 1)
            T_cand = H ^ U_cand
            if is_okp(n, adj, U_cand) and is_okp(n, adj, T_cand):
                U0, T0 = U_cand, T_cand
                break
        assert U0 is not None
        return run_thm2A(n, adj, valid_I, U0, T0)
    else:
        # Must be m == 3 and Delta^-(D) <= 2 -> Two-KP by Theorem 3.A!
        assert m == 3 and max(bin(in_adj[v]).count('1') for v in range(n)) <= 2
        S = find_odd_sym_cycles_mask(n, adj)
        U0, T0 = two_dicolor_no_odd_sym_cycle(n, adj, all8 ^ S)
        return run_thm2A(n, adj, 0, U0, T0 | S)

def three_dicolor_exact(n, adj, mask):
    """Exact 3-dicoloring of D[mask] (for small n <= 10)."""
    vs = [v for v in range(n) if (mask >> v) & 1]
    k = len(vs)
    if k == 0:
        return 0, 0, 0
    # Backtracking with incremental acyclicity check
    cols = [0, 0, 0]
    def dfs(idx):
        if idx == k:
            return tuple(cols)
        v = vs[idx]
        bit = 1 << v
        for c in range(3):
            if c > 0 and cols[c - 1] == 0:
                continue  # symmetry breaking
            cols[c] |= bit
            if is_acyclic(n, adj, cols[c]):
                res = dfs(idx + 1)
                if res is not None:
                    return res
            cols[c] ^= bit
        return None
    return dfs(0)

def find_k4_sym_mask(n, adj):
    """Find union of all K_4^{<->} subdigraphs."""
    S = 0
    for a in range(n):
        for b in range(a + 1, n):
            if not (((adj[a] >> b) & 1) and ((adj[b] >> a) & 1)):
                continue
            for c in range(b + 1, n):
                if not all(((adj[x] >> c) & 1) and ((adj[c] >> x) & 1) for x in (a, b)):
                    continue
                for d in range(c + 1, n):
                    if all(((adj[x] >> d) & 1) and ((adj[d] >> x) & 1) for x in (a, b, c)):
                        S |= (1 << a) | (1 << b) | (1 << c) | (1 << d)
    return S

def gate6_thm3E_and_thm3F():
    rng = random.Random(202606)
    # Part A: Theorem 3.E on 210 adversarial n=8 SF digraphs (all 3 cases)
    case_counts = [0, 0, 0]
    for trial in range(210):
        adj = [0] * 8
        mode = trial % 3
        if mode == 0:
            # Force m <= 2 (6 or 7 vertices of in-degree 1)
            low = rng.choice([6, 7])
            for v in range(low):
                u = rng.choice([x for x in range(8) if x != v])
                adj[u] |= 1 << v
            for v in range(low, 8):
                for u in rng.sample([x for x in range(8) if x != v], rng.randint(2, 5)):
                    adj[u] |= 1 << v
        elif mode == 1:
            # Force m == 3 (5 vertices of in-degree 1, 3 of in-degree 2)
            for v in range(5):
                u = rng.choice([x for x in range(8) if x != v])
                adj[u] |= 1 << v
            for v in range(5, 8):
                for u in rng.sample([x for x in range(8) if x != v], 2):
                    adj[u] |= 1 << v
        else:
            # General dense/sparse/tournament n=8 SF
            p = rng.uniform(0.25, 0.75)
            for u in range(8):
                for v in range(8):
                    if u != v and rng.random() < p:
                        adj[u] |= 1 << v
            for v in range(8):
                if all(not ((adj[u] >> v) & 1) for u in range(8)):
                    adj[(v + 1) % 8] |= 1 << v
        in_adj = build_in_adj(8, adj)
        m = sum(1 for v in range(8) if bin(in_adj[v]).count('1') >= 2)
        case_counts[0 if m <= 2 else (1 if m == 3 else 2)] += 1
        Q1, Q2, _ = constructive_thm3E_n8(adj)
        assert (Q1 & Q2) == 0 and is_qk(8, adj, Q1) and is_qk(8, adj, Q2)

    # Part B: Corollary 3.E.1 on C3[C3,C3,C3] and 50 random n=9 delta^- >= 3 SF digraphs
    c3_b = [0] * 9
    for b in range(3):
        c3_b[3*b] |= 1 << (3*b + 1)
        c3_b[3*b + 1] |= 1 << (3*b + 2)
        c3_b[3*b + 2] |= 1 << (3*b)
        nb = (b + 1) % 3
        for i in range(3):
            for j in range(3):
                c3_b[3*b + i] |= 1 << (3*nb + j)
    all9 = (1 << 9) - 1
    in9 = build_in_adj(9, c3_b)
    valid_triples = 0
    first_I = None
    for a in range(9):
        for b in range(a + 1, 9):
            for c in range(b + 1, 9):
                I = (1 << a) | (1 << b) | (1 << c)
                H = all9 ^ I
                if all((in9[v] & H) != 0 for v in range(9)) and is_okp(9, c3_b, I):
                    valid_triples += 1
                    if first_I is None:
                        first_I = I
    assert valid_triples >= 45
    H = all9 ^ first_I
    h_vs = [v for v in range(9) if (H >> v) & 1]
    for s in range(1 << 5):
        U0 = sum(1 << h_vs[i] for i in range(5) if (s >> i) & 1)
        T0 = H ^ U0
        if is_okp(9, c3_b, U0) and is_okp(9, c3_b, T0):
            Q1, Q2, _ = run_thm2A(9, c3_b, first_I, U0, T0)
            assert (Q1 & Q2) == 0 and is_qk(9, c3_b, Q1) and is_qk(9, c3_b, Q2)
            break

    n9_tested = 0
    for _ in range(50):
        g = [0] * 9
        for v in range(9):
            for u in rng.sample([x for x in range(9) if x != v], rng.randint(3, 5)):
                g[u] |= 1 << v
        ing = build_in_adj(9, g)
        vt = sum(
            1 for a in range(9) for b in range(a + 1, 9) for c in range(b + 1, 9)
            if all((ing[v] & (all9 ^ ((1 << a) | (1 << b) | (1 << c)))) != 0 for v in range(9))
            and is_okp(9, g, (1 << a) | (1 << b) | (1 << c))
        )
        assert vt >= 45
        n9_tested += 1

    # Part C: Theorem 3.F (Delta^+ <= 3 or Delta^- <= 3 => Three-KP via K4^{<->}-absorption + 3-dicoloring)
    t3f_tested = 0
    for mode in (0, 1):
        for trial in range(40):
            n = rng.randint(7, 10)
            adj = [0] * n
            start_free = 0
            if trial % 2 == 0:
                # Inject K4^{<->}
                for i in range(4):
                    for j in range(4):
                        if i != j:
                            adj[i] |= 1 << j
                start_free = 4
            if mode == 0:
                for u in range(start_free, n):
                    for v in rng.sample([x for x in range(n) if x != u], rng.randint(1, 3)):
                        adj[u] |= 1 << v
            else:
                for v in range(start_free, n):
                    for u in rng.sample([x for x in range(n) if x != v], rng.randint(1, 3)):
                        adj[u] |= 1 << v
            S = find_k4_sym_mask(n, adj)
            all_m = (1 << n) - 1
            res = three_dicolor_exact(n, adj, all_m ^ S)
            assert res is not None, "D - S failed 3-dicoloring!"
            P1, P2, P3 = res[0], res[1], res[2] | S
            assert is_okp(n, adj, P1) and is_okp(n, adj, P2) and is_okp(n, adj, P3)
            t3f_tested += 1

    print(f"[Gate 6 PASS] NEW Thm 3.E (210/210 n=8 SF, cases m<=2/m=3/m>=4={case_counts}), Cor 3.E.1 (C3[C3,C3,C3] {valid_triples}>=45 + {n9_tested}/50 n=9 delta^->=3), & NEW Thm 3.F ({t3f_tested}/80 Delta^+/-<=3 => Three-KP).")

if __name__ == "__main__":
    gate1_audit_thm2A()
    gate2_audit_d14_sink()
    gate3_audit_thm3A_3C()
    gate4_universal_sink_deletion_fsp()
    gate5_d15_sc_and_520_fsp()
    gate6_thm3E_and_thm3F()
    print("ALL 6 GATES PASSED (exit 0).")
