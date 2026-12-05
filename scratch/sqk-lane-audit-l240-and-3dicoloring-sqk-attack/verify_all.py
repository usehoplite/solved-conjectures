#!/usr/bin/env python3
"""
Exact integer verification suite for SQK Lane 241:
  Gate 1: Independent audit of Lane 240 Theorems 2.1, 2.2 (Delta^+<=2), 2.3 (Delta^-<=2)
  Gate 2: Independent audit of Lane 240 Theorem 3.A, Corollaries 3.B-3.C, and 9v obstruction
  Gate 3: Theorem 3.D Dichotomy & 39v cyclically symmetric refutation of Conjecture 3.2
  Gate 4: Exact verification of P_7 as a 7v (1,2)-dicolorable Strong-P counterexample
  Gate 5: Constructive verification of NEW Theorem 4.1 (Acyclic + Kernel-Perfect Strong-P)
  Gate 6: Verification of Theorem 4.2 (3-Color Kernel-Peeling Reduction, Conjecture 3.3)
"""

import random
import sys


# ---------------------------------------------------------------------------
# Exact bitmask digraph utilities
# ---------------------------------------------------------------------------

def make_graph(n, edges):
    out = [0] * n
    in_ = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"invalid arc {(u, v)}"
        out[u] |= 1 << v
        in_[v] |= 1 << u
    return out, in_


def is_sf(n, in_):
    return all(in_[v] != 0 for v in range(n))


def is_acyclic(n, out, in_, mask):
    rem = mask
    while rem:
        srcs = 0
        m = rem
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (in_[v] & rem) == 0:
                srcs |= 1 << v
        if srcs == 0:
            return False
        rem &= ~srcs
    return True


def dag_out_kernel(n, out, in_, mask):
    rem = mask
    K = 0
    while rem:
        srcs = 0
        m = rem
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (in_[v] & rem) == 0:
                srcs |= 1 << v
        assert srcs != 0, "mask is not acyclic"
        K |= srcs
        dom = srcs
        m = srcs
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            dom |= out[v] & rem
        rem &= ~dom
    return K


def n_plus_closed(n, out, mask):
    res = mask
    m = mask
    while m:
        v = (m & -m).bit_length() - 1
        m &= m - 1
        res |= out[v]
    return res


def is_independent(n, out, mask):
    m = mask
    while m:
        v = (m & -m).bit_length() - 1
        m &= m - 1
        if out[v] & mask:
            return False
    return True


def is_qk(n, out, Q):
    if not is_independent(n, out, Q):
        return False
    d1 = n_plus_closed(n, out, Q)
    d2 = n_plus_closed(n, out, d1)
    return d2 == (1 << n) - 1


def check_strong_p(n, out, Q1, Q2):
    if Q1 & Q2:
        return False
    if not is_qk(n, out, Q1) or not is_qk(n, out, Q2):
        return False
    d1 = n_plus_closed(n, out, Q1)
    d2 = n_plus_closed(n, out, Q2)
    return (d1 | d2) == (1 << n) - 1


def tarjan_sccs(n, out, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    index = 0
    indices = {}
    lowlink = {}
    stack = []
    on_stack = set()
    sccs = []

    def strongconnect(v):
        nonlocal index
        indices[v] = index
        lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        m = out[v] & mask
        while m:
            w = (m & -m).bit_length() - 1
            m &= m - 1
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    m = mask
    while m:
        v = (m & -m).bit_length() - 1
        m &= m - 1
        if v not in indices:
            strongconnect(v)
    return sccs


def is_odd_sym_cycle(n, out, in_, comp):
    k = len(comp)
    if k < 3 or k % 2 == 0:
        return False
    cmask = 0
    for v in comp:
        cmask |= 1 << v
    for v in comp:
        ov = out[v] & cmask
        iv = in_[v] & cmask
        if ov != iv or ov.bit_count() != 2:
            return False
    # Connectedness already guaranteed since comp is an SCC
    return True


# ---------------------------------------------------------------------------
# Theorem 2.1: Constructive 2-dicoloring for Delta^+<=2 or Delta^-<=2
# without odd symmetric cycle SCCs (exact backtracking/recursive Brooks)
# ---------------------------------------------------------------------------

def dicolor2_delta_le2(n, out, in_, mask=None):
    """
    Constructively 2-dicolor D[mask] assuming Delta^+ <= 2 or Delta^- <= 2
    and no SCC of D[mask] is an odd symmetric cycle C_{2k+1}^<->.
    Returns (V1, V2) bitmasks.
    """
    if mask is None:
        mask = (1 << n) - 1
    if mask == 0:
        return 0, 0
    sccs = tarjan_sccs(n, out, mask)
    if len(sccs) > 1:
        V1, V2 = 0, 0
        for comp in sccs:
            cmask = sum(1 << v for v in comp)
            a, b = dicolor2_delta_le2(n, out, in_, cmask)
            V1 |= a
            V2 |= b
        return V1, V2
    comp = sccs[0]
    if len(comp) == 1:
        return 1 << comp[0], 0
    assert not is_odd_sym_cycle(n, out, in_, comp), "Found C_{2k+1}^<-> SCC!"
    # Case 1: vertex with d^+ <= 1 or d^- <= 1
    for v in comp:
        ov = out[v] & mask
        iv = in_[v] & mask
        if ov.bit_count() <= 1:
            V1, V2 = dicolor2_delta_le2(n, out, in_, mask & ~(1 << v))
            if ov & V1:
                V2 |= 1 << v
            else:
                V1 |= 1 << v
            return V1, V2
        if iv.bit_count() <= 1:
            V1, V2 = dicolor2_delta_le2(n, out, in_, mask & ~(1 << v))
            if iv & V1:
                V2 |= 1 << v
            else:
                V1 |= 1 << v
            return V1, V2
    # Case 2: 2-regular SC, not C_{2k+1}^<->
    # Check if all digons -> even symmetric cycle
    all_digons = all((out[v] & mask) == (in_[v] & mask) for v in comp)
    if all_digons:
        assert len(comp) % 2 == 0
        V1, V2 = 0, 0
        cur = comp[0]
        prev = -1
        for step in range(len(comp)):
            if step % 2 == 0:
                V1 |= 1 << cur
            else:
                V2 |= 1 << cur
            nbrs = [u for u in comp if (out[cur] >> u) & 1]
            nxt = nbrs[0] if nbrs[0] != prev else nbrs[1]
            prev, cur = cur, nxt
        return V1, V2
    # General 2-regular SC: maximal acyclic M + cycle T reduction (Theorem 2.1 proof)
    M = 0
    for v in comp:
        if is_acyclic(n, out, in_, M | (1 << v)):
            M |= 1 << v
    rem = mask & ~M
    if is_acyclic(n, out, in_, rem):
        return M, rem
    # Find a directed cycle T in rem (every vertex in rem has d^+, d^- <= 1 in rem)
    rem_sccs = tarjan_sccs(n, out, rem)
    T = next(c for c in rem_sccs if len(c) >= 2)
    Tmask = sum(1 << v for v in T)
    # Order T as a directed cycle
    cyc = [T[0]]
    while len(cyc) < len(T):
        nxt = (out[cyc[-1]] & Tmask).bit_length() - 1
        cyc.append(nxt)
    # Check Case A: some u in T has x(u) != y(u)
    for idx_u, u in enumerate(cyc):
        x = (in_[u] & M).bit_length() - 1
        y = (out[u] & M).bit_length() - 1
        if x != y:
            out2 = list(out)
            in2 = list(in_)
            out2[x] |= 1 << y
            in2[y] |= 1 << x
            H_mask = mask & ~Tmask
            # Check if H' has an odd symmetric cycle C
            odd_c = None
            for c in tarjan_sccs(n, out2, H_mask):
                if is_odd_sym_cycle(n, out2, in2, c):
                    odd_c = c
                    break
            if odd_c is not None:
                # Color H - C, then color C with x, y opposite to u
                Cmask = sum(1 << v for v in odd_c)
                V1, V2 = dicolor2_delta_le2(n, out, in_, mask & ~Cmask)
                col_u = 1 if (V1 >> u) & 1 else 2
                col_xy = 2 if col_u == 1 else 1
                # Walk path in C from x to y avoiding x<->y
                path = [x]
                prev = -1
                while path[-1] != y:
                    cur = path[-1]
                    nbrs = [w for w in odd_c if ((out[cur] >> w) & 1) and ((in_[cur] >> w) & 1)]
                    nxt = next(w for w in nbrs if w != prev and not (cur == x and w == y))
                    prev = cur
                    path.append(nxt)
                assert len(path) == len(odd_c)
                for i, w in enumerate(path):
                    c_w = col_xy if (i % 2 == 0) else (3 - col_xy)
                    if c_w == 1:
                        V1 |= 1 << w
                    else:
                        V2 |= 1 << w
                assert is_acyclic(n, out, in_, V1) and is_acyclic(n, out, in_, V2)
                return V1, V2
            V1, V2 = dicolor2_delta_le2(n, out2, in2, H_mask)
            # Color T \ {u} along path u+ -> ... -> u- avoiding external out-neighbor in M
            L = len(cyc)
            for step in range(1, L):
                w = cyc[(idx_u + step) % L]
                yw = (out[w] & M).bit_length() - 1
                if (V1 >> yw) & 1:
                    V2 |= 1 << w
                else:
                    V1 |= 1 << w
            u_minus = cyc[(idx_u - 1) % L]
            if (V1 >> u_minus) & 1:
                V2 |= 1 << u
            else:
                V1 |= 1 << u
            assert is_acyclic(n, out, in_, V1) and is_acyclic(n, out, in_, V2)
            return V1, V2
    # Case B: every u in T has digon u <-> x(u)
    u1 = cyc[0]
    x1 = (in_[u1] & M).bit_length() - 1
    u2 = next(u for u in cyc if ((in_[u] & M).bit_length() - 1) != x1)
    x2 = (in_[u2] & M).bit_length() - 1
    out2 = list(out)
    in2 = list(in_)
    out2[x1] |= 1 << x2
    in2[x2] |= 1 << x1
    out2[x2] |= 1 << x1
    in2[x1] |= 1 << x2
    H_mask = mask & ~Tmask
    odd_c = None
    for c in tarjan_sccs(n, out2, H_mask):
        if is_odd_sym_cycle(n, out2, in2, c):
            odd_c = c
            break
    if odd_c is not None:
        assert len(cyc) >= 3
        Cmask = sum(1 << v for v in odd_c)
        V1, V2 = dicolor2_delta_le2(n, out, in_, mask & ~(Cmask | Tmask))
        cols_other = set()
        for w in cyc:
            if w in (u1, u2):
                continue
            xw = (in_[w] & M).bit_length() - 1
            cw = 2 if ((V1 >> xw) & 1) else 1
            cols_other.add(cw)
            if cw == 1:
                V1 |= 1 << w
            else:
                V2 |= 1 << w
        col_u12 = 2 if cols_other == {1} else 1
        if col_u12 == 1:
            V1 |= (1 << u1) | (1 << u2)
        else:
            V2 |= (1 << u1) | (1 << u2)
        col_x12 = 3 - col_u12
        path = [x1]
        prev = -1
        while path[-1] != x2:
            cur = path[-1]
            nbrs = [w for w in odd_c if ((out[cur] >> w) & 1) and ((in_[cur] >> w) & 1)]
            nxt = next(w for w in nbrs if w != prev)
            prev = cur
            path.append(nxt)
        for i, w in enumerate(path):
            cw = col_x12 if (i % 2 == 0) else (3 - col_x12)
            if cw == 1:
                V1 |= 1 << w
            else:
                V2 |= 1 << w
        assert is_acyclic(n, out, in_, V1) and is_acyclic(n, out, in_, V2)
        return V1, V2
    V1, V2 = dicolor2_delta_le2(n, out2, in2, H_mask)
    for u in cyc:
        xu = (in_[u] & M).bit_length() - 1
        if (V1 >> xu) & 1:
            V2 |= 1 << u
        else:
            V1 |= 1 << u
    assert is_acyclic(n, out, in_, V1) and is_acyclic(n, out, in_, V2)
    return V1, V2


# ---------------------------------------------------------------------------
# Theorem A & B (2-dicoloring with optional frozen S0 in V1)
# ---------------------------------------------------------------------------

def run_thm_AB(n, out, in_, V1, V2, mask=None, frozen_S0=0):
    if mask is None:
        mask = (1 << n) - 1
    # Move frozen_S0 to V1
    V1 = (V1 | frozen_S0) & mask
    V2 = (V2 & ~frozen_S0) & mask
    assert is_acyclic(n, out, in_, V1) and is_acyclic(n, out, in_, V2)
    # Cross-in-coverage on V1 \ frozen_S0
    changed = True
    while changed:
        changed = False
        m = V1 & ~frozen_S0
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (in_[v] & V2) == 0:
                V1 &= ~(1 << v)
                V2 |= 1 << v
                changed = True
    assert is_acyclic(n, out, in_, V1) and is_acyclic(n, out, in_, V2)
    moved_to_V2 = 0
    steps = 0
    init_V2_cnt = V2.bit_count()
    while True:
        K2 = dag_out_kernel(n, out, in_, V2)
        V1_out = n_plus_closed(n, out, V1) & mask
        X = V2 & ~V1_out
        srcX = 0
        m = X
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (in_[v] & X) == 0:
                srcX |= 1 << v
        P = K2 & srcX
        if P == 0:
            Q1 = K2
            W = V1 | (X & ~K2)
            assert is_acyclic(n, out, in_, W)
            Q2 = dag_out_kernel(n, out, in_, W)
            return Q1, Q2, steps
        # Check Theorem A: No V1->V2->V1
        assert (P & moved_to_V2) == 0, "Theorem A violation!"
        S = 0
        m = V1 & ~frozen_S0
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if ((in_[v] & V2) & ~P) == 0:
                S |= 1 << v
        moved_to_V2 |= S
        V1 = (V1 & ~S) | P
        V2 = (V2 & ~P) | S
        assert is_acyclic(n, out, in_, V1) and is_acyclic(n, out, in_, V2)
        steps += 1
        assert steps <= init_V2_cnt, "Exceeded |V2^(0)| steps!"


# ---------------------------------------------------------------------------
# Theorem 2.2 (Delta^+ <= 2 Strong-P) and Theorem 2.3 (Delta^- <= 2 Strong-P)
# ---------------------------------------------------------------------------

def solve_delta_plus_le2(n, out, in_):
    sccs = tarjan_sccs(n, out)
    odd_sccs = [c for c in sccs if is_odd_sym_cycle(n, out, in_, c)]
    odd_mask = sum(1 << v for c in odd_sccs for v in c)
    rem_mask = ((1 << n) - 1) & ~odd_mask
    if rem_mask:
        V1, V2 = dicolor2_delta_le2(n, out, in_, rem_mask)
        Q1, Q2, _ = run_thm_AB(n, out, in_, V1, V2, mask=rem_mask)
    else:
        Q1, Q2 = 0, 0
    # 6-line maximal-IS extension across each sink C_{2k+1}^<->
    for c in odd_sccs:
        cmask = sum(1 << v for v in c)
        A1 = n_plus_closed(n, out, Q1) & cmask
        A2 = n_plus_closed(n, out, Q2) & cmask
        I1 = 0
        for v in c:
            if not ((A1 >> v) & 1) and (out[v] & I1) == 0 and (in_[v] & I1) == 0:
                I1 |= 1 << v
        I2 = 0
        for v in c:
            if not (((A2 | I1) >> v) & 1) and (out[v] & I2) == 0 and (in_[v] & I2) == 0:
                I2 |= 1 << v
        Q1 |= I1
        Q2 |= I2
    return Q1, Q2


def solve_delta_minus_le2(n, out, in_):
    sccs = tarjan_sccs(n, out)
    odd_sccs = [c for c in sccs if is_odd_sym_cycle(n, out, in_, c)]
    Z = sum(1 << c[0] for c in odd_sccs)
    rem_mask = ((1 << n) - 1) & ~Z
    S0 = 0
    m = rem_mask
    while m:
        v = (m & -m).bit_length() - 1
        m &= m - 1
        if (in_[v] & rem_mask) == 0:
            S0 |= 1 << v
    V1, V2 = dicolor2_delta_le2(n, out, in_, rem_mask)
    Q1, Q2, _ = run_thm_AB(n, out, in_, V1, V2, mask=rem_mask, frozen_S0=S0)
    return Q1, Q2


# ---------------------------------------------------------------------------
# Theorem 3.A (Universal k-Color Block-Swap, all k >= 2)
# ---------------------------------------------------------------------------

def run_thm_3A(n, out, in_, V_init, check_all=True):
    V = list(V_init)
    k = len(V)
    all_mask = (1 << n) - 1
    if check_all:
        assert sum(V) == all_mask
        for i in range(k):
            assert is_acyclic(n, out, in_, V[i])
    # Cross-in-coverage initialization
    changed = True
    while changed:
        changed = False
        for i in range(k - 1):
            m = V[i]
            while m:
                v = (m & -m).bit_length() - 1
                m &= m - 1
                if (in_[v] & V[k - 1]) == 0:
                    V[i] &= ~(1 << v)
                    V[k - 1] |= 1 << v
                    changed = True
    init_Vk_cnt = V[k - 1].bit_count()
    moved_U_to_Vk = 0
    steps = 0
    while True:
        U = 0
        for i in range(k - 1):
            U |= V[i]
        if check_all:
            for i in range(k):
                assert is_acyclic(n, out, in_, V[i])
            assert (U & ~n_plus_closed(n, out, V[k - 1])) == 0
        Kk = dag_out_kernel(n, out, in_, V[k - 1])
        U_out = n_plus_closed(n, out, U)
        X = V[k - 1] & ~U_out
        srcX = 0
        m = X
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (in_[v] & X) == 0:
                srcX |= 1 << v
        P = Kk & srcX
        if P == 0:
            W = U | (X & ~Kk)
            if check_all:
                assert (Kk & W) == 0
                assert is_qk(n, out, Kk)
                assert n_plus_closed(n, out, W) == all_mask
                # W is (k-1)-dicolorable: V[0] | (X\Kk), V[1], ..., V[k-2]
                assert is_acyclic(n, out, in_, V[0] | (X & ~Kk))
            return Kk, W, V, X, steps
        assert (P & moved_U_to_Vk) == 0, "Theorem 3.A No-U->Vk->U violation!"
        cum = V[k - 1]
        S = [0] * (k - 1)
        for i in range(k - 1):
            mi = V[i]
            while mi:
                v = (mi & -mi).bit_length() - 1
                mi &= mi - 1
                if ((in_[v] & cum) & ~P) == 0:
                    S[i] |= 1 << v
            cum |= S[i]
        allS = 0
        for i in range(k - 1):
            V[i] &= ~S[i]
            allS |= S[i]
        V[0] |= P
        V[k - 1] = (V[k - 1] & ~P) | allS
        moved_U_to_Vk |= allS
        steps += 1
        assert steps <= init_Vk_cnt, "Exceeded |V_k^(0)| steps!"


def find_kernel(n, out, in_, mask):
    verts = [i for i in range(n) if (mask >> i) & 1]

    def dfs(idx, cur, forb, cov):
        if cov == mask:
            return cur
        if idx == len(verts):
            return None
        v = verts[idx]
        if not ((forb >> v) & 1):
            res = dfs(idx + 1, cur | (1 << v), forb | (1 << v) | out[v] | in_[v],
                      cov | (1 << v) | (out[v] & mask))
            if res is not None:
                return res
        return dfs(idx + 1, cur, forb, cov)

    return dfs(0, 0, 0, 0)


# ---------------------------------------------------------------------------
# Gate 1: Audit of Lane 240 Theorems 2.1, 2.2, 2.3
# ---------------------------------------------------------------------------

def gate1_audit_delta_le2():
    rng = random.Random(24101)

    # Generate >= 160 adversarial Delta^+ <= 2 SF digraphs
    dp_tested = 0
    # Explicit adversarial templates: C3<->, C5<->, C7<->, multiple odd sym cycles + incoming arcs
    explicit_dp = []
    for odd_lens in [[3], [5], [7], [3, 5], [3, 3, 5]]:
        # Add a 2-regular/non-SC prefix feeding into the sink odd symmetric cycles
        prefix_n = 5
        n = prefix_n + sum(odd_lens)
        edges = [
            (0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 3),  # C3 + sink digon? Wait: feed into odd_sccs!
        ]
        # Keep Delta^+ <= 2: 0->1, 0->5; 1->2, 1->6; 2->0, 2->3; 3->4, 3->last; 4->3
        edges = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 3)]
        off = prefix_n
        targets = []
        for L in odd_lens:
            for i in range(L):
                u = off + i
                v = off + (i + 1) % L
                edges.append((u, v))
                edges.append((v, u))
            targets.append(off)
            off += L
        edges.append((0, targets[0]))
        edges.append((1, targets[-1]))
        edges.append((4, targets[0] + 1))
        explicit_dp.append((n, edges))

    for n, edges in explicit_dp:
        out, in_ = make_graph(n, edges)
        assert is_sf(n, in_) and all(out[v].bit_count() <= 2 for v in range(n))
        Q1, Q2 = solve_delta_plus_le2(n, out, in_)
        assert check_strong_p(n, out, Q1, Q2)
        dp_tested += 1

    for trial in range(160):
        # Mix of random Delta^+ <= 2 SF digraphs, some with embedded C3<-> / C5<-> sink SCCs
        embed_odd = (trial % 3 == 0)
        odd_L = rng.choice([3, 5, 7]) if embed_odd else 0
        base_n = rng.randint(4, 12)
        n = base_n + odd_L
        edges = set()
        # Build base SF digraph with d^+ <= 2
        # Start with a Hamiltonian cycle or disjoint cycles to ensure SF
        perm = list(range(base_n))
        rng.shuffle(perm)
        for i in range(base_n):
            edges.add((perm[i], perm[(i + 1) % base_n]))
        # Add up to 1 more out-arc per vertex in base
        for u in range(base_n):
            if rng.random() < 0.85:
                v = rng.randrange(n)
                if v != u:
                    edges.add((u, v))
        if embed_odd:
            for i in range(odd_L):
                u = base_n + i
                v = base_n + (i + 1) % odd_L
                edges.add((u, v))
                edges.add((v, u))
        out, in_ = make_graph(n, edges)
        assert is_sf(n, in_) and all(out[v].bit_count() <= 2 for v in range(n))
        Q1, Q2 = solve_delta_plus_le2(n, out, in_)
        assert check_strong_p(n, out, Q1, Q2)
        dp_tested += 1

    # Generate >= 160 adversarial Delta^- <= 2 SF digraphs
    dm_tested = 0
    # Explicit adversarial templates: source C3<->, C5<->, C7<-> with arbitrary outgoing arcs & pendant sinks
    explicit_dm = []
    for odd_lens in [[3], [5], [7], [3, 5], [3, 3, 5]]:
        off = 0
        edges = set()
        srcs_c = []
        for L in odd_lens:
            for i in range(L):
                u = off + i
                v = off + (i + 1) % L
                edges.add((u, v))
                edges.add((v, u))
            srcs_c.append(off)
            off += L
        # Add pendant sinks (in S0!) and chains fed by z_i = srcs_c[0] and other vertices
        p1, p2, p3, p4, p5 = off, off + 1, off + 2, off + 3, off + 4
        n = off + 5
        edges.add((srcs_c[0], p1))       # pendant sink in S0!
        edges.add((srcs_c[0], p2))       # source in D' feeding p3
        edges.add((p2, p3))
        edges.add((srcs_c[-1], p3))
        edges.add((srcs_c[-1] + 1, p4))
        edges.add((p4, p5))
        edges.add((p5, p4))              # sink digon
        explicit_dm.append((n, edges))

    for n, edges in explicit_dm:
        out, in_ = make_graph(n, edges)
        assert is_sf(n, in_) and all(in_[v].bit_count() <= 2 for v in range(n))
        Q1, Q2 = solve_delta_minus_le2(n, out, in_)
        assert check_strong_p(n, out, Q1, Q2)
        dm_tested += 1

    for trial in range(160):
        embed_odd = (trial % 3 == 0)
        odd_L = rng.choice([3, 5, 7]) if embed_odd else 0
        base_n = rng.randint(4, 12)
        n = odd_L + base_n
        edges = set()
        if embed_odd:
            for i in range(odd_L):
                u = i
                v = (i + 1) % odd_L
                edges.add((u, v))
                edges.add((v, u))
        # Every vertex in base gets 1 or 2 in-neighbors from anywhere in 0..n-1
        # Include pendant sinks fed ONLY by odd_L vertex 0 (to stress S0-freezing!)
        for v in range(odd_L, n):
            if embed_odd and v == odd_L:
                edges.add((0, v))  # guaranteed in S0!
                continue
            deg = rng.choice([1, 2])
            cands = [u for u in range(n) if u != v]
            for u in rng.sample(cands, min(deg, len(cands))):
                edges.add((u, v))
        out, in_ = make_graph(n, edges)
        assert is_sf(n, in_) and all(in_[v].bit_count() <= 2 for v in range(n))
        Q1, Q2 = solve_delta_minus_le2(n, out, in_)
        assert check_strong_p(n, out, Q1, Q2)
        dm_tested += 1

    print(f"[Gate 1 PASS] Audited Thms 2.1-2.3: {dp_tested} Delta^+<=2 and {dm_tested} Delta^-<=2 adversarial SF digraphs -> 100% Strong-P.")


# ---------------------------------------------------------------------------
# Gate 2: Audit of Theorem 3.A, Corollaries 3.B-3.C, and 9v Obstruction
# ---------------------------------------------------------------------------

def gate2_audit_thm3A():
    rng = random.Random(24102)
    tested = {3: 0, 4: 0}
    max_steps = {3: 0, 4: 0}

    for k in [3, 4]:
        for trial in range(115):
            n = rng.randint(k + 2, 16)
            col = [i % k if i < k else rng.randrange(k) for i in range(n)]
            V = [0] * k
            for i, c in enumerate(col):
                V[c] |= 1 << i
            edges = set()
            p_in = rng.uniform(0.15, 0.7)
            p_cross = rng.uniform(0.1, 0.45)
            for u in range(n):
                for v in range(n):
                    if u == v:
                        continue
                    if col[u] == col[v]:
                        if u < v and rng.random() < p_in:
                            edges.add((u, v))
                    else:
                        if rng.random() < p_cross:
                            edges.add((u, v))
            # Ensure SF (allow sinks!)
            in_deg = [0] * n
            for u, v in edges:
                in_deg[v] += 1
            for v in range(n):
                if in_deg[v] == 0:
                    u = rng.choice([x for x in range(n) if col[x] != col[v]])
                    edges.add((u, v))
            out, in_ = make_graph(n, edges)
            Kk, W, Vf, X, st = run_thm_3A(n, out, in_, V, check_all=True)
            tested[k] += 1
            max_steps[k] = max(max_steps[k], st)
            # For k=3, verify Corollary 3.C (3 pairwise disjoint indep sets 1-dominating V)
            if k == 3:
                W1 = Vf[0] | (X & ~Kk)
                W2 = Vf[1]
                assert (W1 | W2) == W and (W1 & W2) == 0
                S0_W = 0
                m = W
                while m:
                    v = (m & -m).bit_length() - 1
                    m &= m - 1
                    if (in_[v] & W) == 0:
                        S0_W |= 1 << v
                Q2, Q3, _ = run_thm_AB(n, out, in_, W1, W2, mask=W, frozen_S0=S0_W)
                assert (Kk & Q2) == 0 and (Kk & Q3) == 0 and (Q2 & Q3) == 0
                assert is_independent(n, out, Q2) and is_independent(n, out, Q3)
                cov = n_plus_closed(n, out, Kk) | n_plus_closed(n, out, Q2) | n_plus_closed(n, out, Q3)
                assert cov == (1 << n) - 1
                # Corollary 3.B: if D[W] has a kernel, (Kk, ker(D[W])) is Strong-P!
                kerW = find_kernel(n, out, in_, W)
                if kerW is not None:
                    assert check_strong_p(n, out, Kk, kerW)

    # Reconstruct & verify the 9-vertex Theorem 3.A obstruction
    # W = {0,1,2} = C3 (0->1->2->0), K3 = {3,4,5,6,7,8} (indep),
    # 0->{3,4}, 1->{5,6}, 2->{7,8}, and 3->0, 5->1, 7->2 (cross-in-coverage!).
    n9 = 9
    edges9 = [
        (0, 1), (1, 2), (2, 0),
        (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8),
        (3, 0), (5, 1), (7, 2),
    ]
    out9, in9 = make_graph(n9, edges9)
    V9 = [1 << 0, (1 << 1) | (1 << 2), sum(1 << v for v in range(3, 9))]
    K3, W9, _, _, st9 = run_thm_3A(n9, out9, in9, V9, check_all=True)
    assert st9 == 0 and K3.bit_count() == 6 and W9 == 0b111
    assert find_kernel(n9, out9, in9, W9) is None
    # Verify no subset of W9 is a QK of D9
    for sub in range(1, 8):
        assert not is_qk(n9, out9, sub)
    # Verify 3 disjoint QKs of size 3 exist: {0,7,8}, {1,3,4}, {2,5,6}
    qks9 = [(1<<0)|(1<<7)|(1<<8), (1<<1)|(1<<3)|(1<<4), (1<<2)|(1<<5)|(1<<6)]
    for Q in qks9:
        assert is_qk(n9, out9, Q) and Q.bit_count() == 3
    assert (qks9[0] & qks9[1]) == 0 and (qks9[1] & qks9[2]) == 0 and (qks9[0] & qks9[2]) == 0

    print(f"[Gate 2 PASS] Audited Thm 3.A & Cor 3.B-3.C: {tested[3]} k=3 (max {max_steps[3]} steps), {tested[4]} k=4 (max {max_steps[4]} steps), 0 violations; 9v obstruction verified.")


# ---------------------------------------------------------------------------
# Gate 3: Theorem 3.D Dichotomy & 39v Refutation of Conjecture 3.2
# ---------------------------------------------------------------------------

def build_conj32_refutation(s=8):
    n = 15 + 3 * s
    edges = [
        (0, 1), (1, 2), (2, 0),
        (1, 0), (2, 1), (0, 2),
        (0, 3), (1, 3),
        (1, 4), (2, 4),
        (2, 5), (0, 5),
    ]
    V = [0, 0, 0]
    V[0] |= (1 << 0) | (1 << 4)
    V[1] |= (1 << 1) | (1 << 5)
    V[2] |= (1 << 2) | (1 << 3)
    for r in range(3):
        a, b, c = 6 + 3 * r, 6 + 3 * r + 1, 6 + 3 * r + 2
        edges.extend([(a, b), (b, c), (c, a), (r, a), (r, b), (r, c)])
        V[(r + 1) % 3] |= (1 << a) | (1 << b)
        V[(r + 2) % 3] |= 1 << c
    for i in range(s):
        a, b, c = 15 + i, 15 + s + i, 15 + 2 * s + i
        edges.extend([(3, a), (4, b), (5, c)])
        V[1] |= 1 << a
        V[2] |= 1 << b
        V[0] |= 1 << c
    out, in_ = make_graph(n, edges)
    return n, out, in_, V


def gate3_conj32_refutation():
    n, out, in_, V = build_conj32_refutation(s=8)
    assert n == 39 and is_sf(n, in_)
    for rot in range(3):
        Vr = [V[(rot + 1) % 3], V[(rot + 2) % 3], V[rot]]
        Kk, W, _, _, st = run_thm_3A(n, out, in_, Vr, check_all=True)
        assert st == 0
        assert Kk.bit_count() == 20 and 2 * Kk.bit_count() > n
        assert W.bit_count() == 17 and 2 * W.bit_count() < n
        assert find_kernel(n, out, in_, W) is None, f"rot {rot} W should be kernel-free!"
    # Verify D itself has a small QK (e.g. {0, 4, 10, 12}?) -> check {0, 10, 13}?
    # Actually {0} 2-dominates {0,1,2,3,4,5, T0, T1, T2, A_s, C_s} — only B_s needs 4!
    # And 0 has no arc to 4 or from 4! Wait: 1->4, 2->4, 0->1, 0->2 => 0 2-dominates 4, not B_s!
    # So Q = {0, 4} is independent and 2-dominates EVERYTHING!
    Q_small = (1 << 0) | (1 << 4)
    assert is_qk(n, out, Q_small) and Q_small.bit_count() == 2

    # Also verify Lane 240's 27v C3 + 2-step sink chains has has_kernel(W_i) == True in all 3 rotations
    s27 = 7
    n27 = 6 + 3 * s27
    e27 = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]
    V27 = [(1 << 0) | (1 << 4), (1 << 1) | (1 << 5), (1 << 2) | (1 << 3)]
    for i in range(s27):
        a, b, c = 6 + i, 6 + s27 + i, 6 + 2 * s27 + i
        e27.extend([(3, a), (4, b), (5, c)])
        V27[1] |= 1 << a
        V27[2] |= 1 << b
        V27[0] |= 1 << c
    out27, in27 = make_graph(n27, e27)
    for rot in range(3):
        Vr = [V27[(rot + 1) % 3], V27[(rot + 2) % 3], V27[rot]]
        Kk, W, _, _, _ = run_thm_3A(n27, out27, in27, Vr, check_all=True)
        assert Kk.bit_count() == 16 and 2 * 16 > 27
        assert find_kernel(n27, out27, in27, W) is not None

    print(f"[Gate 3 PASS] Conjecture 3.2 REFUTED at n={n}: all 3 rotations have |K|=20>{n}/2 and D[W] (|W|=17) kernel-free (while Q={{0,4}} is a size-2 QK). Lane 240 27v witness confirmed kernel-admitting in all 3 rotations.")


# ---------------------------------------------------------------------------
# Gate 4: Paley P_7 refutes Strong-P for (1, 2)-dicolorable digraphs
# ---------------------------------------------------------------------------

def gate4_p7_12_dicolorable():
    n = 7
    qr = {1, 2, 4}
    edges = [(u, (u + d) % 7) for u in range(7) for d in qr]
    out, in_ = make_graph(n, edges)
    assert is_sf(n, in_)
    I = 1 << 0
    V1 = (1 << 1) | (1 << 2) | (1 << 3)
    V2 = (1 << 4) | (1 << 5) | (1 << 6)
    assert is_independent(n, out, I)
    assert is_acyclic(n, out, in_, V1) and is_acyclic(n, out, in_, V2)
    assert (I | V1 | V2) == (1 << 7) - 1
    # Enumerate all QKs of P_7 (must be all 7 singletons)
    qks = [mask for mask in range(1, 1 << 7) if is_qk(n, out, mask)]
    assert qks == [1 << i for i in range(7)]
    # Verify Strong-P fails for every disjoint pair
    max_cov = 0
    for i in range(7):
        for j in range(i + 1, 7):
            cov = n_plus_closed(n, out, 1 << i) | n_plus_closed(n, out, 1 << j)
            max_cov = max(max_cov, cov.bit_count())
    assert max_cov == 6 < 7
    print("[Gate 4 PASS] Paley P_7 is (1,2)-dicolorable (I={0}, V1={1,2,3}, V2={4,5,6}), satisfies D_2/SQK, and FAILS Strong-P (max 1-dom coverage = 6/7).")


# ---------------------------------------------------------------------------
# Gate 5: NEW Theorem 4.1 (Acyclic + Kernel-Perfect Partition -> Strong-P)
# ---------------------------------------------------------------------------

def solve_thm_4_1(n, out, in_, U, T):
    r"""
    Constructive Theorem 4.1: given V(D) = U u T with D[T] acyclic and D[U] kernel-perfect,
    partition U into singletons, run Theorem 3.A, and compute Q2 = K_X u ker(D[U \ N^+(K_X)]).
    """
    assert (U | T) == (1 << n) - 1 and (U & T) == 0
    assert is_acyclic(n, out, in_, T)
    if U == 0:
        raise AssertionError("SF digraph cannot be completely acyclic")
    if T == 0:
        # Move one arbitrary vertex from U to T (singleton is acyclic)
        v = (U & -U).bit_length() - 1
        U &= ~(1 << v)
        T |= 1 << v
    V_init = [1 << i for i in range(n) if (U >> i) & 1] + [T]
    Kk, W, Vf, X, st = run_thm_3A(n, out, in_, V_init, check_all=True)
    U_final = 0
    for i in range(len(Vf) - 1):
        U_final |= Vf[i]
    X_rem = X & ~Kk
    K_X = dag_out_kernel(n, out, in_, X_rem)
    U_rem = U_final & ~n_plus_closed(n, out, K_X)
    K_U = find_kernel(n, out, in_, U_rem)
    assert K_U is not None, "D[U_final] must be kernel-perfect!"
    Q2 = K_X | K_U
    assert check_strong_p(n, out, Kk, Q2)
    return Kk, Q2, st


def gate5_thm_4_1():
    rng = random.Random(24105)
    tested = 0

    # 1. Solve Lane 240's 9v obstruction via Theorem 4.1 (T = {0,4,5,6,7,8}, U = {1,2,3})
    edges9 = [
        (0, 1), (1, 2), (2, 0),
        (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8),
        (3, 0), (5, 1), (7, 2),
    ]
    out9, in9 = make_graph(9, edges9)
    T9 = (1 << 0) | sum(1 << v for v in range(4, 9))
    U9 = (1 << 1) | (1 << 2) | (1 << 3)
    Q1, Q2, _ = solve_thm_4_1(9, out9, in9, U9, T9)
    assert check_strong_p(9, out9, Q1, Q2)
    tested += 1

    # 2. Solve our 39v Conjecture 3.2 counterexample via Theorem 4.1
    # Pick T = {6, 9, 12} (one vertex per C3) u sinks {15..38}; U = {0..5, 7,8, 10,11, 13,14}
    # D[U] has only K3<-> (symmetric, hence kernel-perfect) + acyclic chains!
    n39, out39, in39, _ = build_conj32_refutation(s=8)
    T39 = (1 << 6) | (1 << 9) | (1 << 12) | sum(1 << v for v in range(15, 39))
    U39 = ((1 << 39) - 1) & ~T39
    Q1, Q2, _ = solve_thm_4_1(n39, out39, in39, U39, T39)
    assert check_strong_p(n39, out39, Q1, Q2)
    tested += 1

    # 3. 80 adversarial digraphs with D[U] odd-cycle-free (bipartite, arbitrary digons!) and D[T] acyclic
    #    (creating kernel-free odd cycles across U u T, arbitrary degree, sinks, non-SC)
    for trial in range(80):
        n = rng.randint(6, 14)
        t_sz = rng.randint(1, n // 2)
        T = sum(1 << i for i in range(t_sz))
        U = ((1 << n) - 1) & ~T
        U_verts = list(range(t_sz, n))
        # Partition U into two parts A, B for a bipartite (odd-cycle-free) subdigraph D[U]
        split = max(1, len(U_verts) // 2)
        A = U_verts[:split]
        B = U_verts[split:]
        edges = set()
        # Acyclic arcs inside T
        for i in range(t_sz):
            for j in range(i + 1, t_sz):
                if rng.random() < 0.4:
                    edges.add((i, j))
        # Bipartite arcs inside U (arbitrary digons allowed!)
        for a in A:
            for b in B:
                if rng.random() < 0.45:
                    edges.add((a, b))
                if rng.random() < 0.45:
                    edges.add((b, a))
        # Arbitrary cross arcs between U and T (creates odd cycles like C3, C5!)
        for u in U_verts:
            for t in range(t_sz):
                if rng.random() < 0.35:
                    edges.add((u, t))
                if rng.random() < 0.35:
                    edges.add((t, u))
        # Ensure SF without breaking acyclicity of T or bipartiteness of U
        in_deg = [0] * n
        for u, v in edges:
            in_deg[v] += 1
        for v in range(n):
            if in_deg[v] == 0:
                if v < t_sz:
                    edges.add((rng.choice(U_verts), v))
                else:
                    edges.add((rng.randrange(t_sz), v))
        out, in_ = make_graph(n, edges)
        Q1, Q2, _ = solve_thm_4_1(n, out, in_, U, T)
        assert check_strong_p(n, out, Q1, Q2)
        tested += 1

    # 4. 70 adversarial high-dichromatic-number (vec_chi >= 4, 5) digraphs:
    #    D[U] = symmetric graph (e.g. K4<-> or K5<-> + random symmetric edges -> kernel-perfect!),
    #    D[T] = acyclic, arbitrary cross arcs creating kernel-free odd cycles!
    for trial in range(70):
        clique_sz = rng.choice([3, 4, 5])
        t_sz = rng.randint(2, 6)
        n = clique_sz + t_sz
        T = sum(1 << i for i in range(t_sz))
        U = ((1 << n) - 1) & ~T
        edges = set()
        # Symmetric clique on U (vec_chi(D[U]) = clique_sz >= 3..5, kernel-perfect!)
        for i in range(t_sz, n):
            for j in range(i + 1, n):
                edges.add((i, j))
                edges.add((j, i))
        # Acyclic T
        for i in range(t_sz):
            for j in range(i + 1, t_sz):
                if rng.random() < 0.45:
                    edges.add((i, j))
        # Arbitrary cross arcs between U and T
        for u in range(t_sz, n):
            for t in range(t_sz):
                if rng.random() < 0.35:
                    edges.add((u, t))
                if rng.random() < 0.35:
                    edges.add((t, u))
        in_deg = [0] * n
        for u, v in edges:
            in_deg[v] += 1
        for v in range(t_sz):
            if in_deg[v] == 0:
                edges.add((rng.randrange(t_sz, n), v))
        out, in_ = make_graph(n, edges)
        Q1, Q2, _ = solve_thm_4_1(n, out, in_, U, T)
        assert check_strong_p(n, out, Q1, Q2)
        tested += 1

    print(f"[Gate 5 PASS] NEW Theorem 4.1 verified constructively on {tested} adversarial SF digraphs (incl. 9v, 39v, bipartite+acyclic, and vec_chi in {{3,4,5}}): 100% Strong-P.")


# ---------------------------------------------------------------------------
# Gate 6: Theorem 4.2 (3-Color Kernel-Peeling Reduction, Conjecture 3.3)
# ---------------------------------------------------------------------------

def gate6_kernel_peeling():
    rng = random.Random(24106)
    checked = 0
    applied = 0
    for trial in range(150):
        n = rng.randint(7, 14)
        col = [i % 3 if i < 3 else rng.randrange(3) for i in range(n)]
        V = [0, 0, 0]
        for i, c in enumerate(col):
            V[c] |= 1 << i
        edges = set()
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if col[u] == col[v]:
                    if u < v and rng.random() < 0.4:
                        edges.add((u, v))
                else:
                    if rng.random() < 0.25:
                        edges.add((u, v))
        in_deg = [0] * n
        for u, v in edges:
            in_deg[v] += 1
        for v in range(n):
            if in_deg[v] == 0:
                edges.add((rng.choice([x for x in range(n) if col[x] != col[v]]), v))
        out, in_ = make_graph(n, edges)
        K3 = dag_out_kernel(n, out, in_, V[2])
        # N^+[K3] u N^-(K3)
        K3_out = n_plus_closed(n, out, K3)
        K3_in = 0
        m = K3
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            K3_in |= in_[v]
        R = ((1 << n) - 1) & ~(K3_out | K3_in)
        # Check: R is 2-dicolorable (since V[2] <= K3_out)
        assert (R & V[2]) == 0
        # Check condition: every vertex in K3_in \ K3_out has an in-neighbor in K3_out or R,
        # and R is SF, and |K3| <= |K3_out u K3_in| - |K3| (i.e. 2|K3| <= n - |R|)
        checked += 1
        R_sf = all((in_[v] & R) != 0 for v in range(n) if (R >> v) & 1)
        # Also check that every vertex in N^-(K3) \ N^+[K3] has an in-neighbor in N^+[K3]
        in_only = K3_in & ~K3_out
        in_only_2dom = all((in_[v] & K3_out) != 0 for v in range(n) if (in_only >> v) & 1)
        if R_sf and in_only_2dom and 2 * K3.bit_count() <= n - R.bit_count():
            applied += 1
            if R:
                Q1_R, Q2_R, _ = run_thm_AB(n, out, in_, V[0] & R, V[1] & R, mask=R)
                Q_R = Q1_R if Q1_R.bit_count() <= Q2_R.bit_count() else Q2_R
            else:
                Q_R = 0
            Q = K3 | Q_R
            assert is_qk(n, out, Q) and 2 * Q.bit_count() <= n
    assert applied > 0
    print(f"[Gate 6 PASS] Theorem 4.2 (3-Color Kernel-Peeling Reduction): {applied}/{checked} qualifying instances yielded exact small QKs (0 failures).")


if __name__ == "__main__":
    gate1_audit_delta_le2()
    gate2_audit_thm3A()
    gate3_conj32_refutation()
    gate4_p7_12_dicolorable()
    gate5_thm_4_1()
    gate6_kernel_peeling()
    print("\nALL 6 GATES PASSED (exit 0).")
