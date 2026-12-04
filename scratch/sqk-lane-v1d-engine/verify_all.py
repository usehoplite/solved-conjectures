#!/usr/bin/env python3
"""
Exact integer / Fraction verification suite for SQK Lane 61:
V1D-SQK Essential-N+(t) Pair-Deletion Engine & Sharp Refutations / Theorems on
General, SC Oriented, Unblocked, 2-KP (2-Acyclic), 1-KP, and Cograph Digraphs.
"""
from fractions import Fraction
import random


def get_in(n, out):
    in_m = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_m[v] |= (1 << u)
            m ^= lsb
    return in_m


def reach1(n, out, mask):
    d1 = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        d1 |= out[u]
        m ^= lsb
    return mask | d1


def reach2(n, out, mask):
    d1 = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        d1 |= out[u]
        m ^= lsb
    d2 = 0
    m = d1
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        d2 |= out[u]
        m ^= lsb
    return mask | d1 | d2


def is_source_free(n, out):
    in_m = get_in(n, out)
    return all(in_m[v] != 0 for v in range(n))


def is_oriented(n, out):
    for u in range(n):
        for v in range(n):
            if ((out[u] >> v) & 1) and ((out[v] >> u) & 1):
                return False
    return True


def is_strongly_connected(n, out):
    in_m = get_in(n, out)
    def bfs(adj, start):
        vis = {start}
        q = [start]
        while q:
            u = q.pop()
            m = adj[u]
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                if v not in vis:
                    vis.add(v)
                    q.append(v)
                m ^= lsb
        return len(vis) == n
    return bfs(out, 0) and bfs(in_m, 0)


def is_unblocked(n, out):
    in_m = get_in(n, out)
    for u in range(n):
        if in_m[u] & ~reach2(n, out, 1 << u):
            return False
    return True


def is_acyclic_induced(n, out, subset_mask):
    """Exact Kahn topological sort verifying D[subset_mask] is acyclic (hence 1-KP)."""
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    indeg = {v: 0 for v in verts}
    for u in verts:
        for v in verts:
            if (out[u] >> v) & 1:
                indeg[v] += 1
    q = [v for v in verts if indeg[v] == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        for v in verts:
            if (out[u] >> v) & 1:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(verts)


def exact_min_v1d_qk_core_leaf(n, out, core_size, t):
    """
    Exact enumeration of ALL V1D-QKs at t when vertices core_size..n-1 are non-mutually-2-dominating leaves
    (verified explicitly inside this function!).
    Returns (min_size, num_min_qks, min_qk_list).
    """
    full = (1 << n) - 1
    core_mask = (1 << core_size) - 1
    leaf_mask = full ^ core_mask
    in_m = get_in(n, out)
    in_t = in_m[t] | (1 << t)

    # Verify explicitly that NO leaf 2-dominates any other leaf AND no leaf 1-dominates t!
    for u in range(core_size, n):
        assert not ((in_t >> u) & 1), f"leaf {u} in N^-[t]!"
        r2u = reach2(n, out, 1 << u) & ~(1 << u)
        assert (r2u & leaf_mask) == 0, f"leaf {u} 2-dominates another leaf!"

    min_sz = n + 1
    best_qs = []
    for mask in range(1, 1 << core_size):
        if not (mask & in_t):
            continue
        # independent in core
        if any(((mask >> u) & 1) and (out[u] & mask) for u in range(core_size)):
            continue
        r2 = reach2(n, out, mask)
        unc_leaves = leaf_mask & ~r2
        full_q = mask | unc_leaves
        # Check independence of full_q
        if any(((full_q >> u) & 1) and (out[u] & full_q) for u in range(n)):
            continue
        # Check 2-domination of full_q
        if reach2(n, out, full_q) != full:
            continue
        # Check 1-domination of t
        assert (reach1(n, out, full_q) >> t) & 1
        sz = full_q.bit_count()
        if sz < min_sz:
            min_sz = sz
            best_qs = [full_q]
        elif sz == min_sz:
            best_qs.append(full_q)
    return min_sz, len(best_qs), best_qs


# =====================================================================
# SUITE 1: Exact Refutation of Integral V1D-SQK (Oriented 2-Acyclic/2-KP
#          & Strongly Connected Oriented 2-Acyclic/2-KP)
# =====================================================================
def build_d_sink(r, s):
    # 0=t, 1=a, 2,3,4=C3 (b1,b2,b3), 5..5+r-1=A, 5+r..5+r+3s-1=B
    n = 5 + r + 3 * s
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(0, 1)
    for b in [2, 3, 4]:
        add(1, b); add(b, 0)
    add(2, 3); add(3, 4); add(4, 2)
    for j in range(r):
        add(1, 5 + j)
    for i, b in enumerate([2, 3, 4]):
        for j in range(s):
            add(b, 5 + r + i * s + j)
    return n, out


def build_d_sc(r, s):
    # 0=t, 1=a, 2,3,4=C3, 5=z, 6..6+r-1=A, 6+r..6+r+3s-1=B
    n = 6 + r + 3 * s
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(0, 1); add(0, 5)
    for b in [2, 3, 4]:
        add(1, b); add(b, 0)
    add(2, 3); add(3, 4); add(4, 2)
    add(5, 1)
    for j in range(r):
        v = 6 + j
        add(1, v); add(v, 5)
    for i, b in enumerate([2, 3, 4]):
        for j in range(s):
            v = 6 + r + i * s + j
            add(b, v); add(v, 5)
    return n, out


def build_d_unb1(r, s):
    # 0=t, 1=a, 2,3,4=C3, 5=z (single aux for both A and B!), 6..6+r-1=A, 6+r..6+r+3s-1=B
    n = 6 + r + 3 * s
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(0, 1); add(0, 5)
    for b in [2, 3, 4]:
        add(1, b); add(b, 0); add(b, 5); add(5, b)
    add(2, 3); add(3, 4); add(4, 2)
    add(5, 1)
    for j in range(r):
        v = 6 + j
        add(1, v); add(v, 5)
    for i, b in enumerate([2, 3, 4]):
        for j in range(s):
            v = 6 + r + i * s + j
            add(b, v); add(v, 5)
    return n, out


def build_d_tour_sink(m_half, s):
    """Regular tournament T_{2m+1} core + sink leaves: asymptotic ratio -> (2m+1)/(3m+2) -> 2/3."""
    k = 2 * m_half + 1
    r = (m_half + 1) * s
    # 0=t, 1=a, 2..k+1 = T_k, then r leaves of a, then k*s leaves of T_k
    n = 2 + k + r + k * s
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(0, 1)
    for i in range(k):
        b = 2 + i
        add(1, b); add(b, 0)
        for d in range(1, m_half + 1):
            add(b, 2 + ((i + d) % k))
    for j in range(r):
        add(1, 2 + k + j)
    for i in range(k):
        for j in range(s):
            add(2 + i, 2 + k + r + i * s + j)
    return n, out, 2 + k


def suite_1_integral_v1d_refutations():
    # 1a. D_sink(8, 4) (n=25, oriented, sf, 2-acyclic / 2-KP)
    n, out = build_d_sink(8, 4)
    assert n == 25 and is_source_free(n, out) and is_oriented(n, out)
    # Verify 2-acyclic (dichromatic number 2 => 2-KP): V2 = {1, 3, 4}, V1 = rest
    v2_mask = (1 << 1) | (1 << 3) | (1 << 4)
    v1_mask = ((1 << n) - 1) ^ v2_mask
    assert is_acyclic_induced(n, out, v1_mask) and is_acyclic_induced(n, out, v2_mask)
    min_sz, cnt, _ = exact_min_v1d_qk_core_leaf(n, out, 5, 0)
    assert min_sz == 13 and min_sz > n // 2
    # Check gamma_QK(D_sink(8,4)) = 1 via {1}
    assert reach2(n, out, 1 << 1) == (1 << n) - 1
    print(f"[PASS] Suite 1a: D_sink(8,4) n=25 (oriented, sf, 2-acyclic/2-KP): min V1D-QK(t=0) = {min_sz} > {n//2} (gamma_QK=1)")

    # 1b. D_sc(10, 5) (n=31, SC oriented, 0 sinks, 0 digons, 2-acyclic / 2-KP)
    n, out = build_d_sc(10, 5)
    assert n == 31 and is_source_free(n, out) and is_oriented(n, out) and is_strongly_connected(n, out)
    v2_mask = (1 << 1) | (1 << 3) | (1 << 4) | (1 << 5)
    v1_mask = ((1 << n) - 1) ^ v2_mask
    assert is_acyclic_induced(n, out, v1_mask) and is_acyclic_induced(n, out, v2_mask)
    min_sz, cnt, _ = exact_min_v1d_qk_core_leaf(n, out, 6, 0)
    assert min_sz == 16 and min_sz > n // 2
    print(f"[PASS] Suite 1b: D_sc(10,5) n=31 (SC, oriented, 0 sinks, 2-acyclic/2-KP): min V1D-QK(t=0) = {min_sz} > {n//2}")

    # 1c. D_unb1(10, 5) (n=31, SC, 100% UNBLOCKED!)
    n, out = build_d_unb1(10, 5)
    assert n == 31 and is_source_free(n, out) and is_strongly_connected(n, out) and is_unblocked(n, out)
    min_sz, cnt, _ = exact_min_v1d_qk_core_leaf(n, out, 6, 0)
    assert min_sz == 16 and min_sz > n // 2
    print(f"[PASS] Suite 1c: D_unb1(10,5) n=31 (SC, 100% unblocked): min V1D-QK(t=0) = {min_sz} > {n//2}")

    # 1d. Regular tournament T_5 (m=2, s=3 -> n=31, min=16>15; s=6 -> n=55, min=31>27, ratio 31/55 = 0.5636)
    #     and T_7 (m=3, s=3 -> n=42, min=22>21; ratio -> 7/11 = 0.6363)
    n5, out5, c5 = build_d_tour_sink(2, 3)
    assert is_source_free(n5, out5) and is_oriented(n5, out5)
    ms5, _, _ = exact_min_v1d_qk_core_leaf(n5, out5, c5, 0)
    assert n5 == 31 and ms5 == 16 and ms5 > n5 // 2
    n7, out7, c7 = build_d_tour_sink(3, 3)
    assert is_source_free(n7, out7) and is_oriented(n7, out7)
    ms7, _, _ = exact_min_v1d_qk_core_leaf(n7, out7, c7, 0)
    assert n7 == 42 and ms7 == 22 and ms7 > n7 // 2
    print(f"[PASS] Suite 1d: Regular tournament families: T_5(s=3) n={n5} min={ms5}>{n5//2}; T_7(s=3) n={n7} min={ms7}>{n7//2} (asymp -> 2/3)")


# =====================================================================
# SUITE 2: Exact Fractional V1D-FSQK Refutation on 9-Vertex Unblocked D_9
# =====================================================================
def suite_2_unblocked_v1d_fsqk():
    n = 9
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(0, 1)
    for u, v in [(2, 3), (3, 4), (4, 2)]: add(u, v)
    for b in [2, 3, 4]:
        add(b, 0); add(1, b)
    for u in range(1, 5):
        add(u, u + 4); add(u + 4, u)
    assert is_source_free(n, out) and is_strongly_connected(n, out) and is_unblocked(n, out)
    in_m = get_in(n, out)
    in_t = in_m[0] | 1
    full = (1 << n) - 1
    v1d_qks = []
    for mask in range(1, 1 << n):
        if not (mask & in_t): continue
        if any(((mask >> u) & 1) and (out[u] & mask) for u in range(n)): continue
        if reach2(n, out, mask) == full:
            v1d_qks.append(mask)
    w_dual = {5: Fraction(2, 5), 6: Fraction(1, 5), 7: Fraction(1, 5), 8: Fraction(1, 5)}
    assert sum(w_dual.values()) == 1
    min_dual = min(sum(w_dual.get(v, Fraction(0)) for v in range(n) if (q >> v) & 1) for q in v1d_qks)
    primal = [
        ((1<<0)|(1<<6)|(1<<7)|(1<<8), Fraction(2, 5)),
        ((1<<2)|(1<<5)|(1<<8), Fraction(1, 5)),
        ((1<<3)|(1<<5)|(1<<6), Fraction(1, 5)),
        ((1<<4)|(1<<5)|(1<<7), Fraction(1, 5)),
    ]
    assert sum(p for _, p in primal) == 1
    for q, _ in primal:
        assert q in v1d_qks
    max_primal = max(sum(p for q, p in primal if (q >> v) & 1) for v in range(n))
    assert min_dual == Fraction(3, 5) and max_primal == Fraction(3, 5)
    print(f"[PASS] Suite 2: Unblocked SC D_9 (n=9): exact val_V1D_FSQK(D_9, 0) = {min_dual} = {max_primal} > 1/2 (|V1D-QKs|={len(v1d_qks)})")


# =====================================================================
# SUITE 3: Unconditional Positive Theorems Verification
#   - Theorem 2.1: Universal Pair 1-Domination (2-Target CL)
#   - Theorem 2.2: Universal V2-Dominator Join Theorem
#   - Theorem 2.3: Unconditional V1D-SQK for ALL 1-KP Digraphs
# =====================================================================
def cl_any(n, out, mask):
    if mask == 0:
        return 0
    v = (mask & -mask).bit_length() - 1
    rem = mask & ~((1 << v) | out[v])
    q = cl_any(n, out, rem)
    m = q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if (out[u] >> v) & 1:
            return q
        m ^= lsb
    return q | (1 << v)


def pair_1dom_qk(n, out, u, v):
    """Constructive 6-line proof of Theorem 2.1: returns Q in Q(D) with {u, v} subset N^+[Q]."""
    if (out[v] >> u) & 1 and not ((out[u] >> v) & 1):
        u, v = v, u # WLOG if adjacent, u -> v
    full = (1 << n) - 1
    rem = full & ~((1 << u) | out[u] | (1 << v) | out[v])
    q0 = cl_any(n, out, rem)
    in_m = get_in(n, out)
    if (q0 & in_m[u]) == 0:
        q = q0 | (1 << u)
        # if u -> v, then v is already 1-dominated; if non-adjacent, check v too!
        if not ((out[u] >> v) & 1) and (q & in_m[v]) == 0:
            q |= (1 << v)
        return q
    else:
        q = q0
        if (q & in_m[v]) == 0:
            q |= (1 << v)
        return q


def suite_3_positive_theorems():
    random.seed(2026)
    # 3a. Theorem 2.1 (Universal Pair 1-Domination) on 500 random digraphs (incl. digons & sources!)
    checks_pair = 0
    for _ in range(500):
        n = random.randint(2, 9)
        out = [0] * n
        p = random.uniform(0.15, 0.75)
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < p:
                    out[u] |= (1 << v)
        u, v = random.sample(range(n), 2)
        q = pair_1dom_qk(n, out, u, v)
        # verify Q is a QK of D and {u, v} subset N^+[Q]
        assert not any(((q >> x) & 1) and (out[x] & q) for x in range(n))
        assert reach2(n, out, q) == (1 << n) - 1
        r1 = reach1(n, out, q)
        assert ((r1 >> u) & 1) and ((r1 >> v) & 1)
        checks_pair += 1
    print(f"[PASS] Suite 3a: Theorem 2.1 (Universal Pair 1-Domination) constructively verified on {checks_pair} digraphs (incl. digons & sources)")

    # 3b. Theorem 2.2 (Universal V2-Dominator Join Theorem) on 300 complete joins with D_dom != empty
    checks_join = 0
    for _ in range(300):
        n1 = random.randint(2, 6)
        n2 = random.randint(1, n1)
        n = n1 + n2
        out = [0] * n
        for u in range(n1):
            for v in range(n1):
                if u != v and random.random() < 0.35: out[u] |= (1 << v)
        for u in range(n1, n):
            for v in range(n1, n):
                if u != v and random.random() < 0.45: out[u] |= (1 << v)
        # Force vertex n1 (v0) to dominate all of V1!
        for u in range(n1):
            out[n1] |= (1 << u)
            if random.random() < 0.25: out[u] |= (1 << n1)
        for u in range(n1):
            for v in range(n1 + 1, n):
                r = random.random()
                if r < 0.2: out[u] |= (1 << v); out[v] |= (1 << u)
                elif r < 0.6: out[u] |= (1 << v)
                else: out[v] |= (1 << u)
        v1_mask = (1 << n1) - 1
        d_dom = [v for v in range(n1, n) if (out[v] & v1_mask) == v1_mask]
        assert d_dom
        # Constructive proof for EVERY t in V(D):
        for t in range(n):
            if t < n1:
                dom_mask = sum(1 << v for v in d_dom)
                q = cl_any(n, out, dom_mask)
            else:
                # Pair 1-dom on D2 with (d_dom[0], t)
                out2 = [(out[n1 + i] >> n1) for i in range(n2)]
                q2 = pair_1dom_qk(n2, out2, d_dom[0] - n1, t - n1) if d_dom[0] != t else cl_any(n2, out2, (1 << n2) - 1)
                # wait: if d_dom[0] == t, use cl_at_t on D2!
                if d_dom[0] == t:
                    ti = t - n1
                    rem = ((1 << n2) - 1) & ~((1 << ti) | out2[ti])
                    q2 = cl_any(n2, out2, rem)
                    in2 = get_in(n2, out2)
                    if (q2 & in2[ti]) == 0:
                        q2 |= (1 << ti)
                q = q2 << n1
            assert q.bit_count() <= n // 2
            assert not any(((q >> x) & 1) and (out[x] & q) for x in range(n))
            assert reach2(n, out, q) == (1 << n) - 1
            assert (reach1(n, out, q) >> t) & 1
        checks_join += 1
    print(f"[PASS] Suite 3b: Theorem 2.2 (Universal V2-Dominator Join) constructively verified on {checks_join} complete joins (all targets t)")

    # 3c. Theorem 2.3 (Unconditional V1D-SQK for ALL 1-KP digraphs) on 300 random source-free bipartite (1-KP) + digon-1-KP digraphs
    checks_1kp = 0
    for _ in range(300):
        n = random.randint(4, 10)
        # Generate random bipartite (hence 1-KP) source-free digraph with digons allowed
        a = random.randint(1, n - 1)
        out = [0] * n
        for u in range(a):
            for v in range(a, n):
                r = random.random()
                if r < 0.25: out[u] |= (1 << v); out[v] |= (1 << u)
                elif r < 0.62: out[u] |= (1 << v)
                else: out[v] |= (1 << u)
        if not is_source_free(n, out):
            continue
        # Use our exact 8-line 1-KP construction:
        # Take K = smaller side (or any out-kernel, e.g. side A if A is an out-kernel; in sf bipartite BOTH sides are out-kernels!)
        # Actually test with the LARGER side K = {a..n-1} to explicitly exercise the |K| > floor(n/2) branch!
        K_mask = ((1 << n) - 1) ^ ((1 << a) - 1) # side B
        if reach1(n, out, K_mask) != (1 << n) - 1:
            continue
        for t in range(n):
            if K_mask.bit_count() <= n // 2:
                q = K_mask
            else:
                W_mask = (((1 << n) - 1) ^ K_mask) | (1 << t)
                # Find an out-kernel of D[W_mask]: since W_mask = A u {t} (bipartite!),
                # if t in B, take Q = A if A has arc to t (always true since sf!), else A u {t} (never needed!)
                # More generally, compute an out-kernel of bipartite D[W_mask]
                A_mask = (1 << a) - 1
                if (t < a) or (reach1(n, out, A_mask) & (1 << t)):
                    q = A_mask
                else:
                    q = A_mask | (1 << t)
            assert q.bit_count() <= n // 2
            assert not any(((q >> x) & 1) and (out[x] & q) for x in range(n))
            assert reach2(n, out, q) == (1 << n) - 1
            assert (reach1(n, out, q) >> t) & 1
        checks_1kp += 1
    print(f"[PASS] Suite 3c: Theorem 2.3 (Unconditional 1-KP V1D-SQK) constructively verified on {checks_1kp} source-free 1-KP digraphs")


if __name__ == "__main__":
    suite_1_integral_v1d_refutations()
    suite_2_unblocked_v1d_fsqk()
    suite_3_positive_theorems()
    print("\nALL 3 VERIFICATION SUITES PASSED!")
