#!/usr/bin/env python3
"""
Exact-Fraction verification suite for Lane 24 (scratch/sqk-lane-alpha2-f1m):
  1. Theorem 1: Unconditional General Bipartite KP-Break Quadratic LQK
     (closing the final source-in-D[S] / Case 2 gap via Iterative A_src/B_src Absorption).
  2. Theorem 2 & Lemma 1: King-Lifting Criterion for in-domination-free alpha(D)<=2
     and Star-Forest-Complement (G_bar = disjoint union of K_{1,r_i}) Quadratic LQK.
  3. Sharpness Certificate G7: 7-vertex in-domination-free co-bipartite alpha(D)=2
     digraph where vertex 0 has 0 valid M(0)-lifts and is absent from Q(D) and F_1^M(D),
     yet F_1^M(D) admits an explicit Quadratic Handshaking assignment.
  4. Explicit 8-vertex Case 2 Bipartite KP-Break example where NO single QK covers N^+[B],
     verified solved by our Iterative Absorption Handshaking assignment.
"""
import random
from fractions import Fraction


def nplus_closed(out, mask):
    res = mask
    m = mask
    while m:
        lb = m & -m
        res |= out[lb.bit_length() - 1]
        m ^= lb
    return res


def npp_closed(out, mask):
    return nplus_closed(out, nplus_closed(out, mask))


def is_qk_sub(out, mask, sub):
    if (mask & sub) != mask:
        return False
    m = mask
    while m:
        lb = m & -m
        if out[lb.bit_length() - 1] & mask:
            return False
        m ^= lb
    d1 = mask | (nplus_closed(out, mask) & sub)
    d2 = d1 | (nplus_closed(out, d1) & sub)
    return d2 == sub


def is_qk(n, out, mask):
    return is_qk_sub(out, mask, (1 << n) - 1)


def is_indom_free(n, out, in_adj):
    for w in range(n):
        for v in range(n):
            if (out[w] & (1 << v)) and (in_adj[w] & ~in_adj[v]) == 0:
                return False
    return True


def is_alpha2(n, out, in_adj):
    all_m = (1 << n) - 1
    for v in range(n):
        mv = all_m & ~(out[v] | in_adj[v] | (1 << v))
        m = mv
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if (mv & ~lb) & ~(out[u] | in_adj[u]):
                return False
            m ^= lb
    return True


def rhs_qlqk(f):
    return Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f)


def eval_cov(n, out, q_mask, f):
    c = nplus_closed(out, q_mask)
    return sum(f[i] for i in range(n) if c & (1 << i))


def rand_simplex(n, rng):
    raw = [rng.randint(0, 5) for _ in range(n)]
    if sum(raw) == 0:
        raw[0] = 1
    s = sum(raw)
    return [Fraction(x, s) for x in raw]


# ---------------------------------------------------------------------------
# 1. Theorem 1: Unconditional General Bipartite KP-Break Quadratic LQK
# ---------------------------------------------------------------------------
def find_bipartite_1kernel(out, sub_mask, A_mask):
    K = 0
    rem = sub_mask
    while rem:
        srcs = 0
        m = rem
        while m:
            lb = m & -m
            has_in = False
            r = rem
            while r:
                lb2 = r & -r
                if out[lb2.bit_length() - 1] & lb:
                    has_in = True
                    break
                r ^= lb2
            if not has_in:
                srcs |= lb
            m ^= lb
        if srcs == 0:
            K |= (A_mask & rem)
            break
        K |= srcs
        rem &= ~nplus_closed(out, srcs)
    assert (K & sub_mask) == K
    assert (nplus_closed(out, K) & sub_mask) == sub_mask
    return K


def find_1kernel_containing(out, S_mask, A_mask, B_mask, x):
    K_forced = 0
    rem = S_mask
    while rem:
        srcs = 0
        m = rem
        while m:
            lb = m & -m
            has_in = False
            r = rem
            while r:
                lb2 = r & -r
                if out[lb2.bit_length() - 1] & lb:
                    has_in = True
                    break
                r ^= lb2
            if not has_in:
                srcs |= lb
            m ^= lb
        if srcs == 0:
            break
        K_forced |= srcs
        rem &= ~nplus_closed(out, srcs)
    K_A = K_forced | (A_mask & rem)
    K_B = K_forced | (B_mask & rem)
    if K_A & (1 << x):
        return K_A
    if K_B & (1 << x):
        return K_B
    return None


def build_bipartite_handshaking(n, out, in_adj, A_mask, B_mask, T_mask):
    all_m = (1 << n) - 1
    S_mask = A_mask | B_mask
    Q_T = {}
    for t in range(n):
        if T_mask & (1 << t):
            mt = all_m & ~(out[t] | in_adj[t] | (1 << t))
            assert (mt & T_mask) == 0
            at = find_bipartite_1kernel(out, mt, A_mask)
            qt = (1 << t) | at
            assert is_qk(n, out, qt)
            Q_T[t] = qt

    def lift_S_ind(I):
        npp = npp_closed(out, I)
        missed_T = T_mask & ~npp
        if missed_T:
            v = (missed_T & -missed_T).bit_length() - 1
            assert (nplus_closed(out, Q_T[v]) & nplus_closed(out, I)) == nplus_closed(out, I)
            return Q_T[v]
        assert is_qk(n, out, I)
        return I

    K0 = find_bipartite_1kernel(out, S_mask, A_mask)
    Q_K0 = lift_S_ind(K0)

    def absorb_class(C_mask, opp_mask):
        opp_src = 0
        for u in range(n):
            if (opp_mask & (1 << u)) and (in_adj[u] & C_mask) == 0:
                opp_src |= (1 << u)
        U = 0
        while True:
            nplus_U = nplus_closed(out, U) & C_mask
            Qk = (C_mask & ~nplus_U) | U
            npp = npp_closed(out, Qk)
            missed_T = T_mask & ~npp
            if missed_T:
                v = (missed_T & -missed_T).bit_length() - 1
                return U, Q_T[v]
            W = opp_src & ~npp
            if W == 0:
                assert is_qk(n, out, Qk)
                return U, Qk
            U |= W

    U_B, Q_B_fin = absorb_class(B_mask, A_mask)
    U_A, Q_A_fin = absorb_class(A_mask, B_mask)
    nplus_UB = nplus_closed(out, U_B) & B_mask
    nplus_UA = nplus_closed(out, U_A) & A_mask

    assign = {}
    for x in range(n):
        if T_mask & (1 << x):
            assign[x] = Q_T[x]
        else:
            Kx = find_1kernel_containing(out, S_mask, A_mask, B_mask, x)
            if Kx is not None:
                assign[x] = lift_S_ind(Kx)
            elif B_mask & (1 << x):
                assign[x] = Q_K0 if (nplus_UB & (1 << x)) else Q_B_fin
            else:
                assign[x] = Q_K0 if (nplus_UA & (1 << x)) else Q_A_fin

    covs = {x: nplus_closed(out, assign[x]) for x in range(n)}
    for x in range(n):
        assert covs[x] & (1 << x)
        for y in range(x + 1, n):
            assert (covs[x] & (1 << y)) or (covs[y] & (1 << x))
    return assign


def solve_general_bipartite_kp_break(n, out, in_adj, A_mask, B_mask, T_mask, f):
    """Full unconditional recursive solver (Source-IS + In-Domination + Iterative Absorption)."""
    if n == 0:
        return 0
    if n == 1:
        return 1
    # Reduction 1: Source-IS deletion
    srcs = [v for v in range(n) if in_adj[v] == 0]
    if srcs:
        src_mask = 0
        for v in srcs:
            src_mask |= (1 << v)
        del_mask = nplus_closed(out, src_mask)
        rem = [v for v in range(n) if not (del_mask & (1 << v))]
        if not rem:
            assert is_qk(n, out, src_mask)
            return src_mask
        # Check if f(rem) == 0
        f_rem_sum = sum(f[v] for v in rem)
        idx = {v: i for i, v in enumerate(rem)}
        m = len(rem)
        out2 = [0] * m
        in2 = [0] * m
        A2 = B2 = T2 = 0
        for v in rem:
            iv = idx[v]
            if A_mask & (1 << v): A2 |= (1 << iv)
            if B_mask & (1 << v): B2 |= (1 << iv)
            if T_mask & (1 << v): T2 |= (1 << iv)
            for u in rem:
                if out[v] & (1 << u):
                    out2[iv] |= (1 << idx[u])
                    in2[idx[u]] |= (1 << iv)
        f2 = [f[v] / f_rem_sum for v in rem] if f_rem_sum > 0 else [Fraction(1, m)] * m
        q2 = solve_general_bipartite_kp_break(m, out2, in2, A2, B2, T2, f2)
        q = src_mask
        for i, v in enumerate(rem):
            if q2 & (1 << i):
                q |= (1 << v)
        assert is_qk(n, out, q)
        return q

    # Reduction 2: In-domination weight transfer (w -> v, N^-(w) <= N^-(v) => delete v, f'(w)=f(w)+f(v))
    for w in range(n):
        for v in range(n):
            if (out[w] & (1 << v)) and (in_adj[w] & ~in_adj[v]) == 0:
                rem = [u for u in range(n) if u != v]
                idx = {u: i for i, u in enumerate(rem)}
                m = len(rem)
                out2 = [0] * m
                in2 = [0] * m
                A2 = B2 = T2 = 0
                f2 = [Fraction(0)] * m
                for u in rem:
                    iu = idx[u]
                    f2[iu] = f[u] + (f[v] if u == w else Fraction(0))
                    if A_mask & (1 << u): A2 |= (1 << iu)
                    if B_mask & (1 << u): B2 |= (1 << iu)
                    if T_mask & (1 << u): T2 |= (1 << iu)
                    for z in rem:
                        if out[u] & (1 << z):
                            out2[iu] |= (1 << idx[z])
                            in2[idx[z]] |= (1 << iu)
                q2 = solve_general_bipartite_kp_break(m, out2, in2, A2, B2, T2, f2)
                q = 0
                for i, u in enumerate(rem):
                    if q2 & (1 << i):
                        q |= (1 << u)
                assert is_qk(n, out, q)
                return q

    # Base core: source-free and in-domination-free! Use Iterative Absorption Handshaking!
    assign = build_bipartite_handshaking(n, out, in_adj, A_mask, B_mask, T_mask)
    best_q = max(set(assign.values()), key=lambda q: eval_cov(n, out, q, f))
    return best_q


def verify_theorem1():
    rng = random.Random(202601)
    checks = 0
    for trial in range(250):
        nA = rng.randint(2, 4)
        nB = rng.randint(2, 4)
        nT = rng.randint(2, 4)
        n = nA + nB + nT
        A_mask = (1 << nA) - 1
        B_mask = ((1 << nB) - 1) << nA
        T_mask = ((1 << nT) - 1) << (nA + nB)
        out = [0] * n
        in_adj = [0] * n
        def add(u, v):
            out[u] |= (1 << v)
            in_adj[v] |= (1 << u)
        for a in range(nA):
            for b in range(nA, nA + nB):
                if a == 0:
                    if rng.random() < 0.5: add(a, b)
                elif trial % 2 == 0 and b == nA:
                    if rng.random() < 0.5: add(b, a)
                else:
                    r = rng.randint(0, 3)
                    if r == 0: add(a, b)
                    elif r == 1: add(b, a)
                    elif r == 2 and rng.random() < 0.2: add(a, b); add(b, a)
        for i in range(nA + nB, n):
            for j in range(i + 1, n):
                r = rng.randint(0, 4)
                if r < 2: add(i, j)
                elif r < 4: add(j, i)
                else: add(i, j); add(j, i)
        for s in range(nA + nB):
            for t in range(nA + nB, n):
                r = rng.randint(0, 3)
                if r == 0: add(s, t)
                elif r == 1: add(t, s)
                elif r == 2 and rng.random() < 0.15: add(s, t); add(t, s)
        for _ in range(5):
            f = rand_simplex(n, rng)
            q = solve_general_bipartite_kp_break(n, out, in_adj, A_mask, B_mask, T_mask, f)
            assert is_qk(n, out, q)
            val = eval_cov(n, out, q, f)
            rhs = rhs_qlqk(f)
            assert val >= rhs, f"Theorem 1 failed: {val} < {rhs}"
            checks += 1
    print(f"[PASS] Theorem 1 (Unconditional General Bipartite KP-Break Quadratic LQK): 250 instances, {checks} exact Fraction checks.")


# ---------------------------------------------------------------------------
# 2. Theorem 2: Star-Forest-Complement (G_bar = disjoint union of K_{1,r_i})
# ---------------------------------------------------------------------------
def verify_theorem2():
    rng = random.Random(202602)
    checks = 0
    tested = 0
    for trial in range(5000):
        if tested >= 100:
            break
        # Build star forest complement with 1 or 2 stars of sizes r in {3, 4, 5} (non-KP semicomplete M(v)!)
        stars = [rng.randint(3, 5)]
        if trial % 2 == 0:
            stars.append(rng.randint(2, 4))
        n = sum(1 + r for r in stars) + rng.randint(0, 2)
        nonedge = [[False] * n for _ in range(n)]
        cur = 0
        for r in stars:
            center = cur
            for i in range(1, r + 1):
                nonedge[center][center + i] = nonedge[center + i][center] = True
            cur += 1 + r
        out = [0] * n
        in_adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if nonedge[i][j]:
                    continue
                r = rng.randint(0, 4)
                if r < 2:
                    out[i] |= (1 << j); in_adj[j] |= (1 << i)
                elif r < 4:
                    out[j] |= (1 << i); in_adj[i] |= (1 << j)
                else:
                    out[i] |= (1 << j); in_adj[j] |= (1 << i)
                    out[j] |= (1 << i); in_adj[i] |= (1 << j)
        assert is_alpha2(n, out, in_adj)
        if not is_indom_free(n, out, in_adj):
            continue
        tested += 1
        all_m = (1 << n) - 1
        # Verify Lemma 1: EVERY vertex v has EVERY king u of D[M(v)] lifting to {v, u} in Q(D)!
        f1m_by_v = {}
        for v in range(n):
            mv = all_m & ~(out[v] | in_adj[v] | (1 << v))
            if mv == 0:
                assert is_qk(n, out, 1 << v)
                f1m_by_v[v] = [1 << v]
            else:
                lifts = []
                for u in range(n):
                    if (mv & (1 << u)) and is_qk_sub(out, 1 << u, mv):
                        q = (1 << v) | (1 << u)
                        assert is_qk(n, out, q), "Star-forest King-Lifting failed!"
                        lifts.append(q)
                assert len(lifts) >= 1
                f1m_by_v[v] = lifts
        for _ in range(5):
            f = rand_simplex(n, rng)
            # Verify Exp(f)-Clock Handshaking Bridge term-for-term!
            avg = Fraction(0)
            for v in range(n):
                best_v = max(eval_cov(n, out, q, f) for q in f1m_by_v[v])
                avg += f[v] * best_v
            digon_surplus = Fraction(1, 2) * sum(
                f[u] * f[w] for u in range(n) for w in range(u + 1, n)
                if (out[u] & (1 << w)) and (out[w] & (1 << u))
            ) * 2  # each unordered digon {u,w} contributes f(u)f(w) to 2*(1/2)
            # Note: Lane 19 Theorem 2 sum is over ordered pairs u<->w divided by 2 = sum_{u<w} f(u)f(w)
            digon_surplus = sum(
                f[u] * f[w] for u in range(n) for w in range(u + 1, n)
                if (out[u] & (1 << w)) and (out[w] & (1 << u))
            )
            mv_surplus = Fraction(0)
            for v in range(n):
                mv = all_m & ~(out[v] | in_adj[v] | (1 << v))
                fmv = sum(f[u] for u in range(n) if mv & (1 << u))
                if fmv > 0:
                    l2mv = sum(f[u] * f[u] for u in range(n) if mv & (1 << u))
                    mv_surplus += Fraction(1, 2) * f[v] * l2mv / fmv
            target = rhs_qlqk(f) + digon_surplus + mv_surplus
            assert avg >= target, f"Theorem 2 bridge failed: {avg} < {target}"
            checks += 1
    print(f"[PASS] Theorem 2 (Star-Forest-Complement alpha(D)<=2 Quadratic LQK + Exp(f)-Clock Bridge): {tested} indom-free digraphs, {checks} exact Fraction checks.")


# ---------------------------------------------------------------------------
# 3. Sharpness Certificate G7 (7-vertex in-domination-free co-bipartite alpha(D)=2)
# ---------------------------------------------------------------------------
def verify_g7():
    n = 7
    edges = [
        (1, 0), (2, 0), (3, 0),
        (1, 2), (2, 3), (3, 1),
        (4, 5), (5, 6), (6, 4),
        (4, 1), (5, 2), (6, 3),
    ]
    out = [0] * n
    in_adj = [0] * n
    for u, v in edges:
        out[u] |= (1 << v)
        in_adj[v] |= (1 << u)
    assert is_alpha2(n, out, in_adj)
    assert is_indom_free(n, out, in_adj)
    # Enumerate all QKs and F_1^M(D)
    all_m = (1 << n) - 1
    qks = []
    for v in range(n):
        if is_qk(n, out, 1 << v):
            qks.append(1 << v)
    for u in range(n):
        for v in range(u + 1, n):
            if not ((out[u] | in_adj[u]) & (1 << v)) and is_qk(n, out, (1 << u) | (1 << v)):
                qks.append((1 << u) | (1 << v))
    f1m = set()
    for v in range(n):
        mv = all_m & ~(out[v] | in_adj[v] | (1 << v))
        for u in range(n):
            if (mv & (1 << u)) and is_qk_sub(out, 1 << u, mv) and is_qk(n, out, (1 << v) | (1 << u)):
                f1m.add((1 << v) | (1 << u))
    assert len(qks) == 6 and len(f1m) == 6
    # Verify vertex 0 has 0 valid M(0)-lifts and appears in 0 QKs!
    assert all((q & 1) == 0 for q in qks)
    # Explicit F_1^M(D) Quadratic Handshaking assignment:
    # Q_0 = {1, 5}, Q_1 = {1, 5}, Q_2 = {2, 6}, Q_3 = {3, 4}, Q_4 = {3, 4}, Q_5 = {1, 5}, Q_6 = {2, 6}
    assign = {
        0: (1 << 1) | (1 << 5),
        1: (1 << 1) | (1 << 5),
        2: (1 << 2) | (1 << 6),
        3: (1 << 3) | (1 << 4),
        4: (1 << 3) | (1 << 4),
        5: (1 << 1) | (1 << 5),
        6: (1 << 2) | (1 << 6),
    }
    for x in range(n):
        assert assign[x] in f1m
        assert nplus_closed(out, assign[x]) & (1 << x)
        for y in range(x + 1, n):
            assert (nplus_closed(out, assign[x]) & (1 << y)) or (nplus_closed(out, assign[y]) & (1 << x))
    rng = random.Random(202603)
    for _ in range(20):
        f = rand_simplex(n, rng)
        best = max(eval_cov(n, out, q, f) for q in f1m)
        assert best >= rhs_qlqk(f)
    print("[PASS] Sharpness Certificate G7 (7v indom-free co-bipartite alpha=2): v=0 absent from Q(D)=F_1^M(D) (|Q|=6), explicit F_1^M handshaking + 20 exact Fraction checks.")


# ---------------------------------------------------------------------------
# 4. Explicit 8-vertex Case 2 Bipartite KP-Break example (no QK >= N^+[B])
# ---------------------------------------------------------------------------
def verify_case2_example():
    n = 8
    A_mask = 0b00000111  # {0, 1, 2}
    B_mask = 0b00111000  # {3, 4, 5}
    T_mask = 0b11000000  # {6, 7}
    edges = [
        (0, 3), (1, 4), (1, 5), (2, 3), (2, 7),
        (3, 1), (4, 6), (5, 2),
        (6, 1), (6, 2), (7, 0), (7, 5), (7, 6),
    ]
    out = [0] * n
    in_adj = [0] * n
    for u, v in edges:
        out[u] |= (1 << v)
        in_adj[v] |= (1 << u)
    assert all(in_adj[v] != 0 for v in range(n))
    assert is_indom_free(n, out, in_adj)
    # Verify B is NOT a QK (misses 0 in A_src) while T <= N^{++}[B]
    nppB = npp_closed(out, B_mask)
    assert (nppB & T_mask) == T_mask
    assert nppB == ((1 << n) - 1) ^ 1
    # Verify NO QK of D has N^+[Q] >= N^+[B]
    covB = nplus_closed(out, B_mask)
    for m in range(1, 1 << n):
        if is_qk(n, out, m):
            assert (nplus_closed(out, m) & covB) != covB
    # Verify our Iterative Absorption Handshaking succeeds!
    assign = build_bipartite_handshaking(n, out, in_adj, A_mask, B_mask, T_mask)
    rng = random.Random(202604)
    for _ in range(25):
        f = rand_simplex(n, rng)
        best = max(eval_cov(n, out, q, f) for q in set(assign.values()))
        assert best >= rhs_qlqk(f)
    print("[PASS] 8-vertex Case 2 Bipartite KP-Break witness (no QK dominates N^+[B]): Iterative Absorption Handshaking + 25 exact Fraction checks.")


if __name__ == "__main__":
    verify_theorem1()
    verify_theorem2()
    verify_g7()
    verify_case2_example()
    print("ALL VERIFICATIONS PASSED!")
