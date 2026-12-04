#!/usr/bin/env python3
"""Exact integer verification for Lane: Oriented Sink-Free Theorem 2.1+ & Lane 141 Thms 2.2-2.3 Audit."""

import random
import sys


class Digraph:
    def __init__(self, n):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n

    def add_arc(self, u, v):
        if u == v:
            return
        self.out[u] |= (1 << v)
        self.inn[v] |= (1 << u)

    def is_oriented(self):
        return all((self.out[i] & self.inn[i]) == 0 for i in range(self.n))

    def is_source_free(self):
        return all(self.inn[i] != 0 for i in range(self.n))

    def is_sink_free(self):
        return all(self.out[i] != 0 for i in range(self.n))

    def delta_plus(self):
        return max(self.out[i].bit_count() for i in range(self.n))

    def delta_minus(self):
        return max(self.inn[i].bit_count() for i in range(self.n))

    def num_arcs(self):
        return sum(self.out[i].bit_count() for i in range(self.n))

    def count_trans_out_arcs(self):
        cnt = 0
        for u in range(self.n):
            nu = self.out[u] | (1 << u)
            for v in range(self.n):
                if ((self.out[u] >> v) & 1) and self.inn[v].bit_count() >= 2:
                    if (self.out[v] & ~nu) == 0:
                        cnt += 1
        return cnt

    def is_valid_qk(self, Q_mask):
        # 1. Independence
        for u in range(self.n):
            if (Q_mask >> u) & 1:
                if self.out[u] & Q_mask:
                    return False
        # 2. 2-domination
        cov1 = Q_mask
        for u in range(self.n):
            if (Q_mask >> u) & 1:
                cov1 |= self.out[u]
        cov2 = cov1
        for u in range(self.n):
            if (cov1 >> u) & 1:
                cov2 |= self.out[u]
        all_mask = (1 << self.n) - 1
        return cov2 == all_mask


def make_G(k, m, L):
    n = k * m * (1 + L)
    D = Digraph(n)

    def hub(c, j):
        return c * m + j

    def leaf(c, j, t):
        return k * m + (c * m + j) * L + t

    for c in range(k):
        cn = (c + 1) % k
        for j in range(m):
            h = hub(c, j)
            for j2 in range(m):
                D.add_arc(h, hub(cn, j2))
            for t in range(L):
                lf = leaf(c, j, t)
                D.add_arc(h, lf)
                for j2 in range(m):
                    if j2 != j:
                        D.add_arc(lf, hub(c, j2))
    return D


def make_C5_2_hub_4leaves_prev():
    D = Digraph(25)
    for i in range(5):
        D.add_arc(i, (i + 1) % 5)
        D.add_arc(i, (i + 2) % 5)
        for k in range(4):
            lf = 5 + 4 * i + k
            D.add_arc(i, lf)
            D.add_arc(lf, (i + 4) % 5)
    return D


def peel_set(D, A_mask, pick_mode="first", rng=None):
    """Greedy peeling of J = D - (A u N^+(A)). Returns (NA, Q0, R0, S_iso, I_cov, H_mask)."""
    n = D.n
    all_mask = (1 << n) - 1
    NA = 0
    for u in range(n):
        if (A_mask >> u) & 1:
            NA |= D.out[u]
    NA &= ~A_mask
    J = all_mask & ~(A_mask | NA)

    SA = 0
    for u in range(n):
        if ((J >> u) & 1) and (D.inn[u] & J) == 0:
            SA |= (1 << u)

    Jrem = J
    Q0 = 0
    R0 = 0
    while True:
        cands = []
        for u in range(n):
            if ((Jrem >> u) & 1) and (D.inn[u] & Jrem) == 0 and (D.out[u] & Jrem) != 0:
                cands.append(u)
        if not cands:
            break
        if pick_mode == "first":
            pick = cands[0]
        elif pick_mode == "last":
            pick = cands[-1]
        elif pick_mode == "max_out":
            pick = max(cands, key=lambda u: (D.out[u] & Jrem).bit_count())
        elif pick_mode == "random":
            pick = rng.choice(cands)
        else:
            raise ValueError(pick_mode)
        rem = (1 << pick) | (D.out[pick] & Jrem)
        Q0 |= (1 << pick)
        R0 |= rem
        Jrem &= ~rem

    S_iso = 0
    I_cov = 0
    for u in range(n):
        if ((Jrem >> u) & 1) and (D.inn[u] & Jrem) == 0:
            assert (D.out[u] & Jrem) == 0
            if (SA >> u) & 1:
                S_iso |= (1 << u)
            else:
                I_cov |= (1 << u)
    H_mask = Jrem & ~(S_iso | I_cov)
    return NA, SA, Q0, R0, S_iso, I_cov, H_mask


def eval_thm21_plus(D, modes=("first", "last", "max_out")):
    parity = 1 if (D.n % 2 == 0) else 0
    min_weak = 10**9
    min_l139 = 10**9
    min_plus = 10**9
    for v in range(D.n):
        dv = D.out[v].bit_count()
        if dv == 0:
            continue
        for mode in modes:
            NA, Sv, Q0, R0, S_iso, I_cov, _ = peel_set(D, 1 << v, mode)
            q0 = Q0.bit_count()
            r0 = R0.bit_count()
            s_iso = S_iso.bit_count()
            i_cov = I_cov.bit_count()
            min_weak = min(min_weak, Sv.bit_count() - (dv + 2 + parity))
            min_l139 = min(min_l139, s_iso - (dv + 2 + (r0 - 2 * q0) + parity))
            min_plus = min(min_plus, s_iso - (dv + 2 + (r0 - 2 * q0) + i_cov + parity))
    return min_weak, min_l139, min_plus


def eval_u_plus(D):
    all_mask = (1 << D.n) - 1
    best = 10**9
    for v in range(D.n):
        dv = D.out[v].bit_count()
        if dv == 0:
            continue
        J = all_mask & ~(D.out[v] | (1 << v))
        sv = sum(1 for u in range(D.n) if ((J >> u) & 1) and (D.inn[u] & J) == 0)
        best = min(best, sv - dv)
    return best


def eval_2seed_thm23(D):
    n = D.n
    parity_even = 1 if (n % 2 == 0) else 0
    min_margin = 10**9
    checked_pairs = 0
    for u in range(n):
        for v in range(u + 1, n):
            if ((D.out[u] >> v) & 1) or ((D.out[v] >> u) & 1):
                continue
            checked_pairs += 1
            A_mask = (1 << u) | (1 << v)
            NA, SA, Q0, R0, S_iso, I_cov, _ = peel_set(D, A_mask, "first")
            na = NA.bit_count()
            q0 = Q0.bit_count()
            r0 = R0.bit_count()
            s_iso = S_iso.bit_count()
            i_cov = I_cov.bit_count()
            # Corrected base condition: Sigma >= k - 1[n even]
            sigma = na + s_iso + (r0 - 2 * q0) + i_cov
            assert sigma >= 2 - parity_even, f"Base condition failed on ({u},{v})"
            best_B = -10**9
            for bmask in (1, 2, 3):
                bsz = bmask.bit_count()
                N_kept = 0
                if not (bmask & 1):
                    N_kept |= D.out[u]
                if not (bmask & 2):
                    N_kept |= D.out[v]
                need_add = 0
                for s in range(n):
                    if ((S_iso >> s) & 1) and (D.inn[s] & N_kept) == 0:
                        need_add += 1
                lhs = need_add - (s_iso - need_add)
                rhs = na + 2 * bsz - 2 + 1 + (r0 - 2 * q0) + i_cov + parity_even
                best_B = max(best_B, lhs - rhs)
            min_margin = min(min_margin, best_B)
    return min_margin, checked_pairs


def find_small_qk_for_G(k, m, L):
    """Construct explicit small QK of G(k, m, L): all m hubs of layer 0 + 0 leaves?
    Wait: H_0 (size m) 1-dominates L_0 u H_1 and 2-dominates L_1 u H_2.
    For k=3, only L_2 is not yet 2-dominated! Adding H_0 (m vertices) leaves L_2;
    Wait: every leaf of L_2 points to H_2 (not H_0), and H_2 -> H_0!
    So H_0 u L_2? No, L_2 has 3L vertices, which is independent of H_0, size m + mL <= n/2!
    Even smaller: pick H_0 (m vertices) + L_{2,0} (L vertices) + ... wait: if we pick 1 leaf per hub of H_2?
    No, each leaf in L_2 is only 0-dominated by itself unless we pick H_2!
    Wait: can we pick H_0 (m) + L_2 (mL)? Size m(1+L) = n/3 <= floor(n/2)!
    Let's check independence: H_0 has no arcs inside H_0, L_2 has no arcs inside L_2,
    and there are NO arcs between H_0 and L_2 in either direction!
    2-domination: H_0 0-dom H_0, 1-dom L_0 u H_1, 2-dom L_1 u H_2; L_2 0-dom L_2!
    Size = m*(L+1) = n/3 <= floor(n/2)!"""
    Q = 0
    # H_0: indices 0 .. m-1
    for j in range(m):
        Q |= (1 << j)
    # L_2: layer c=2 leaves
    for j in range(m):
        for t in range(L):
            lf = k * m + (2 * m + j) * L + t
            Q |= (1 << lf)
    return Q


def find_any_qk_small(D, sub_mask):
    """Find a valid QK of induced subdigraph D[sub_mask] of size <= |sub_mask|//2 (for small graphs)."""
    verts = [i for i in range(D.n) if (sub_mask >> i) & 1]
    if not verts:
        return 0
    # Chvatal-Lovasz constructive QK (or exact search for small subgraphs)
    # For audit tests with n <= 12, exact backtracking guarantees finding a QK of size <= |V|//2 if one exists.
    k = len(verts)
    lim = k // 2
    best = [None]

    def dfs(idx, cur_mask, cur_cnt):
        if best[0] is not None:
            return
        if cur_cnt > lim:
            return
        if idx == k:
            # check 2-domination in sub_mask
            cov1 = cur_mask
            for u in verts:
                if (cur_mask >> u) & 1:
                    cov1 |= (D.out[u] & sub_mask)
            cov2 = cov1
            for u in verts:
                if (cov1 >> u) & 1:
                    cov2 |= (D.out[u] & sub_mask)
            if cov2 == sub_mask:
                best[0] = cur_mask
            return
        v = verts[idx]
        # Try including v if independent with cur_mask
        if ((D.out[v] | D.inn[v]) & cur_mask) == 0:
            dfs(idx + 1, cur_mask | (1 << v), cur_cnt + 1)
        dfs(idx + 1, cur_mask, cur_cnt)

    dfs(0, 0, 0)
    return best[0]


def suite1_oriented_sf_witnesses():
    print("=== Suite 1: Sharp Oriented Sink-Free Theorem 2.1+ & 2-Seed Witnesses ===")
    witnesses = [
        ("G(3,3,4)", 3, 3, 4, 0, -2, 5),
        ("G(3,5,2)", 3, 5, 2, 0, -2, 3),
        ("G(3,4,4)", 3, 4, 4, 2, 0, 8),
        ("G(3,3,6)", 3, 3, 6, 2, 0, 9),
    ]
    for name, k, m, L, exp_21, exp_2s, exp_u in witnesses:
        D = make_G(k, m, L)
        assert D.is_oriented(), f"{name} not oriented"
        assert D.is_sink_free(), f"{name} not sink-free"
        assert D.is_source_free(), f"{name} not source-free"
        assert D.count_trans_out_arcs() == 0, f"{name} has transitive-out arcs"
        w_m, l_m, p_m = eval_thm21_plus(D, ("first", "last", "max_out"))
        assert p_m == exp_21, f"{name} Thm2.1+ got {p_m}, expected {exp_21}"
        u_m = eval_u_plus(D)
        assert u_m == exp_u, f"{name} U+ got {u_m}, expected {exp_u}"
        s2_m, npairs = eval_2seed_thm23(D)
        assert s2_m == exp_2s, f"{name} 2-Seed got {s2_m}, expected {exp_2s}"
        Q = find_small_qk_for_G(k, m, L)
        assert D.is_valid_qk(Q), f"{name} QK invalid"
        assert Q.bit_count() == D.n // 3 <= D.n // 2
        print(f"  PASS {name}: n={D.n}, Delta+={D.delta_plus()}, Delta-={D.delta_minus()}, "
              f"0 digons, 0 trans-out, Thm2.1+={p_m}, 2-Seed={s2_m} ({npairs} pairs), "
              f"U+={u_m}, explicit QK size={Q.bit_count()}<={D.n // 2}")

    # Verify algebraic sharpness for G(k,m,L): (m-2)(L-1) >= 3 => m+L >= 7 and m(1+L) >= 15
    for m in range(2, 20):
        for L in range(1, 20):
            if (m - 2) * (L - 1) >= 3:
                assert m + L >= 7
                assert m * (1 + L) >= 15
    print("  PASS: Algebraic sharpness bound (m-2)(L-1)>=3 => Delta+=m+L>=7 and layer>=15 verified.")


def suite2_r0_empty_theorem():
    print("=== Suite 2: Proved R0=empty Oriented Sink-Free Impossibility (M(v) <= 0) ===")
    # Exhaustive check on all oriented source-free sink-free digraphs for n=3,4,5
    # confirming that whenever R0(v)=empty for all v, min_v (|S_iso(v)| - d^+(v)) <= 0
    checked = 0
    r0_empty_cnt = 0
    for n in (3, 4, 5):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for code in range(3 ** len(pairs)):
            D = Digraph(n)
            x = code
            for i, j in pairs:
                r = x % 3
                x //= 3
                if r == 1:
                    D.add_arc(i, j)
                elif r == 2:
                    D.add_arc(j, i)
            if not (D.is_source_free() and D.is_sink_free()):
                continue
            checked += 1
            all_r0_empty = True
            min_m = 10**9
            for v in range(n):
                _, _, Q0, R0, S_iso, I_cov, _ = peel_set(D, 1 << v, "first")
                if R0 != 0:
                    all_r0_empty = False
                    break
                min_m = min(min_m, S_iso.bit_count() - D.out[v].bit_count())
            if all_r0_empty:
                r0_empty_cnt += 1
                assert min_m <= 0, f"Unexpected counterexample at n={n}"
    print(f"  PASS: Exhaustive n=3..5 ({checked} ori sf digraphs, {r0_empty_cnt} with R0=empty everywhere): all have min M(v) <= 0.")


def suite3_audit_thm22():
    print("=== Suite 3: Independent Audit of Lane 141 Theorem 2.2 (Pair-Counting & B1-Discharging) ===")
    rng = random.Random(20261204)
    tested_sf = 0
    for trial in range(200):
        n = rng.randint(6, 14)
        dmax = 4 if trial < 120 else 5
        if dmax == 5 and n % 2 == 1:
            n += 1  # even n for Delta^- <= 5
        D = Digraph(n)
        # Build random sink-free source-free digraph with digons allowed and Delta^- <= dmax
        # Start with a directed cycle
        for i in range(n):
            D.add_arc(i, (i + 1) % n)
        for v in range(n):
            target = rng.randint(1, dmax)
            cands = [u for u in range(n) if u != v and not ((D.inn[v] >> u) & 1)]
            rng.shuffle(cands)
            for u in cands[:max(0, target - D.inn[v].bit_count())]:
                D.add_arc(u, v)
        assert D.is_source_free() and D.is_sink_free() and D.delta_minus() <= dmax
        # Verify the exact B1-discharging inequality:
        # |A| + (Delta^- - 1)|B1| - 2n >= (Delta^- - 2)|B1 cap W1| + (Delta^- - 3)|B1 \ W1|
        Dm = D.delta_minus()
        W1 = {v for v in range(n) if D.inn[v].bit_count() == 1}
        B1 = set()
        for w in W1:
            for b in range(n):
                if (D.out[w] >> b) & 1:
                    B1.add(b)
        lhs = D.num_arcs() + (Dm - 1) * len(B1) - 2 * n
        rhs = (Dm - 2) * len(B1 & W1) + (Dm - 3) * len(B1 - W1)
        assert lhs >= rhs, f"B1-discharging inequality failed: {lhs} < {rhs}"
        # Also verify Weak Theorem 2.1 ALWAYS fails on sink-free Delta^- <= 4 and even Delta^- <= 5
        w_m, _, _ = eval_thm21_plus(D, ("first",))
        assert w_m < 0, f"Unexpected Weak Thm 2.1 pass at n={n}, Delta^-={Dm}"
        tested_sf += 1

    # Verify sharpness witness C5_2_hub_4leaves_prev (n=25, Delta^-=6)
    C5 = make_C5_2_hub_4leaves_prev()
    assert C5.is_oriented() and C5.is_sink_free() and C5.delta_minus() == 6
    w_m, l_m, p_m = eval_thm21_plus(C5, ("first", "max_out"))
    assert w_m == 0 and l_m == 0 and p_m == -12
    print(f"  PASS: {tested_sf}/200 random digon sink-free Delta^-<=4 & even Delta^-<=5 digraphs verified "
          f"exact B1-discharging & 0 Weak Thm 2.1 passes; C5_2_hub_4leaves_prev verified (weak=0, L139=0, Thm2.1+=-12).")


def suite4_audit_thm23():
    print("=== Suite 4: Independent Audit of Lane 141 Theorem 2.3 (k-Seed CL Repair & Parity Catch) ===")
    # 1. Exact 5-vertex witness for the base-condition parity catch:
    # n=5 (odd), k=2, A={0,1} independent, N^+(A)={2} (size 1), S_iso=R0=I_cov=empty -> Sigma=1 = k - 1[n odd].
    # H' = {3,4} is a 2-cycle (digon 3<->4), Q_res={3} (size 1 <= floor(2/2)).
    # No arcs from Q_res to A (B0=empty), so Q1 = A u Q_res = {0,1,3} has size 3 > 2 = floor(5/2)!
    D5 = Digraph(5)
    D5.add_arc(0, 2)
    D5.add_arc(1, 2)
    D5.add_arc(2, 0)
    D5.add_arc(2, 1)
    D5.add_arc(3, 4)
    D5.add_arc(4, 3)
    assert D5.is_source_free()
    A_mask = (1 << 0) | (1 << 1)
    NA, SA, Q0, R0, S_iso, I_cov, H_mask = peel_set(D5, A_mask, "first")
    sigma = NA.bit_count() + S_iso.bit_count() + (R0.bit_count() - 2 * Q0.bit_count()) + I_cov.bit_count()
    assert sigma == 1 == 2 - 1  # satisfies Lane 141's typo k - 1[n odd]
    Q_res = 1 << 3  # valid QK of H'={3,4} of size 1 <= 1
    Q1 = A_mask | Q0 | Q_res
    assert D5.is_valid_qk(Q1) and Q1.bit_count() == 3 > 5 // 2
    print("  PASS: Exact 5-vertex base-condition parity catch verified (n=5 odd, k=2, Sigma=1 gives |Q1|=3 > floor(5/2)=2; exact bound is Sigma >= k - 1[n even]).")

    # 2. Constructive execution of Theorem 2.3 greedy (X,Y) repair loop across 200 random digon/sink digraphs (k=1..3)
    rng = random.Random(314159)
    execs = 0
    case2_cnt = 0
    out_twin_cnt = 0
    for trial in range(200):
        n = rng.randint(6, 11)
        D = Digraph(n)
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.28:
                    D.add_arc(i, j)
        # Ensure source-free (sinks allowed!)
        for i in range(n):
            if D.inn[i] == 0:
                u = (i + 1) % n
                D.add_arc(u, i)
        # Pick an independent set A of size k in {1,2,3}
        k = (trial % 3) + 1
        verts = list(range(n))
        rng.shuffle(verts)
        A = []
        for v in verts:
            if all(((D.out[v] >> a) & 1) == 0 and ((D.out[a] >> v) & 1) == 0 for a in A):
                A.append(v)
                if len(A) == k:
                    break
        if len(A) < k:
            continue
        A_mask = 0
        for a in A:
            A_mask |= (1 << a)
        NA, SA, Q0, R0, S_iso, I_cov, H_mask = peel_set(D, A_mask, "first")
        q0, r0, s_iso, i_cov, na = Q0.bit_count(), R0.bit_count(), S_iso.bit_count(), I_cov.bit_count(), NA.bit_count()
        parity_even = 1 if (n % 2 == 0) else 0
        sigma = na + s_iso + (r0 - 2 * q0) + i_cov
        if sigma < k - parity_even:
            continue
        Q_res = find_any_qk_small(D, H_mask)
        assert Q_res is not None and Q_res.bit_count() <= H_mask.bit_count() // 2

        # Run exact greedy (X, Y) repair loop
        X = Q0 | Q_res
        Y = 0
        Bp = 0
        while True:
            # Update Bp = {a in A : N^-(a) cap (X u Y) != 0}
            new_Bp = 0
            for a in A:
                if D.inn[a] & (X | Y):
                    new_Bp |= (1 << a)
            # Update Y = {s in S_iso : N^-(s) cap N^+(A \ new_Bp) == 0}
            N_kept = 0
            for a in A:
                if not ((new_Bp >> a) & 1):
                    N_kept |= D.out[a]
            new_Y = 0
            for s in range(n):
                if ((S_iso >> s) & 1) and (D.inn[s] & N_kept) == 0:
                    new_Y |= (1 << s)
            if new_Bp == Bp and new_Y == Y:
                break
            Bp, Y = new_Bp, new_Y

        Q_star = (A_mask & ~Bp) | Q0 | Q_res | Y
        assert D.is_valid_qk(Q_star), "Constructed Q* is not a valid QK!"
        execs += 1
        if Bp == 0:
            # Case 1: under corrected base condition Sigma >= k - 1[n even], |Q*| <= floor(n/2) MUST hold!
            assert Q_star.bit_count() <= n // 2, f"Case 1 size bound violated! {Q_star.bit_count()} > {n // 2}"
        else:
            case2_cnt += 1
            # Case 2: if |Q*| > floor(n/2), Theorem 2.3 inequality MUST hold for this B'!
            if Q_star.bit_count() > n // 2:
                bsz = Bp.bit_count()
                lhs = Y.bit_count() - (s_iso - Y.bit_count())
                rhs = na + 2 * bsz - k + 1 + (r0 - 2 * q0) + i_cov + parity_even
                assert lhs >= rhs, f"Case 2 inequality violated! {lhs} < {rhs}"
                # Check out-twin forcing
                if len({D.out[a] for a in A}) == 1:
                    assert Bp == A_mask
                    out_twin_cnt += 1
    print(f"  PASS: {execs} constructive k-Seed (k=1..3) digon/sink executions verified "
          f"({case2_cnt} Case-2 repairs, all Q* valid QKs & exact bounds satisfied).")


if __name__ == "__main__":
    suite1_oriented_sf_witnesses()
    suite2_r0_empty_theorem()
    suite3_audit_thm22()
    suite4_audit_thm23()
    print("\nALL 4 EXACT INTEGER VERIFICATION SUITES PASSED (EXIT 0).")
