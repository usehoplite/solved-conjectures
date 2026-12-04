#!/usr/bin/env python3
"""
Pure exact integer / fractions.Fraction verification suite for:
  Suite 1: Independent Audit of Lane 134 Theorems 1.3, 2.1, and 2.2
  Suite 2: NEW Theorem 2.3 (Stochastic-Cover Complete-Join Lifting for StrongSim)
  Suite 3: NEW Theorem 3.1 (Complete-Join Direct Integral SQK Lifting, 6 proved branches)
  Suite 4: Target 2 (Exact Sink-Weight Barrier, Sharp Theorem U+ Refutations at Delta^- >= 2,
           and Delta^- <= 1 StrongSim closure)
Zero floating-point arithmetic is used in any proof/audit/witness check.
"""

from fractions import Fraction
import random
import sys


class Digraph:
    def __init__(self, n, arcs=None):
        self.n = n
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]
        if arcs:
            for u, v in arcs:
                self.add_arc(u, v)

    def add_arc(self, u, v):
        if u == v:
            return
        self.out[u].add(v)
        self.inn[v].add(u)

    def sources(self):
        return frozenset(v for v in range(self.n) if not self.inn[v])

    def is_source_free(self):
        return len(self.sources()) == 0

    def max_in_deg(self):
        return max((len(self.inn[v]) for v in range(self.n)), default=0)

    def induced(self, verts):
        verts = sorted(verts)
        idx = {v: i for i, v in enumerate(verts)}
        H = Digraph(len(verts))
        for u in verts:
            for v in self.out[u]:
                if v in idx:
                    H.add_arc(idx[u], idx[v])
        return H, verts

    def np_closed(self, Q):
        res = set(Q)
        for u in Q:
            res.update(self.out[u])
        return res

    def dom2(self, Q):
        d1 = self.np_closed(Q)
        d2 = set(d1)
        for u in d1:
            d2.update(self.out[u])
        return d2

    def is_independent(self, Q):
        Qset = set(Q)
        for u in Qset:
            if self.out[u] & Qset:
                return False
        return True

    def is_qk(self, Q):
        return len(Q) > 0 and self.is_independent(Q) and len(self.dom2(Q)) == self.n

    def all_qks(self, omit_sources=False):
        r"""Enumerate all independent sets Q that 2-dominate V \ Src (or all of V if not omit_sources)."""
        S = self.sources() if omit_sources else frozenset()
        target = set(range(self.n)) - set(S)
        adj = [self.out[i] | self.inn[i] | {i} for i in range(self.n)]
        res = []

        def dfs(i, cur, forb):
            if i == self.n:
                if target.issubset(self.dom2(cur)):
                    if omit_sources or len(cur) > 0:
                        res.append(frozenset(cur))
                return
            dfs(i + 1, cur, forb)
            if i not in forb:
                dfs(i + 1, cur | {i}, forb | adj[i])

        dfs(0, set(), set())
        return res


def exact_simplex_max(c, A, b):
    """
    Exact Fraction two-phase simplex:
    Maximize c^T x subject to A x <= b, x >= 0.
    Returns (status, opt_val, x) where status in {'optimal', 'infeasible', 'unbounded'}.
    """
    m = len(A)
    n = len(c)
    # Build Phase I if any b_i < 0
    # Convert each row i: A_i x + s_i = b_i; if b_i < 0 negate and add artificial a_i
    rows = []
    rhs = []
    basis = []
    art_cols = []
    num_vars = n + m  # x_0..x_{n-1}, s_0..s_{m-1}
    for i in range(m):
        row = [Fraction(v) for v in A[i]] + [Fraction(0)] * m
        bi = Fraction(b[i])
        if bi >= 0:
            row[n + i] = Fraction(1)
            rows.append(row)
            rhs.append(bi)
            basis.append(n + i)
        else:
            row = [-v for v in row]
            row[n + i] = Fraction(-1)
            rows.append(row)
            rhs.append(-bi)
            art_cols.append(i)
            basis.append(-1)  # placeholder

    num_art = len(art_cols)
    total_cols = num_vars + num_art
    for r in rows:
        r.extend([Fraction(0)] * num_art)
    for k, i in enumerate(art_cols):
        col = num_vars + k
        rows[i][col] = Fraction(1)
        basis[i] = col

    def run_simplex(tab, bas, obj_row, active_cols):
        # tab has m rows of length total_cols + 1 (last entry is rhs)
        # obj_row has length total_cols + 1: we maximize obj_val = obj_row[-1] + sum obj_row[j] x_j
        while True:
            # Bland's rule: first j in active_cols with obj_row[j] > 0
            enter = -1
            for j in active_cols:
                if obj_row[j] > 0:
                    enter = j
                    break
            if enter == -1:
                return 'optimal'
            leave = -1
            best_ratio = None
            for i in range(m):
                aij = tab[i][enter]
                if aij > 0:
                    ratio = tab[i][-1] / aij
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and bas[i] < bas[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return 'unbounded'
            piv = tab[leave][enter]
            tab[leave] = [v / piv for v in tab[leave]]
            for i in range(m):
                if i != leave and tab[i][enter] != 0:
                    fac = tab[i][enter]
                    tab[i] = [tab[i][j] - fac * tab[leave][j] for j in range(total_cols + 1)]
            if obj_row[enter] != 0:
                fac = obj_row[enter]
                obj_row[:] = [obj_row[j] - fac * tab[leave][j] for j in range(total_cols + 1)]
            bas[leave] = enter

    tab = [rows[i] + [rhs[i]] for i in range(m)]
    if num_art > 0:
        # Phase I: maximize -sum(artificial)
        obj1 = [Fraction(0)] * (total_cols + 1)
        for k in range(num_art):
            obj1[num_vars + k] = Fraction(-1)
        for i in range(m):
            if basis[i] >= num_vars:
                obj1 = [obj1[j] + tab[i][j] for j in range(total_cols + 1)]
        run_simplex(tab, basis, obj1, list(range(total_cols)))
        if obj1[-1] < 0:
            return 'infeasible', None, None
        # Pivot out any artificials still in basis (at value 0)
        for i in range(m):
            if basis[i] >= num_vars:
                for j in range(num_vars):
                    if tab[i][j] != 0:
                        piv = tab[i][j]
                        tab[i] = [v / piv for v in tab[i]]
                        for r in range(m):
                            if r != i and tab[r][j] != 0:
                                fac = tab[r][j]
                                tab[r] = [tab[r][k] - fac * tab[i][k] for k in range(total_cols + 1)]
                        basis[i] = j
                        break

    # Phase II
    obj2 = [Fraction(v) for v in c] + [Fraction(0)] * (total_cols - n + 1)
    for i in range(m):
        bcol = basis[i]
        if bcol < total_cols and obj2[bcol] != 0:
            fac = obj2[bcol]
            obj2 = [obj2[j] - fac * tab[i][j] for j in range(total_cols + 1)]
    status = run_simplex(tab, basis, obj2, list(range(num_vars)))
    if status != 'optimal':
        return status, None, None
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][-1]
    return 'optimal', -obj2[-1], x


def solve_strongsim_exact(D, omit_sources=False):
    """
    Solve StrongSim(D) (or Forced-Seed StrongSim(D, Src(D)) if omit_sources=True)
    using exact Fraction simplex.
    Returns (beta, dist_dict) where dist_dict maps frozenset Q -> Fraction prob.
    """
    qks = D.all_qks(omit_sources=omit_sources)
    m = len(qks)
    if m == 0:
        return Fraction(0), {}
    n = D.n
    nps = [D.np_closed(Q) for Q in qks]
    # Variables: p_0..p_{m-1} >= 0, beta >= 0
    # Maximize beta subject to:
    #   sum p_j <= 1, -sum p_j <= -1
    #   for v in 0..n-1: sum_{v in Q_j} p_j + beta <= 1
    #   for v in 0..n-1: -sum_{v in N+[Q_j]} p_j + beta <= 0
    c = [Fraction(0)] * m + [Fraction(1)]
    A = []
    b = []
    A.append([Fraction(1)] * m + [Fraction(0)])
    b.append(Fraction(1))
    A.append([Fraction(-1)] * m + [Fraction(0)])
    b.append(Fraction(-1))
    for v in range(n):
        A.append([Fraction(1 if v in qks[j] else 0) for j in range(m)] + [Fraction(1)])
        b.append(Fraction(1))
        A.append([Fraction(-1 if v in nps[j] else 0) for j in range(m)] + [Fraction(1)])
        b.append(Fraction(0))
    status, opt, x = exact_simplex_max(c, A, b)
    assert status == 'optimal', f"LP status={status}"
    dist = {qks[j]: x[j] for j in range(m) if x[j] > 0}
    return opt, dist


def verify_strongsim_dist(D, dist, omit_sources=False):
    assert sum(dist.values()) == Fraction(1), f"Sum of probs != 1: {sum(dist.values())}"
    S = D.sources() if omit_sources else frozenset()
    target = set(range(D.n)) - set(S)
    for Q, p in dist.items():
        assert p > 0
        assert D.is_independent(Q), f"Not independent: {Q}"
        assert target.issubset(D.dom2(Q)), f"Does not 2-dominate target: {Q}"
        if not omit_sources:
            assert len(Q) > 0
    for v in range(D.n):
        pq = sum(p for Q, p in dist.items() if v in Q)
        pnp = sum(p for Q, p in dist.items() if v in D.np_closed(Q))
        assert pq <= Fraction(1, 2), f"Pr[{v} in Q] = {pq} > 1/2"
        assert pnp >= Fraction(1, 2), f"Pr[{v} in N+[Q]] = {pnp} < 1/2"


def verify_suite_1():
    print("=== SUITE 1: Independent Audit of Lane 134 Theorems 1.3, 2.1, and 2.2 ===")
    rng = random.Random(20261204)

    # --- Audit Theorem 1.3 (3-Cycle Fan / Out-Degree-1 w-Dominating Reduction) ---
    regimes = {'d-v=1,d-w=1': 0, 'd-v=1,d-w>=2': 0, 'd-v>=2,d-w=1': 0, 'd-v>=2,d-w>=2': 0}
    theta_frac_hits = 0
    for trial in range(40):
        # Build H of order 5..7 (possibly with source w=0, digons, sinks)
        nh = rng.randint(5, 7)
        H = Digraph(nh)
        d_in_w_in_H = 0 if (trial % 2 == 0) else rng.randint(1, 2)
        # Ensure every vertex in H except possibly w=0 has >=1 in-neighbor in H
        for u in range(1, nh):
            src = rng.choice([x for x in range(nh) if x != u])
            H.add_arc(src, u)
        for _ in range(d_in_w_in_H):
            src = rng.randint(1, nh - 1)
            H.add_arc(src, 0)
        # Add extra random arcs (including digons) in H, keeping w=0 source if d_in_w_in_H==0
        for u in range(nh):
            for v in range(nh):
                if u != v and rng.random() < 0.25:
                    if v == 0 and d_in_w_in_H == 0:
                        continue
                    H.add_arc(u, v)
        # Ensure w=0 has at least 2 out-neighbors in H so we can pick N^-(v) <= N^+_H(w)
        if len(H.out[0]) < 2:
            H.add_arc(0, 1)
            H.add_arc(0, 2)
        # Build D by adding v = nh with N^+_D(v) = {0} and N^-_D(v) <= N^+_H(0)
        D = Digraph(nh + 1)
        for u in range(nh):
            for x in H.out[u]:
                D.add_arc(u, x)
        v = nh
        D.add_arc(v, 0)
        out_w = sorted(H.out[0])
        k_in = 1 if (trial % 4 < 2) else min(len(out_w), rng.randint(2, len(out_w)))
        in_v = rng.sample(out_w, k_in)
        for u in in_v:
            D.add_arc(u, v)
        assert D.is_source_free()

        # Solve Forced-Seed StrongSim(H, Src(H))
        beta_H, lam_H = solve_strongsim_exact(H, omit_sources=True)
        assert beta_H >= Fraction(1, 2)
        verify_strongsim_dist(H, lam_H, omit_sources=True)

        # Apply EXACT Theorem 1.3 constructive lift
        E3 = []
        Ebad = []
        p3 = Fraction(0)
        qbad = Fraction(0)
        for Q, p in lam_H.items():
            if (0 not in Q) and not (Q & set(in_v)):
                E3.append((Q, p))
                p3 += p
                if v not in D.dom2(Q):
                    Ebad.append((Q, p))
                    qbad += p
        assert qbad <= Fraction(1, 2), f"qbad={qbad} > 1/2!"
        if p3 <= Fraction(1, 2):
            theta = Fraction(1)
        else:
            theta_frac_hits += 1
            theta = (Fraction(1, 2) - qbad) / (p3 - qbad)
            assert Fraction(0) <= theta <= Fraction(1)
        mu_D = {}
        for Q, p in lam_H.items():
            if (0 not in Q) and not (Q & set(in_v)):
                if v not in D.dom2(Q):
                    Qadd = Q | {v}
                    mu_D[Qadd] = mu_D.get(Qadd, Fraction(0)) + p
                else:
                    if theta > 0:
                        Qadd = Q | {v}
                        mu_D[Qadd] = mu_D.get(Qadd, Fraction(0)) + p * theta
                    if theta < 1:
                        mu_D[Q] = mu_D.get(Q, Fraction(0)) + p * (Fraction(1) - theta)
            else:
                mu_D[Q] = mu_D.get(Q, Fraction(0)) + p
        verify_strongsim_dist(D, mu_D, omit_sources=False)
        key = f"d-v{'=1' if len(in_v)==1 else '>=2'},d-w{'=1' if len(D.inn[0])==1 else '>=2'}"
        regimes[key] += 1
    print(f"  PASS Theorem 1.3: 40/40 exact Fraction lifts verified (regimes={regimes}, fractional-theta hits={theta_frac_hits})")

    # --- Audit Theorem 2.1 (Dominating-Side Complete-Join Lifting) ---
    for trial in range(20):
        n1 = rng.randint(4, 6)
        n2 = rng.randint(2, 4)
        H1 = Digraph(n1)
        # Ensure H1 is non-independent (has at least one arc) and may have sources
        H1.add_arc(0, 1)
        for u in range(n1):
            for v in range(n1):
                if u != v and rng.random() < 0.3:
                    H1.add_arc(u, v)
        C = Digraph(n1 + n2)
        for u in range(n1):
            for v in H1.out[u]:
                C.add_arc(u, v)
        # Arbitrary H2
        for u in range(n1, n1 + n2):
            for v in range(n1, n1 + n2):
                if u != v and rng.random() < 0.4:
                    C.add_arc(u, v)
        # All H1 -> H2, plus reverse arcs so every source of H1 gets an in-neighbor in H2
        for u in range(n1):
            for y in range(n1, n1 + n2):
                C.add_arc(u, y)
                if rng.random() < 0.35:
                    C.add_arc(y, u)
        for s in H1.sources():
            C.add_arc(rng.randint(n1, n1 + n2 - 1), s)
        assert C.is_source_free()
        beta1, mu1 = solve_strongsim_exact(H1, omit_sources=True)
        assert beta1 >= Fraction(1, 2)
        # Verify mu1 ITSELF is StrongSim(C)!
        verify_strongsim_dist(C, mu1, omit_sources=False)
    print("  PASS Theorem 2.1: 20/20 exact Fraction Dominating-Side lifts verified (incl. source-bearing H1 & digons)")

    # --- Audit Theorem 2.2 (QK-Quotient Semicomplete Lifting) ---
    for trial in range(20):
        k = 3
        # Build 3 source-free parts H0, H1, H2 (each C3 or C4 or K2<->)
        parts = []
        offsets = []
        cur = 0
        for i in range(k):
            sz = rng.choice([2, 3])
            Hi = Digraph(sz)
            for x in range(sz):
                Hi.add_arc(x, (x + 1) % sz)
            if sz == 2:
                Hi.add_arc(1, 0)
            parts.append(Hi)
            offsets.append(cur)
            cur += sz
        C = Digraph(cur)
        for i in range(k):
            for u in range(parts[i].n):
                for v in parts[i].out[u]:
                    C.add_arc(offsets[i] + u, offsets[i] + v)
        # Make QK-quotient S_QK contain 3-cycle 0 -> 1 -> 2 -> 0 (plus optional digon 0 <-> 1)
        # With NON-UNIFORM mixed cross-arcs: for i -> j, every Q in supp(lambda_i) hits all of H_j
        # (for C3 singletons, just ensure every vertex of H_i points to all of H_j, OR for K2<-> every vertex points to all of H_j)
        # Plus add arbitrary reverse arcs j -> i on some pairs!
        for i in range(k):
            j = (i + 1) % k
            for u in range(parts[i].n):
                for v in range(parts[j].n):
                    C.add_arc(offsets[i] + u, offsets[j] + v)
                    if rng.random() < 0.35:
                        C.add_arc(offsets[j] + v, offsets[i] + u)
        assert C.is_source_free()
        lams = []
        for i in range(k):
            b_i, l_i = solve_strongsim_exact(parts[i], omit_sources=False)
            assert b_i >= Fraction(1, 2)
            # Shift vertex labels
            shifted = {frozenset(u + offsets[i] for u in Q): p for Q, p in l_i.items()}
            lams.append(shifted)
        # Verify S_QK has 0->1->2->0 and apply half-self p = (1/3, 1/3, 1/3)
        for i in range(k):
            j = (i + 1) % k
            Hj_verts = set(range(offsets[j], offsets[j] + parts[j].n))
            for Q in lams[i]:
                assert Hj_verts.issubset(C.np_closed(Q))
        mu_C = {}
        for i in range(k):
            for Q, p in lams[i].items():
                mu_C[Q] = mu_C.get(Q, Fraction(0)) + p * Fraction(1, 3)
        verify_strongsim_dist(C, mu_C, omit_sources=False)
    print("  PASS Theorem 2.2: 20/20 exact Fraction QK-Quotient Semicomplete lifts verified (incl. mixed cross-arcs & digons)")


def verify_suite_2():
    print("\n=== SUITE 2: NEW Theorem 2.3 (Stochastic-Cover Complete-Join Lifting for StrongSim) ===")
    # Construct an explicit k=3 depth-3 complete join C = H0 bowtie H1 bowtie H2 where:
    # - Each H_i is C4 (vertices 0,1,2,3 in cycle 0->1->2->3->0), lambda_i = 1/2 {0,2} + 1/2 {1,3}.
    # - Between EVERY pair (i, j), S_QK has ZERO arcs (neither alpha_{i->j}==1 nor alpha_{j->i}==1)!
    # - Yet alpha_{i->j} = 1/2 for all i != j, so alpha_{i->j} + alpha_{j->i} = 1 >= 1!
    # - Theorem 2.2 FAILS (S_QK is empty!), Theorem 2.1 FAILS, yet Theorem 2.3 gives StrongSim(C)!
    n = 12
    C = Digraph(n)
    for i in range(3):
        base = 4 * i
        for x in range(4):
            C.add_arc(base + x, base + (x + 1) % 4)
    # Cross-arcs between H_i and H_j (i < j):
    # Even vertices {0,2} of H_i -> ALL of H_j; ALL of H_j -> odd vertices {1,3} of H_i!
    # Wait: check alpha_{i->j} and alpha_{j->i}:
    #   For Q = {0,2} in H_i: N+_C(Q) contains ALL of H_j (prob 1/2).
    #   For Q = {1,3} in H_i: N+_C(Q) contains NONE of H_j (prob 1/2).
    #   So alpha_{i->j} = 1/2!
    #   For Q in H_j: both {0,2} and {1,3} point to {1,3} of H_i (prob 1), and NONE point to {0,2} of H_i (prob 0)!
    #   Wait: that gives alpha_{j->i} = 0. Instead, alternate by parity of y in H_j!
    #   For u in H_i, v in H_j (i < j):
    #     u -> v iff (u % 2) == (v % 2); else v -> u!
    #   CHECK THIS!
    #     - Under Q = {0,2} in H_i: {0,2} -> {0,2} in H_j (prob 1/2 for even v in H_j).
    #     - Under Q = {1,3} in H_i: {1,3} -> {1,3} in H_j (prob 1/2 for odd v in H_j).
    #     - Wait: for EVERY v in H_j, Pr_{Q ~ lam_i}[v in N+_C(Q)] = 1/2! So alpha_{i->j} = 1/2!
    #     - For EVERY u in H_i, Pr_{Q ~ lam_j}[u in N+_C(Q)] = 1/2! So alpha_{j->i} = 1/2!
    #     - AND check 2-domination of C by Q = {0,2} in H_i:
    #       Q 1-dominates {0,2} in H_j, and in H_j, {0,2} -> {1,3}, so Q 2-dominates ALL of H_j!
    #     - So EVERY Q in supp(lam_i) IS a QK of C!
    #     - S_QK has ZERO arcs (not semicomplete!), yet alpha_{i->j} + alpha_{j->i} = 1/2 + 1/2 = 1!
    for i in range(3):
        for j in range(i + 1, 3):
            for x in range(4):
                for y in range(4):
                    u, v = 4 * i + x, 4 * j + y
                    if (x % 2) == (y % 2):
                        C.add_arc(u, v)
                    else:
                        C.add_arc(v, u)
    assert C.is_source_free()
    lams = []
    for i in range(3):
        base = 4 * i
        lams.append({
            frozenset([base + 0, base + 2]): Fraction(1, 2),
            frozenset([base + 1, base + 3]): Fraction(1, 2),
        })
    # Verify S_QK has ZERO arcs and alpha_{i->j} == 1/2 for all i != j
    for i in range(3):
        for Q in lams[i]:
            assert C.is_qk(Q), f"Q={Q} not QK of C!"
        for j in range(3):
            if i == j:
                continue
            Hj = set(range(4 * j, 4 * j + 4))
            assert not all(Hj.issubset(C.np_closed(Q)) for Q in lams[i]), "S_QK should have no arc!"
            alpha_ij = min(sum(p for Q, p in lams[i].items() if y in C.np_closed(Q)) for y in Hj)
            assert alpha_ij == Fraction(1, 2), f"Expected alpha=1/2, got {alpha_ij}"
    # Minimax equilibrium p = (1/3, 1/3, 1/3) gives StrongSim(C) with beta = 1/2!
    mu_C = {}
    for i in range(3):
        for Q, p in lams[i].items():
            mu_C[Q] = mu_C.get(Q, Fraction(0)) + p * Fraction(1, 3)
    verify_strongsim_dist(C, mu_C, omit_sources=False)
    print("  PASS Theorem 2.3: Explicit k=3, n=12 join with EMPTY S_QK (alpha_{i->j}=1/2) verified in exact Fraction!")


def chvatal_lovasz_qk(D):
    """Exact polynomial-time Chvatal-Lovasz (1974) algorithm returning a QK of any digraph D."""
    if D.n == 0:
        return frozenset()
    if D.n == 1:
        return frozenset([0])
    v = 0
    rem = [u for u in range(D.n) if u != v and u not in D.out[v]]
    H, verts = D.induced(rem)
    Q_sub = chvatal_lovasz_qk(H)
    Q = {verts[u] for u in Q_sub}
    if not (D.inn[v] & Q):
        Q.add(v)
    assert D.is_qk(Q)
    return frozenset(Q)


def forced_seed_integral_sqk(D):
    r"""
    2-Line Forced-Seed Integral SQK Lemma:
    Returns (Q_A, Q_B) where Q_A is a full QK of D, Q_B 2-dominates V(D)\Src(D),
    and |Q_A| + |Q_B| <= n (assuming small QKs for source-free subgraphs, computed here by exact search).
    """
    n = D.n
    if n == 0:
        return frozenset(), frozenset()
    S = D.sources()
    if not S:
        # Source-free: find smallest QK (guaranteed <= n//2 on small test instances)
        qks = D.all_qks(omit_sources=False)
        best = min(qks, key=len)
        assert len(best) <= n // 2
        return best, best
    # Branch A: S U min(Q'_A, Q'_B) on D - N^+[S]
    npS = D.np_closed(S)
    remA = [u for u in range(n) if u not in npS]
    HA, vertsA = D.induced(remA)
    qA1, qA2 = forced_seed_integral_sqk(HA)
    qA_sub = qA1 if len(qA1) <= len(qA2) else qA2
    Q_A = frozenset(set(S) | {vertsA[u] for u in qA_sub})
    # Branch B: S1 U min on (D - S) - N^+[S1]
    rem_noS = [u for u in range(n) if u not in S]
    H_noS, verts_noS = D.induced(rem_noS)
    S1_idx = H_noS.sources()
    S1 = {verts_noS[u] for u in S1_idx}
    npS1_idx = H_noS.np_closed(S1_idx)
    remB = [verts_noS[u] for u in range(H_noS.n) if u not in npS1_idx]
    HB, vertsB = D.induced(remB)
    qB1, qB2 = forced_seed_integral_sqk(HB)
    qB_sub = qB1 if len(qB1) <= len(qB2) else qB2
    Q_B = frozenset(S1 | {vertsB[u] for u in qB_sub})
    assert D.is_qk(Q_A)
    assert D.is_independent(Q_B) and (set(range(n)) - set(S)).issubset(D.dom2(Q_B))
    assert len(Q_A) + len(Q_B) <= n, f"|Q_A|+|Q_B|={len(Q_A)+len(Q_B)} > {n}"
    return Q_A, Q_B


def verify_suite_3():
    print("\n=== SUITE 3: NEW Theorem 3.1 (Complete-Join Direct Integral SQK Lifting) ===")
    rng = random.Random(20261205)
    counts = {'balanced': 0, 'full_QK_H1': 0, 'src_dom_H2': 0, 'plain_wlqk_B_small': 0}
    for trial in range(300):
        n1 = rng.randint(4, 7)
        n2 = rng.randint(2, 4)
        if trial < 50:
            n1 = n2 = rng.randint(3, 5)  # balanced
        n = n1 + n2
        C = Digraph(n)
        mode = trial % 4
        if mode == 0:
            # Source-free H1
            for i in range(n1):
                C.add_arc(i, (i + 1) % n1)
            for i in range(n1):
                for j in range(n1):
                    if i != j and rng.random() < 0.25:
                        C.add_arc(i, j)
        elif mode == 1:
            # Independent H1 (I_{n1})
            pass
        else:
            # Source-bearing H1
            ns = rng.randint(1, n1)
            for i in range(n1):
                for j in range(ns, n1):
                    if i != j and rng.random() < 0.35:
                        C.add_arc(i, j)
        # Arbitrary H2
        for i in range(n1, n):
            for j in range(n1, n):
                if i != j and rng.random() < 0.4:
                    C.add_arc(i, j)
        # Complete join H1 bowtie H2 (arbitrary mixed cross-arcs + digons)
        for i in range(n1):
            for j in range(n1, n):
                r = rng.random()
                if r < 0.12:
                    C.add_arc(i, j)
                    C.add_arc(j, i)
                elif r < 0.56:
                    C.add_arc(i, j)
                else:
                    C.add_arc(j, i)
        if not C.is_source_free():
            continue

        V1 = list(range(n1))
        V2 = list(range(n1, n))
        if n1 <= n // 2 and n2 <= n // 2:
            Q = chvatal_lovasz_qk(C)
            assert C.is_qk(Q) and len(Q) <= n // 2
            counts['balanced'] += 1
            continue

        # Ensure V1 is the heavy side
        if n2 > n1:
            V1, V2 = V2, V1
            n1, n2 = n2, n1
        H1, verts1 = C.induced(V1)
        Q_A_idx, _ = forced_seed_integral_sqk(H1)
        Q_A = frozenset(verts1[u] for u in Q_A_idx)

        if len(Q_A) <= n // 2:
            # 4-line U* dichotomy on Q_A
            X1 = set(Q_A)
            for u in Q_A:
                X1.update(C.out[u] & set(V1))
            out_X1 = set()
            for x in X1:
                out_X1.update(C.out[x] & set(V2))
            Ustar = sorted(set(V2) - out_X1)
            if not Ustar:
                Q = Q_A
            else:
                HU, vertsU = C.induced(Ustar)
                Q2_idx = chvatal_lovasz_qk(HU)
                Q = frozenset(vertsU[u] for u in Q2_idx)
            assert C.is_qk(Q) and len(Q) <= n // 2
            counts['full_QK_H1'] += 1
            continue

        S1 = {verts1[u] for u in H1.sources()}
        out_S1_V2 = set()
        for s in S1:
            out_S1_V2.update(C.out[s] & set(V2))
        if set(V2).issubset(out_S1_V2):
            # Minimal P <= S1 covering V2
            P = set()
            cov = set()
            for s in sorted(S1):
                add = (C.out[s] & set(V2)) - cov
                if add:
                    P.add(s)
                    cov.update(add)
            assert len(P) <= n2
            npP_H1 = set(P)
            for s in P:
                npP_H1.update(C.out[s] & set(V1))
            rem1 = sorted(set(V1) - npP_H1)
            H1p, verts1p = C.induced(rem1)
            q1, q2 = forced_seed_integral_sqk(H1p)
            qp = q1 if len(q1) <= len(q2) else q2
            Q = frozenset(P | {verts1p[u] for u in qp})
            assert C.is_qk(Q) and len(Q) <= n // 2
            counts['src_dom_H2'] += 1
            continue

        # Branch (e): B = {u in V1 : N^-(u) & V2 == empty}
        B = sorted(u for u in V1 if not (C.inn[u] & set(V2)))
        if B and len(B) <= n // 2:
            HB, vertsB = C.induced(B)
            QB_idx = chvatal_lovasz_qk(HB)
            Q = frozenset(vertsB[u] for u in QB_idx)
            assert C.is_qk(Q) and len(Q) <= n // 2
            counts['plain_wlqk_B_small'] += 1
        elif not B:
            # Use Plain WLQK >= 1/2 on H2 (here solved via exact StrongSim/WLQK on H2)
            H2, verts2 = C.induced(V2)
            qks2 = H2.all_qks(omit_sources=False)
            found = False
            for q2_idx in qks2:
                q2 = {verts2[u] for u in q2_idx}
                np2 = set(q2)
                for u in q2:
                    np2.update(C.out[u] & set(V2))
                cov1 = set()
                for x in np2:
                    cov1.update(C.out[x] & set(V1))
                W = sorted(set(V1) - cov1)
                if len(W) <= n // 2:
                    if not W:
                        Q = frozenset(q2)
                    else:
                        HW, vertsW = C.induced(W)
                        QW_idx = chvatal_lovasz_qk(HW)
                        Q = frozenset(vertsW[u] for u in QW_idx)
                    assert C.is_qk(Q) and len(Q) <= n // 2
                    counts['plain_wlqk_B_small'] += 1
                    found = True
                    break
            assert found
    print(f"  PASS Theorem 3.1: {sum(counts.values())} constructive complete-join SQK lifts verified ({counts})")


def min_uplus_gap(D):
    best = 10**9
    for v in range(D.n):
        if not D.out[v]:
            continue
        np = {v} | D.out[v]
        S = {u for u in range(D.n) if u not in np and D.inn[u].issubset(np)}
        T = set()
        for s in S:
            T.update(D.out[s])
        T -= (np | S)
        gap = len(S) - len(D.out[v]) - len(T)
        if gap < best:
            best = gap
    return best


def verify_suite_4():
    print("\n=== SUITE 4: Target 2 — Sink-Weight Barrier, Theorem U+ Refutations at Delta^- >= 2, & Delta^- <= 1 ===")

    # 1. Witness 1: K_3^{<->} + 4 sinks per vertex (n = 15, Delta^- = 2, digons, min_U+_gap = +2)
    W1 = Digraph(15)
    for i in range(3):
        for j in range(3):
            if i != j:
                W1.add_arc(i, j)
        for k in range(4):
            W1.add_arc(i, 3 + 4 * i + k)
    assert W1.is_source_free() and W1.max_in_deg() == 2
    g1 = min_uplus_gap(W1)
    assert g1 == 2, f"Expected +2, got {g1}"

    # 2. Witness 2: 8-vertex 2-regular oriented core (C4 + rev-C4 twisted) + 4 sinks/vertex (n = 40, Delta^- = 2, oriented, min_U+_gap = +2)
    W2 = Digraph(40)
    for i in range(4):
        W2.add_arc(i, (i + 1) % 4)
        W2.add_arc(4 + i, 4 + ((i - 1) % 4))
        W2.add_arc(i, 4 + i)
        W2.add_arc(4 + i, (i + 1) % 4)
    for u in range(8):
        for k in range(4):
            W2.add_arc(u, 8 + 4 * u + k)
    assert W2.is_source_free() and W2.max_in_deg() == 2
    # Confirm oriented (zero digons)
    for u in range(W2.n):
        assert not (W2.out[u] & W2.inn[u])
    g2 = min_uplus_gap(W2)
    assert g2 == 2, f"Expected +2, got {g2}"

    # 3. Witness 3: K_5^{<->} + 2 sinks per vertex (n = 15, Delta^- = 4, digons, min_U+_gap = +2)
    W3 = Digraph(15)
    for i in range(5):
        for j in range(5):
            if i != j:
                W3.add_arc(i, j)
        for k in range(2):
            W3.add_arc(i, 5 + 2 * i + k)
    assert W3.is_source_free() and W3.max_in_deg() == 4
    g3 = min_uplus_gap(W3)
    assert g3 == 2, f"Expected +2, got {g3}"

    # 4. Witness 4: K_5^{<->} + 3 sinks per unordered pair (n = 35, Delta^- = 4, EVERY sink has d^-(z)=2, min_U+_gap = +2)
    W4 = Digraph(35)
    for i in range(5):
        for j in range(5):
            if i != j:
                W4.add_arc(i, j)
    idx = 5
    for i in range(5):
        for j in range(i + 1, 5):
            for _ in range(3):
                W4.add_arc(i, idx)
                W4.add_arc(j, idx)
                idx += 1
    assert idx == 35 and W4.is_source_free() and W4.max_in_deg() == 4
    for z in range(5, 35):
        assert len(W4.out[z]) == 0 and len(W4.inn[z]) == 2
    g4 = min_uplus_gap(W4)
    assert g4 == 2, f"Expected +2, got {g4}"
    print(f"  PASS 4 sharp Theorem U+ refutation witnesses: K3<->+4s(n=15,D-=2,gap={g1}), "
          f"C4_twist+4s(n=40,ori,D-=2,gap={g2}), K5<->+2s(n=15,D-=4,gap={g3}), K5<->+3s/pair(n=35,D-=4,d-(z)=2,gap={g4})")

    # 5. Verify Delta^- <= 1 StrongSim closure on 15 random functional digraphs (digons & multi-layer sink trees)
    rng = random.Random(999)
    for trial in range(15):
        cy = rng.randint(2, 5)
        extra = rng.randint(1, 4)
        D = Digraph(cy + extra)
        for i in range(cy):
            D.add_arc(i, (i + 1) % cy)
        if cy == 2:
            D.add_arc(1, 0)
        for u in range(cy, cy + extra):
            D.add_arc(rng.randint(0, u - 1), u)
        assert D.is_source_free() and D.max_in_deg() == 1
        beta, dist = solve_strongsim_exact(D, omit_sources=False)
        assert beta >= Fraction(1, 2)
        verify_strongsim_dist(D, dist, omit_sources=False)
    print("  PASS Delta^-(D) <= 1 (arbitrary digons & multi-layer sink trees): 15/15 exact Fraction StrongSim verified!")


if __name__ == '__main__':
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    verify_suite_4()
    print("\nALL 4 PURE-FRACTION / EXACT-INTEGER VERIFICATION SUITES PASSED (EXIT CODE 0)!")
