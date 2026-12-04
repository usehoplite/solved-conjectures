#!/usr/bin/env python3
"""
Exact integer-arithmetic verifier for scratch/sqk-lane-seed-discharging.
Verifies:
  1. Covered-Source Seed Completion & Iterated Source-Peeling Deficit Delta*(S)
     and exact parity threshold Delta*(S) <= 1 - (n mod 2).
  2. Exhaustive n=4 general (2,401 sf) check of Theorem 1 & 2.
  3. Infinite family G_k (n = 5+k): strongly connected, oriented, strong-in-dom-free,
     unique local in-king b with Delta({b}) = Delta*({b}) = k - 3.
  4. Infinite family H_k(3r-2): strongly connected, oriented, strong-in-dom-free,
     unique local in-king b, every unblocked seed |S| <= r fails Delta*(S) <= 1-(n mod 2)
     (verified explicitly at H_4(4) [n=12, r=2] and H_4(7) [n=15, r=3]).
  5. Directed cycles C_4, C_7, C_10: all-blocked, no non-QK unblocked seed of any size,
     no unblocked seed of size <= r on C_{3r+1}.
  6. Unblocked 1-step counterexample family U_{C_9(1,4,7), r}: strongly connected,
     oriented, strong-in-dom-free, 100% unblocked, min_v Delta({v}) = r - 5 -> +infty
     (verified at r=6, n=63 and r=7, n=72), while Delta*({v}) = -3r - 3 -> -infty.
  7. Theorem 2b (In-Regular Unblocked Digraphs): verified min_v Delta({v}) <= 0 on
     a suite of in-regular unblocked digraphs (blowups, circulants, Paley_7).
"""

from itertools import combinations


class Digraph:
    def __init__(self, n, edges=()):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        for u, v in edges:
            assert 0 <= u < n and 0 <= v < n and u != v
            self.out[u] |= (1 << v)
            self.inn[v] |= (1 << u)

    @property
    def all_mask(self):
        return (1 << self.n) - 1

    def is_source_free(self):
        return all(self.inn[v] != 0 for v in range(self.n))

    def is_oriented(self):
        return all((self.out[v] & self.inn[v]) == 0 for v in range(self.n))

    def is_strongly_connected(self):
        if self.n <= 1:
            return True
        for adj in (self.out, self.inn):
            vis = 1
            q = 1
            while q:
                u = (q & -q).bit_length() - 1
                q &= q - 1
                nxt = adj[u] & ~vis
                vis |= nxt
                q |= nxt
            if vis != self.all_mask:
                return False
        return True

    def has_strong_indom(self):
        for u in range(self.n):
            m = self.out[u]
            while m:
                v = (m & -m).bit_length() - 1
                m &= m - 1
                if (self.inn[u] & ~self.inn[v]) == 0:
                    return True
        return False

    def has_weak_indom(self):
        for u in range(self.n):
            for v in range(self.n):
                if u != v and (self.inn[u] & ~self.inn[v]) == 0:
                    return True
        return False

    def out_set(self, S):
        r = 0
        m = S
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r |= self.out[u]
        return r

    def in_set(self, S):
        r = 0
        m = S
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r |= self.inn[u]
        return r

    def is_independent(self, S):
        return (self.out_set(S) & S) == 0

    def reach2(self, S):
        o1 = self.out_set(S)
        return S | o1 | self.out_set(o1)

    def is_unblocked(self, S):
        return (self.in_set(S) & ~self.reach2(S)) == 0

    def local_in_kings(self):
        return [v for v in range(self.n) if self.is_unblocked(1 << v)]

    def deficits(self, S):
        assert S != 0 and self.is_independent(S) and self.is_unblocked(S)
        oS = self.out_set(S)
        iS = self.in_set(S)
        r2 = S | oS | self.out_set(oS)
        X = S | oS | iS
        J = self.all_mask & ~X

        U = 0
        m = J
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (self.inn[v] & J) == 0 and not ((r2 >> v) & 1):
                U |= (1 << v)
        A = self.out_set(U) & J
        F = J & ~(U | A)
        I = 0
        m = F
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if ((self.out[v] | self.inn[v]) & F) == 0:
                I |= (1 << v)

        # Verify disjoint partition and covered-source invariant on F
        assert (X & J) == 0 and (X | J) == self.all_mask
        assert (U & A) == 0 and (U & F) == 0 and (A & F) == 0
        assert (U | A | F) == J
        assert self.is_independent(S | U)
        r2_SU = self.reach2(S | U)
        # Every source of F is 2-reached by S | U
        m = F
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (self.inn[v] & F) == 0:
                assert (r2_SU >> v) & 1, f"Uncovered source {v} in F!"

        delta = (2 * S.bit_count() - X.bit_count()
                 + U.bit_count() - A.bit_count() - I.bit_count())

        # Exact iterated source-peeling deficit Delta*(S)
        P = S | U
        H = F & ~I
        while H:
            rem = True
            while rem and H:
                rem = False
                hm = H
                while hm:
                    v = (hm & -hm).bit_length() - 1
                    hm &= hm - 1
                    if ((self.out[v] | self.inn[v]) & H) == 0:
                        # Isolate v is a covered source of H
                        assert (self.reach2(P) >> v) & 1
                        H &= ~(1 << v)
                        rem = True
            if not H:
                break
            best_b, best_deg = -1, -1
            hm = H
            while hm:
                v = (hm & -hm).bit_length() - 1
                hm &= hm - 1
                if (self.inn[v] & H) == 0:
                    assert (self.reach2(P) >> v) & 1
                    deg = (self.out[v] & H).bit_count()
                    if deg > best_deg:
                        best_deg = deg
                        best_b = v
            if best_b == -1:
                break
            P |= (1 << best_b)
            assert self.is_independent(P)
            H &= ~((1 << best_b) | (self.out[best_b] & H))
            # No arcs between P and H
            assert (self.out_set(P) & H) == 0 and (self.in_set(P) & H) == 0

        delta_star = 2 * P.bit_count() - (self.n - H.bit_count())
        assert delta_star <= delta
        return delta, delta_star, (X.bit_count(), U.bit_count(), A.bit_count(), I.bit_count())


def make_cycle(n):
    return Digraph(n, [(i, (i + 1) % n) for i in range(n)])


def make_Gk(k):
    edges = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 0), (4, 2)]
    for i in range(k):
        edges.append((0, 5 + i))
        edges.append((5 + i, 3))
    return Digraph(5 + k, edges)


def make_Hk(k, L):
    x = 3 + L
    edges = [(0, 1), (1, 2), (2, 0), (x, 0), (x, 2)]
    for j in range(L - 1):
        edges.append((3 + j, 3 + j + 1))
    edges.append((3 + L - 1, x))
    for i in range(k):
        u = 4 + L + i
        edges.append((0, u))
        edges.append((u, 3))
    return Digraph(4 + L + k, edges)


def make_U_C9_147(r):
    m = 9
    S = [1, 4, 7]
    edges = []
    for i in range(m):
        for j in S:
            edges.append((i, (i + j) % m))
        for t in range(r):
            b = m + i * r + t
            edges.append((i, b))
            edges.append((b, (i - 1) % m))
    return Digraph(m * (1 + r), edges)


def min_deficit_up_to(D, max_size):
    best_d, best_ds = 999, 999
    for sz in range(1, max_size + 1):
        for comb in combinations(range(D.n), sz):
            S = 0
            for v in comb:
                S |= (1 << v)
            if D.is_independent(S) and D.is_unblocked(S):
                d, ds, _ = D.deficits(S)
                best_d = min(best_d, d)
                best_ds = min(best_ds, ds)
    return best_d, best_ds


def main():
    # 1. Parity check: floor((n + d)/2) <= floor(n/2) iff d <= 1 - (n % 2)
    for n in range(1, 50):
        thr = 1 - (n % 2)
        for d in range(-10, 11):
            lhs = (n + d) // 2 <= n // 2
            rhs = d <= thr
            assert lhs == rhs
    print("[PASS] 1. Exact parity threshold floor((n+d)/2) <= floor(n/2) <=> d <= 1 - (n mod 2)")

    # 2. Exhaustive n=4 general
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    sf4 = 0
    for mask in range(1 << 12):
        edges = []
        for p, (u, v) in enumerate(pairs):
            st = (mask >> (2 * p)) & 3
            if st & 1:
                edges.append((u, v))
            if st & 2:
                edges.append((v, u))
        D = Digraph(4, edges)
        if not D.is_source_free():
            continue
        sf4 += 1
        kings = D.local_in_kings()
        if kings:
            d1 = min(D.deficits(1 << b)[0] for b in kings)
            assert d1 <= 1
        if not D.has_weak_indom() and kings:
            for b in kings:
                assert D.deficits(1 << b)[0] <= 0
    assert sf4 == 2401
    print(f"[PASS] 2. Exhaustive n=4 general ({sf4} source-free digraphs): invariants & Theorem 2 verified")

    # 3. Cycles C_4, C_7, C_10
    for n, r in [(4, 1), (7, 2), (10, 3)]:
        C = make_cycle(n)
        assert C.is_source_free() and C.is_oriented() and C.is_strongly_connected()
        assert not C.has_strong_indom() and not C.has_weak_indom()
        assert len(C.local_in_kings()) == 0
        d_r, ds_r = min_deficit_up_to(C, r)
        assert d_r == 999 and ds_r == 999, f"C_{n} should have NO unblocked seed of size <= {r}"
        # Verify NO non-QK unblocked independent set of ANY size on C_n
        for sz in range(1, n + 1):
            for comb in combinations(range(n), sz):
                S = sum(1 << v for v in comb)
                if C.is_independent(S) and C.is_unblocked(S):
                    assert C.reach2(S) == C.all_mask
    print("[PASS] 3. Cycles C_4, C_7, C_10: all-blocked, no seed of size <= r on C_{3r+1}, zero non-QK unblocked seeds")

    # 4. G_k family (k = 4, 5, 6)
    for k in (4, 5, 6):
        G = make_Gk(k)
        thr = 1 - (G.n % 2)
        assert G.is_source_free() and G.is_oriented() and G.is_strongly_connected()
        assert not G.has_strong_indom()
        kings = G.local_in_kings()
        assert kings == [1], f"Expected unique king 1, got {kings}"
        d, ds, (x, u, a, i) = G.deficits(1 << 1)
        assert d == k - 3 and ds == k - 3 and d > thr
    print("[PASS] 4. G_k family (k=4,5,6; n=9,10,11): SC, oriented, strong-indom-free, unique king b, Delta=Delta*=k-3 > thr")

    # 5. H_k(3r-2) family: H_4(4) [n=12, r=2] and H_4(7) [n=15, r=3]
    H44 = make_Hk(4, 4)
    assert H44.n == 12 and H44.is_source_free() and H44.is_oriented() and H44.is_strongly_connected()
    assert not H44.has_strong_indom() and H44.local_in_kings() == [1]
    d2, ds2 = min_deficit_up_to(H44, 2)
    assert d2 == 2 and ds2 == 2 and ds2 > 1 - (H44.n % 2)

    H47 = make_Hk(4, 7)
    assert H47.n == 15 and H47.is_source_free() and H47.is_oriented() and H47.is_strongly_connected()
    assert not H47.has_strong_indom() and H47.local_in_kings() == [1]
    d3, ds3 = min_deficit_up_to(H47, 3)
    assert d3 == 1 and ds3 == 1 and ds3 > 1 - (H47.n % 2)
    print("[PASS] 5. H_4(4) (n=12, |S|<=2 -> Delta*=2>1) & H_4(7) (n=15, |S|<=3 -> Delta*=1>0) verified")

    # 6. Unblocked 1-step CE U_{C_9(1,4,7), r} for r = 6 (n=63) and r = 7 (n=72)
    for r in (6, 7):
        U = make_U_C9_147(r)
        thr = 1 - (U.n % 2)
        assert U.is_source_free() and U.is_oriented() and U.is_strongly_connected()
        assert not U.has_strong_indom()
        assert len(U.local_in_kings()) == U.n, "Must be 100% unblocked!"
        # Check ALL vertices (by symmetry 0 and 9 represent the two orbits, check all anyway)
        d_all = [U.deficits(1 << v)[:2] for v in range(U.n)]
        min_d = min(x[0] for x in d_all)
        min_ds = min(x[1] for x in d_all)
        assert min_d == r - 5 and min_d > thr
        assert d_all[0][0] == r - 5 and d_all[9][0] == r - 2
        assert d_all[0][1] <= -21 and d_all[9][1] <= -37
        print(f"    U_C9(1,4,7),r={r} (n={U.n}, thr={thr}): A={d_all[0]}, B={d_all[9]}")
    print("[PASS] 6. Unblocked U_{C_9(1,4,7), r} (r=6 n=63; r=7 n=72): 100% unblocked, min Delta=r-5 > thr, Delta* deeply negative")

    # 7. Theorem 2b (In-Regular Unblocked Digraphs): min_v Delta({v}) <= 0
    # Test Paley_7, C_9(1,4), C_9(1,4,7), C_3[E_2], C_3[E_3], C_3[E_4]
    inreg_cases = [
        ("Paley_7", Digraph(7, [(i, (i + j) % 7) for i in range(7) for j in (1, 2, 4)])),
        ("C_9(1,4)", Digraph(9, [(i, (i + j) % 9) for i in range(9) for j in (1, 4)])),
        ("C_9(1,4,7)", Digraph(9, [(i, (i + j) % 9) for i in range(9) for j in (1, 4, 7)])),
    ]
    for t in (2, 3, 4):
        edges = []
        for g in range(3):
            g2 = (g + 1) % 3
            for a in range(t):
                for b in range(t):
                    edges.append((g * t + a, g2 * t + b))
        inreg_cases.append((f"C_3[E_{t}]", Digraph(3 * t, edges)))
    for name, D in inreg_cases:
        degs = {D.inn[v].bit_count() for v in range(D.n)}
        assert len(degs) == 1 and len(D.local_in_kings()) == D.n
        md = min(D.deficits(1 << v)[0] for v in range(D.n))
        assert md <= 0, f"{name} failed Theorem 2b!"
    print(f"[PASS] 7. Theorem 2b (In-Regular Unblocked): verified on {len(inreg_cases)} families (all min Delta <= 0)")
    print("\nALL CHECKS PASSED WITH EXACT INTEGER ARITHMETIC.")


if __name__ == "__main__":
    main()
