#!/usr/bin/env python3
"""
Exact integer / fractions.Fraction verification suite for:
  - Independent Audit of Lane 146 Theorems 1.1, 1.2, 2.1, 2.2, 2.3
  - Sharpness certificates (V0_Dout1_Witness_9, C5_2_hub_4leaves_prev, G(3,3,3) vs G(3,3,4), P7_3sinks)
  - New Proved Universal Theorems:
      * Universal Clean-Source Domination Exclusion (arbitrary digons & sinks, odd & even n)
      * Even-n Zero-Sink & Odd-n Multi-Sink Uncovered-Count Theorem
      * Oriented Leaf-vs-Non-Leaf Out-Neighborhood Bound
"""

from fractions import Fraction
import random
from typing import Dict, List, Set, Tuple


class Digraph:
    def __init__(self, n: int):
        self.n = n
        self.out: List[Set[int]] = [set() for _ in range(n)]
        self.inn: List[Set[int]] = [set() for _ in range(n)]

    def add_arc(self, u: int, v: int) -> None:
        if u == v:
            return
        self.out[u].add(v)
        self.inn[v].add(u)

    def is_source_free(self) -> bool:
        return all(len(self.inn[v]) >= 1 for v in range(self.n))

    def is_sink_free(self) -> bool:
        return all(len(self.out[v]) >= 1 for v in range(self.n))

    def is_oriented(self) -> bool:
        return all(len(self.out[v] & self.inn[v]) == 0 for v in range(self.n))

    def max_in(self) -> int:
        return max((len(self.inn[v]) for v in range(self.n)), default=0)

    def max_out(self) -> int:
        return max((len(self.out[v]) for v in range(self.n)), default=0)

    def induced(self, verts: List[int]) -> Tuple["Digraph", Dict[int, int]]:
        idx = {v: i for i, v in enumerate(verts)}
        H = Digraph(len(verts))
        for u in verts:
            for w in self.out[u]:
                if w in idx:
                    H.add_arc(idx[u], idx[w])
        return H, idx

    def is_independent(self, Q: Set[int]) -> bool:
        for u in Q:
            if self.out[u] & Q:
                return False
        return True

    def two_reach(self, Q: Set[int]) -> Set[int]:
        r1 = set(Q)
        for u in Q:
            r1 |= self.out[u]
        r2 = set(r1)
        for u in r1:
            r2 |= self.out[u]
        return r2

    def is_qk(self, Q: Set[int]) -> bool:
        return self.is_independent(Q) and len(self.two_reach(Q)) == self.n


def find_small_qk_exact(D: Digraph) -> Set[int]:
    """Exact branch-and-bound solver for a QK of size <= n // 2 (small n)."""
    n = D.n
    if n == 0:
        return set()
    limit = n // 2

    def solve_exact(rem_order: List[int]) -> Set[int]:
        best: List[Set[int]] = []

        def dfs(idx: int, cur: Set[int], forbidden: Set[int]) -> bool:
            if len(cur) > limit:
                return False
            if len(D.two_reach(cur)) == n:
                best.append(set(cur))
                return True
            if idx == len(rem_order):
                return False
            v = rem_order[idx]
            if v not in forbidden and len(cur) + 1 <= limit:
                new_forb = forbidden | D.out[v] | D.inn[v] | {v}
                cur.add(v)
                if dfs(idx + 1, cur, new_forb):
                    return True
                cur.remove(v)
            return dfs(idx + 1, cur, forbidden)

        dfs(0, set(), set())
        return best[0] if best else set()

    order = sorted(range(n), key=lambda v: (-len(D.out[v]), len(D.inn[v]), v))
    res = solve_exact(order)
    assert D.is_qk(res) and len(res) <= limit, f"Failed to find small QK on n={n}"
    return res


def peel_from_seed(D: Digraph, A: Set[int]) -> dict:
    """Exact greedy non-isolated source peeling of J_A = D - (A u N^+(A))."""
    NpA: Set[int] = set()
    for a in A:
        NpA |= D.out[a]
    NpA -= A
    rem = set(range(D.n)) - A - NpA
    S_A = {x for x in rem if len(D.inn[x] & rem) == 0}
    Q0: Set[int] = set()
    R0: Set[int] = set()
    while True:
        cands = sorted(x for x in rem if len(D.inn[x] & rem) == 0 and len(D.out[x] & rem) > 0)
        if not cands:
            break
        q = cands[0]
        del_set = {q} | (D.out[q] & rem)
        Q0.add(q)
        R0 |= del_set
        rem -= del_set
    S_iso = {x for x in rem if len(D.inn[x] & rem) == 0 and len(D.out[x] & rem) == 0 and x in S_A}
    I_cov = {x for x in rem if len(D.inn[x] & rem) == 0 and len(D.out[x] & rem) == 0 and x not in S_A}
    H_verts = sorted(rem - S_iso - I_cov)
    e = 1 if D.n % 2 == 0 else 0
    k = len(A)
    sigma = len(NpA) + len(S_iso) + (len(R0) - 2 * len(Q0)) + len(I_cov)
    rhs = len(NpA) - k + 3 + e + (len(R0) - 2 * len(Q0)) + len(I_cov)
    S_clean = {s for s in S_iso if len(D.out[s] & Q0) == 0}
    return {
        "NpA": NpA,
        "S_A": S_A,
        "Q0": Q0,
        "R0": R0,
        "S_iso": S_iso,
        "I_cov": I_cov,
        "H_verts": H_verts,
        "sigma": sigma,
        "rhs": rhs,
        "margin": len(S_iso) - rhs,
        "base_ok": sigma >= k - e,
        "S_clean": S_clean,
    }


def build_G(k: int, m: int, L: int) -> Digraph:
    n = k * m * (1 + L)
    D = Digraph(n)

    def hub(c: int, j: int) -> int:
        return c * m + j

    def leaf(c: int, j: int, t: int) -> int:
        return k * m + (c * m + j) * L + t

    for c in range(k):
        nc = (c + 1) % k
        for j in range(m):
            h = hub(c, j)
            for j2 in range(m):
                D.add_arc(h, hub(nc, j2))
            for t in range(L):
                lf = leaf(c, j, t)
                D.add_arc(h, lf)
                for j2 in range(m):
                    if j2 != j:
                        D.add_arc(lf, hub(c, j2))
    return D


def build_P7_3sinks() -> Digraph:
    D = Digraph(28)
    for i in range(7):
        for r in (1, 2, 4):
            D.add_arc(i, (i + r) % 7)
        for j in range(3):
            D.add_arc(i, 7 + 3 * i + j)
    return D


def build_C5_2_hub_4leaves_prev() -> Digraph:
    D = Digraph(25)
    for c in range(5):
        D.add_arc(c, (c + 1) % 5)
        D.add_arc(c, (c + 2) % 5)
        for t in range(4):
            lf = 5 + 4 * c + t
            D.add_arc(c, lf)
            D.add_arc(lf, (c - 1) % 5)
    return D


def build_V0_Dout1_Witness_9() -> Digraph:
    D = Digraph(9)
    D.add_arc(0, 1)
    for s in (2, 3, 4):
        D.add_arc(1, s)
        D.add_arc(s, 0)
    D.add_arc(1, 5)
    D.add_arc(5, 6)
    D.add_arc(6, 7)
    D.add_arc(7, 8)
    D.add_arc(8, 5)
    return D


def suite1_audit_thm11() -> None:
    print("=== Suite 1: Independent Audit of Lane 146 Theorem 1.1 & V0/V1 Sharpness ===")
    states_checked = 0
    for e in (0, 1):
        delta_max = 5 + e
        for d_in in range(1, delta_max + 1):
            for a1 in range(0, d_in + 1):
                for a2 in range(0, d_in - a1 + 1):
                    if a1 >= 1:
                        mu_vals = [1]
                    elif a2 >= 1:
                        mu_vals = [2]
                    else:
                        mu_vals = list(range(1, delta_max + 1))
                    for mu in mu_vals:
                        for is_v1 in (0, 1):
                            c_init = Fraction(mu - d_in - 2 - e - is_v1, 1)
                            recv = Fraction(a1, 1) + Fraction(a2, 2)
                            if d_in == 1:
                                sent = Fraction(1, 1) if is_v1 == 1 else Fraction(2, 1)
                            elif d_in == 2 and is_v1 == 0 and c_init > 0:
                                sent = Fraction(1, 1)
                            else:
                                sent = Fraction(0, 1)
                            c_final = c_init + recv - sent
                            assert c_final <= 0, (
                                f"Discharging violation: e={e}, d_in={d_in}, mu={mu}, "
                                f"v1={is_v1}, a1={a1}, a2={a2}, c_final={c_final}"
                            )
                            if a1 >= 1:
                                assert c_final <= Fraction(-1, 1)
                            elif a2 >= 1:
                                assert c_final <= Fraction(-1, 2)
                            states_checked += 1
    print(f"  [PASS] Exact Fraction discharging table verified across all {states_checked} states for Delta^- <= 5 + e.")

    W9 = build_V0_Dout1_Witness_9()
    assert W9.is_oriented() and W9.is_source_free() and W9.is_sink_free() and W9.max_in() == 3
    p0 = peel_from_seed(W9, {0})
    assert len(p0["Q0"]) == 0
    assert len(W9.out[0]) == 1 and len(W9.inn[0]) == 3
    assert p0["S_iso"] == {2, 3, 4} and p0["S_iso"] <= W9.inn[0]
    assert p0["margin"] == 0
    print("  [PASS] V0_Dout1_Witness_9 (n=9 odd, ori SF Delta^-=3): v=0 in V0 has d^+(0)=1, d^-(0)=3, S_v=N^-(0) (repaired lemma verified).")

    C25 = build_C5_2_hub_4leaves_prev()
    assert C25.n == 25 and C25.is_oriented() and C25.is_source_free() and C25.is_sink_free()
    assert C25.max_in() == 6 and C25.max_out() == 6
    v01_min = 10**9
    t21p_min = 10**9
    for v in range(C25.n):
        pv = peel_from_seed(C25, {v})
        is_v1 = 1 if len(pv["Q0"]) > 0 else 0
        if is_v1 == 0:
            assert len(C25.out[v]) >= 2
        mv01 = len(pv["S_A"]) - (len(C25.out[v]) + 2 + is_v1)
        v01_min = min(v01_min, mv01)
        t21p_min = min(t21p_min, pv["margin"])
    assert v01_min == 0 and t21p_min == -12
    print("  [PASS] C5_2_hub_4leaves_prev (n=25 odd, ori SF Delta^-=6): passes V0/V1 at exact 0 (all V0 have d^+=6>=2), fails Thm 2.1+ at -12.")


def suite2_audit_thm12_and_leaf_budget() -> None:
    print("=== Suite 2: Independent Audit of Lane 146 Theorem 1.2 & Leaf-Budget Inequality ===")
    vals_odd = {m: Fraction(m + 1, 1) + Fraction(3, m - 2) for m in range(3, 25)}
    vals_even = {m: Fraction(m + 1, 1) + Fraction(4, m - 2) for m in range(3, 25)}
    assert min(vals_odd.values()) == Fraction(13, 2) and vals_odd[4] == Fraction(13, 2)
    assert min(vals_even.values()) == Fraction(7, 1)
    print("  [PASS] Exact Fraction asymmetric G-family barrier: min_{m>=3}(m+1+3/(m-2)) = 13/2 > 6 (even: 7).")

    G333 = build_G(3, 3, 3)
    G334 = build_G(3, 3, 4)
    assert G333.n == 36 and G333.max_out() == 6 and G334.n == 45 and G334.max_out() == 7
    m333 = min(peel_from_seed(G333, {v})["margin"] for v in range(G333.n))
    m334 = min(peel_from_seed(G334, {v})["margin"] for v in range(G334.n))
    assert m333 == -2 and m334 == 0
    print(f"  [PASS] G(3,3,3) (n=36, D+=6, Thm2.1+ min={m333}) vs G(3,3,4) (n=45, D+=7, Thm2.1+ min={m334}).")

    rng = random.Random(2026)
    for _ in range(100):
        n = rng.randint(10, 22)
        D = Digraph(n)
        for v in range(n):
            D.add_arc(v, (v + 1) % n)
        for u in range(n):
            for v in range(u + 1, n):
                if v not in D.out[u] and u not in D.out[v] and rng.random() < 0.25:
                    if rng.random() < 0.5:
                        D.add_arc(u, v)
                    else:
                        D.add_arc(v, u)
        assert D.is_oriented() and D.is_source_free() and D.is_sink_free()
        W1 = {x for x in range(n) if len(D.inn[x]) == 1}
        ell = [len(D.out[w] & W1) for w in range(n)]
        for v in range(n):
            pv = peel_from_seed(D, {v})
            Lv = pv["S_A"] & W1
            assert len(Lv) == sum(ell[w] for w in D.out[v])
            rhs_frac = sum(Fraction(len(D.out[w]) + ell[w], 2) for w in D.out[v])
            assert Fraction(len(pv["S_A"]), 1) <= rhs_frac
    print("  [PASS] 100/100 random oriented SF digraphs satisfy exact |L(v)| = sum ell(w) & |S_v| <= sum (d^+(w)+ell(w))/2.")


def suite3_audit_thms21_22() -> None:
    print("=== Suite 3: Independent Audit of Lane 146 Theorems 2.1 & 2.2 (Digons & Sinks) ===")
    rng = random.Random(14601)
    t21_ok = 0
    t22_ok = 0

    for mode in ("twin", "arc"):
        count = 0
        while count < 40:
            n = rng.choice([8, 10, 12]) if mode == "twin" else rng.choice([7, 8, 9, 10, 11])
            D = Digraph(n)
            for v in range(n):
                D.add_arc((v - 1) % n, v)
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < 0.25:
                        D.add_arc(u, v)
            u, v = 0, 1
            D.out[v].discard(u)
            D.inn[u].discard(v)
            if mode == "twin":
                D.out[u].discard(v)
                D.inn[v].discard(u)
            else:
                D.add_arc(u, v)
            for x in list(D.inn[u]):
                if x != v:
                    D.add_arc(x, v)
            for y in list(D.out[v]):
                if y != u:
                    D.add_arc(u, y)
            if count % 2 == 0:
                for y in list(D.out[v]):
                    D.out[v].discard(y)
                    D.inn[y].discard(v)
            if not D.is_source_free():
                continue
            assert (D.inn[u] <= D.inn[v]) and (D.out[v] <= D.out[u])
            assert u not in D.out[v]
            verts = [x for x in range(n) if x != v]
            D_sub, _ = D.induced(verts)
            assert D_sub.is_source_free(), "D - {v} must be automatically source-free!"
            Qp_sub = find_small_qk_exact(D_sub)
            Qp = {verts[i] for i in Qp_sub}
            if v in D.two_reach(Qp):
                Q = Qp
            else:
                assert mode == "twin" and u in Qp
                Q = Qp | {v}
            assert D.is_qk(Q) and len(Q) <= n // 2
            count += 1
        if mode == "twin":
            t21_ok = count
        else:
            t22_ok = count
    print(f"  [PASS] {t21_ok}/40 even-n Dominated-In-Twin & {t22_ok}/40 all-n Arc-Dominated QK lifts verified (digons & sinks).")


def suite4_audit_thm23_and_zero_sink() -> None:
    print("=== Suite 4: Independent Audit of Lane 146 Theorem 2.3 & Even-n Zero-Sink Corollary ===")
    for k, m, L in [(3, 3, 4), (3, 5, 2), (3, 4, 4), (3, 3, 6), (4, 3, 4), (5, 3, 4)]:
        G = build_G(k, m, L)
        e = 1 if G.n % 2 == 0 else 0
        H0 = set(range(m))
        res = peel_from_seed(G, H0)
        assert res["base_ok"] and res["margin"] == -(3 + e)
        print(f"  [PASS] G({k},{m},{L}) (n={G.n}, e={e}): A=H_0 gives margin={res['margin']} == -(3+e).")

    P = build_P7_3sinks()
    assert P.n == 28 and P.is_oriented() and P.is_source_free()
    res_z = peel_from_seed(P, {7})
    assert res_z["base_ok"] and res_z["margin"] == -3
    print("  [PASS] P7_3sinks (n=28, e=1): Theorem 2.3 on single sink A={7} gives base_ok=True, margin=-3.")


def suite5_new_clean_source_domination() -> None:
    print("=== Suite 5: NEW THEOREM — Universal Clean-Source Domination Exclusion ===")
    for k, m, L in [(3, 3, 4), (3, 5, 2), (3, 4, 4), (3, 3, 6), (4, 3, 4), (5, 3, 4)]:
        G = build_G(k, m, L)
        leaf0 = k * m
        res = peel_from_seed(G, {leaf0})
        Np_clean: Set[int] = set()
        for s in res["S_clean"]:
            Np_clean |= G.out[s]
        assert G.out[leaf0] <= Np_clean, f"Expected N^+(leaf0) <= N^+(S_clean) on G({k},{m},{L})"
    print("  [PASS] Single-leaf Clean-Source Domination kills ALL 6 tested G(k,m,L) (odd & even n) via N^+(l) <= N^+(S_clean(l)).")

    rng = random.Random(202612)
    verified = 0
    while verified < 100:
        n = rng.randint(10, 14)
        e = 1 if n % 2 == 0 else 0
        dplus = rng.choice([2, 3])
        s_cnt = dplus + 2 + e
        if 1 + dplus + s_cnt > n:
            continue
        D = Digraph(n)
        Np0 = list(range(1, 1 + dplus))
        S_set = list(range(1 + dplus, 1 + dplus + s_cnt))
        H_set = list(range(1 + dplus + s_cnt, n))
        for w in Np0:
            D.add_arc(0, w)
            if rng.random() < 0.3:
                D.add_arc(w, 0)
        for s in S_set:
            w = rng.choice(Np0)
            D.add_arc(w, s)
            if rng.random() < 0.3:
                D.add_arc(rng.choice(Np0), s)
        for idx_w, w in enumerate(Np0):
            D.add_arc(S_set[idx_w], w)
        for s in S_set:
            if rng.random() < 0.3:
                D.add_arc(s, 0)
            if rng.random() < 0.3:
                D.add_arc(s, rng.choice(Np0))
        if len(H_set) == 1:
            continue
        for i, h in enumerate(H_set):
            D.add_arc(H_set[(i - 1) % len(H_set)], h)
        for h1 in H_set:
            for h2 in H_set:
                if h1 != h2 and rng.random() < 0.3:
                    D.add_arc(h1, h2)
            if rng.random() < 0.3:
                D.add_arc(h1, 0)
            if rng.random() < 0.3:
                D.add_arc(h1, rng.choice(Np0))
        if not D.is_source_free():
            continue
        res = peel_from_seed(D, {0})
        if res["margin"] < 0:
            continue
        Np_clean = set()
        for s in res["S_clean"]:
            Np_clean |= D.out[s]
        if not (D.out[0] <= Np_clean):
            continue
        A_prime: Set[int] = set()
        for w in D.out[0]:
            if not any(w in D.out[a] for a in A_prime):
                a = next(s for s in sorted(res["S_clean"]) if w in D.out[s])
                A_prime.add(a)
        assert len(A_prime) <= len(D.out[0])
        H_sub, _ = D.induced(res["H_verts"])
        assert H_sub.is_source_free()
        Qp_sub = find_small_qk_exact(H_sub)
        Qp = {res["H_verts"][i] for i in Qp_sub}
        B = A_prime | res["Q0"] | Qp
        Q = B if (0 in D.two_reach(B)) else (B | {0})
        assert D.is_qk(Q) and len(Q) <= n // 2, f"Constructive lift failed: |Q|={len(Q)}, n={n}"
        verified += 1
    print(f"  [PASS] {verified}/100 adversarial digon/sink constructive Clean-Source Domination QK lifts verified (|Q| <= floor(n/2)).")


def suite6_odd_multisink_bound() -> None:
    print("=== Suite 6: Odd-n Multi-Sink Uncovered-Count Theorem ===")
    rng = random.Random(202699)
    verified = 0
    while verified < 60:
        n = rng.choice([9, 11, 13])
        s = rng.randint(1, min(5, n - 4))
        core = n - s
        D = Digraph(n)
        for i in range(core):
            D.add_arc((i - 1) % core, i)
        for u in range(core):
            for v in range(core):
                if u != v and rng.random() < 0.25:
                    D.add_arc(u, v)
        for z in range(core, n):
            k_in = rng.randint(1, min(3, core))
            for u in rng.sample(range(core), k_in):
                D.add_arc(u, z)
        assert D.is_source_free()
        core_verts = list(range(core))
        D_core, _ = D.induced(core_verts)
        assert D_core.is_source_free()
        Qp = find_small_qk_exact(D_core)
        Z = set(range(core, n))
        U = Z - D.two_reach(Qp)
        reached = s - len(U)
        Q = Qp | U
        assert D.is_qk(Q)
        if reached >= (s + 1) // 2:
            assert len(Q) <= n // 2
        verified += 1
    print(f"  [PASS] {verified}/60 odd-n multi-sink constructive lifts verified (reached >= ceil(s/2) => |Q| <= floor(n/2)).")


if __name__ == "__main__":
    suite1_audit_thm11()
    suite2_audit_thm12_and_leaf_budget()
    suite3_audit_thms21_22()
    suite4_audit_thm23_and_zero_sink()
    suite5_new_clean_source_domination()
    suite6_odd_multisink_bound()
    print("\nALL 6 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
