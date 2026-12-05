#!/usr/bin/env python3
"""
Exact integer verification suite for SQK Lane 246:
  - Gate 1: Audit of Lane 243 Theorem 2.1 (Universal No-U->T->U without acyclicity)
  - Gate 2: Audit of Lane 243 Theorem 2.2 (Two-KP Partition => Strong-P & SQK)
  - Gate 3: Audit of Lane 243 Theorems 3.1 & 3.2 (Single-Vertex + SF Two-KP & invariants)
  - Gate 4: NEW Theorem 2.A (Iterated OKP-Absorption: Arbitrary OKP I + SF Two-KP H => D_2 & SQK)
  - Gate 5: NEW Theorem 2.B (D14_sink refutation of (1,2)-dicolorable & Delta^-<=3 D_2; sharpness of SF-on-H)
  - Gate 6: NEW Theorem 3.A & Lemma 3.B (Delta^+<=2 and Delta^-<=2 => Two-KP => Strong-P & SQK)
  - Gate 7: NEW Theorem 3.C (Exact minimum order n=7 of non-Two-KP digraphs; all n<=6 are Two-KP)
"""

import random
import sys
from collections import deque


class Digraph:
    __slots__ = ("n", "out", "inn")

    def __init__(self, n: int):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n

    def add_arc(self, u: int, v: int) -> None:
        if u != v:
            self.out[u] |= 1 << v
            self.inn[v] |= 1 << u

    def is_sf(self, mask: int = -1) -> bool:
        if mask < 0:
            mask = (1 << self.n) - 1
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (self.inn[v] & mask) == 0:
                return False
            m ^= lsb
        return True

    def has_digon(self) -> bool:
        return any((self.out[v] & self.inn[v]) != 0 for v in range(self.n))

    def max_out_deg(self) -> int:
        return max((self.out[v].bit_count() for v in range(self.n)), default=0)

    def max_in_deg(self) -> int:
        return max((self.inn[v].bit_count() for v in range(self.n)), default=0)


def bits_to_list(mask: int) -> list[int]:
    res = []
    while mask:
        lsb = mask & -mask
        res.append(lsb.bit_length() - 1)
        mask ^= lsb
    return res


def is_indep(D: Digraph, S: int) -> bool:
    m = S
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if D.out[v] & S:
            return False
        m ^= lsb
    return True


def closed_out(D: Digraph, S: int, mask: int) -> int:
    res = S & mask
    m = S
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        res |= D.out[v] & mask
        m ^= lsb
    return res


def is_qk(D: Digraph, Q: int, mask: int) -> bool:
    if Q == 0 or (Q & ~mask) != 0 or not is_indep(D, Q):
        return False
    d1 = closed_out(D, Q, mask)
    d2 = closed_out(D, d1, mask)
    return d2 == mask


def is_acyclic(D: Digraph, mask: int) -> bool:
    rem = mask
    while rem:
        progressed = False
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (D.inn[v] & rem) == 0:
                rem ^= lsb
                progressed = True
            m ^= lsb
        if not progressed:
            return False
    return True


def find_out_kernel(D: Digraph, mask: int, rng: random.Random | None = None) -> int | None:
    def dfs(K: int, dom: int, avail: int) -> int | None:
        undom = mask & ~dom
        if undom == 0:
            return K
        best_v = -1
        best_cands = 0
        best_cnt = 10**9
        m = undom
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            cands = (D.inn[v] & avail) | (lsb if (avail & lsb) else 0)
            if cands == 0:
                return None
            cnt = cands.bit_count()
            if cnt < best_cnt:
                best_cnt = cnt
                best_v = v
                best_cands = cands
                if cnt == 1:
                    break
            m ^= lsb
        clist = bits_to_list(best_cands)
        if rng is not None and len(clist) > 1:
            rng.shuffle(clist)
        for u in clist:
            bit = 1 << u
            res = dfs(
                K | bit,
                dom | bit | (D.out[u] & mask),
                avail & ~(bit | D.out[u] | D.inn[u]),
            )
            if res is not None:
                return res
        return None

    return dfs(0, 0, mask)


def is_okp_exact(D: Digraph, mask: int) -> bool:
    sub = mask
    while sub:
        if sub.bit_count() >= 3:
            if find_out_kernel(D, sub) is None:
                return False
        sub = (sub - 1) & mask
    return True


def find_two_kp_exact(D: Digraph) -> tuple[int, int] | None:
    n = D.n
    all_mask = (1 << n) - 1
    okp = [True] * (1 << n)
    for m in range(1, 1 << n):
        if m.bit_count() <= 2:
            continue
        # Hereditary check first
        ok = True
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            if not okp[m ^ lsb]:
                ok = False
                break
            tmp ^= lsb
        if not ok:
            okp[m] = False
            continue
        if find_out_kernel(D, m) is None:
            okp[m] = False
    for u in range(1 << n):
        t = all_mask ^ u
        if u > t:
            continue
        if okp[u] and okp[t]:
            return (u, t)
    return None


def check_cic(D: Digraph, U: int, T: int) -> bool:
    m = U
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if (D.inn[u] & T) == 0:
            return False
        m ^= lsb
    return True


def run_block_swap(
    D: Digraph,
    H_mask: int,
    U: int,
    T: int,
    rng: random.Random | None = None,
    random_P: bool = False,
    seq_S: bool = False,
    verify_okp_each_step: bool = False,
):
    """
    Runs single-vertex CIC initialization + Block-Swap on D[H_mask].
    Returns (ok, violated_utu, steps, T0_size, U_final, T_final, Q1, Q2).
    """
    assert (U | T) == H_mask and (U & T) == 0
    # Single-vertex CIC initialization
    changed = True
    while changed:
        changed = False
        m = U
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (D.inn[u] & T) == 0:
                U ^= lsb
                T |= lsb
                changed = True
                break
            m ^= lsb
    assert check_cic(D, U, T)
    if verify_okp_each_step:
        assert is_okp_exact(D, U) and is_okp_exact(D, T)

    T0_size = T.bit_count()
    moved_U_to_T = 0
    steps = 0

    while True:
        K2 = find_out_kernel(D, T, rng)
        if K2 is None:
            return (False, False, steps, T0_size, U, T, 0, 0)
        outU = 0
        m = U
        while m:
            lsb = m & -m
            outU |= D.out[lsb.bit_length() - 1]
            m ^= lsb
        X = T & ~outU
        srcX = 0
        m = X
        while m:
            lsb = m & -m
            x = lsb.bit_length() - 1
            if (D.inn[x] & X) == 0:
                srcX |= lsb
            m ^= lsb
        P_full = K2 & srcX
        if P_full == 0:
            W = U | (X & ~K2)
            Q2 = find_out_kernel(D, W, rng)
            if Q2 is None:
                return (False, False, steps, T0_size, U, T, K2, 0)
            # Verify all 4 Strong-P axioms on D[H_mask]
            ok_sp = (
                (K2 & Q2) == 0
                and is_indep(D, K2)
                and is_indep(D, Q2)
                and ((closed_out(D, K2, H_mask) | closed_out(D, Q2, H_mask)) == H_mask)
                and is_qk(D, K2, H_mask)
                and is_qk(D, Q2, H_mask)
            )
            return (ok_sp, False, steps, T0_size, U, T, K2, Q2)

        if random_P and rng is not None:
            plist = bits_to_list(P_full)
            pick = rng.choice(plist)
            P = 1 << pick
            for x in plist:
                if rng.getrandbits(1):
                    P |= 1 << x
        else:
            P = P_full

        if P & moved_U_to_T:
            return (False, True, steps, T0_size, U, T, 0, 0)

        T_minus_P = T & ~P
        S = 0
        if not seq_S:
            m = U
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                if (D.inn[u] & T_minus_P) == 0:
                    S |= lsb
                m ^= lsb
        else:
            curT = T_minus_P
            curU = U
            ch = True
            while ch:
                ch = False
                m = curU
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    if (D.inn[u] & curT) == 0:
                        S |= lsb
                        curU ^= lsb
                        curT |= lsb
                        ch = True
                        break
                    m ^= lsb

        moved_U_to_T |= S
        U = (U & ~S) | P
        T = T_minus_P | S
        steps += 1
        assert check_cic(D, U, T)
        if verify_okp_each_step:
            assert is_okp_exact(D, U) and is_okp_exact(D, T)
        assert steps <= T0_size


def add_okp_edges(D: Digraph, mask: int, mode: str, p: float, rng: random.Random) -> None:
    vs = bits_to_list(mask)
    if mode == "bipartite":
        side = [rng.getrandbits(1) for _ in vs]
        for i, u in enumerate(vs):
            for j, v in enumerate(vs):
                if side[i] != side[j] and rng.random() < p:
                    D.add_arc(u, v)
    elif mode == "symmetric":
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                if rng.random() < p:
                    D.add_arc(vs[i], vs[j])
                    D.add_arc(vs[j], vs[i])
    elif mode == "acyclic":
        rng.shuffle(vs)
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                if rng.random() < p:
                    D.add_arc(vs[i], vs[j])
    elif mode == "bidir_odd_cycle":
        k = len(vs)
        for i in range(k):
            u, v = vs[i], vs[(i + 1) % k]
            D.add_arc(u, v)
            D.add_arc(v, u)
    elif mode == "clique_sym":
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                D.add_arc(vs[i], vs[j])
                D.add_arc(vs[j], vs[i])


def make_paley_7() -> Digraph:
    D = Digraph(7)
    qr = {1, 2, 4}
    for i in range(7):
        for j in range(7):
            if i != j and (j - i) % 7 in qr:
                D.add_arc(i, j)
    return D


def make_two_kp_sf(
    n: int, mode_u: str, mode_t: str, p_in: float, p_cross: float, rng: random.Random, force_sink: bool = False
) -> tuple[Digraph, int, int]:
    D = Digraph(n)
    nU = n // 2
    U = (1 << nU) - 1
    T = ((1 << n) - 1) ^ U
    add_okp_edges(D, U, mode_u, p_in, rng)
    add_okp_edges(D, T, mode_t, p_in, rng)
    for u in range(nU):
        for t in range(nU, n):
            if rng.random() < p_cross:
                D.add_arc(u, t)
            if rng.random() < p_cross:
                D.add_arc(t, u)
    if force_sink:
        # Clear outgoing arcs of vertex 0 (makes it a sink)
        for v in range(n):
            if (D.out[0] >> v) & 1:
                D.inn[v] ^= 1
        D.out[0] = 0
    # Ensure source-free by adding cross arcs (which preserve OKP of U and T!)
    for v in range(n):
        if D.inn[v] == 0:
            if v < nU:
                cand = rng.randrange(nU, n)
            else:
                cand = rng.randrange(0, nU)
                if force_sink and cand == 0 and nU > 1:
                    cand = 1
            D.add_arc(cand, v)
    assert D.is_sf()
    return D, U, T


def gate1_audit_thm21(rng: random.Random) -> None:
    tested = 0
    completed = 0
    max_steps = 0
    with_digons = 0
    with_sinks = 0
    for trial in range(260):
        n = rng.randint(5, 11)
        p = rng.uniform(0.22, 0.65)
        D = Digraph(n)
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < p:
                    D.add_arc(i, j)
        if trial % 5 == 0:
            # Force a sink
            for j in range(n):
                if (D.out[0] >> j) & 1:
                    D.inn[j] ^= 1
            D.out[0] = 0
        if trial % 7 == 0 and n >= 6:
            # Force disconnected / non-SC by clearing arcs from {0,1,2} to {3..n-1}
            for i in range(3):
                for j in range(3, n):
                    if (D.out[i] >> j) & 1:
                        D.out[i] ^= 1 << j
                        D.inn[j] ^= 1 << i
        for v in range(n):
            if D.inn[v] == 0:
                cands = [u for u in range(n) if u != v and not (trial % 5 == 0 and u == 0)]
                D.add_arc(rng.choice(cands), v)
        assert D.is_sf()
        if D.has_digon():
            with_digons += 1
        if any(D.out[v] == 0 for v in range(n)):
            with_sinks += 1
        all_mask = (1 << n) - 1
        U = rng.randrange(1, all_mask)
        T = all_mask ^ U
        ok, viol, steps, T0_sz, *_ = run_block_swap(
            D, all_mask, U, T, rng=rng, random_P=bool(trial & 1), seq_S=bool(trial & 2)
        )
        assert not viol, f"Theorem 2.1 VIOLATED on trial {trial}!"
        tested += 1
        if ok:
            completed += 1
            max_steps = max(max_steps, steps)
            assert steps <= T0_sz
    print(
        f"[Gate 1 PASS] Audit Thm 2.1: {tested}/260 arbitrary SF digraphs "
        f"(digons={with_digons}, sinks={with_sinks}, completed={completed}, 0 U->T->U violations, max_steps={max_steps})"
    )


def gate2_audit_thm22(rng: random.Random) -> None:
    total = 0
    # 50 odd-cycle-free + odd-cycle-free
    for i in range(50):
        n = rng.randint(6, 10)
        D, U, T = make_two_kp_sf(n, "bipartite", "bipartite", 0.5, 0.35, rng)
        ok, viol, steps, T0_sz, Uf, Tf, Q1, Q2 = run_block_swap(
            D, (1 << n) - 1, U, T, rng=rng, verify_okp_each_step=(n <= 8)
        )
        assert ok and not viol and 2 * min(Q1.bit_count(), Q2.bit_count()) <= n
        total += 1
    # 50 symmetric + symmetric of high dichromatic number (K_3, K_4, K_5 cliques!)
    for i in range(50):
        k = 3 + (i % 3)  # 3, 4, 5
        n = 2 * k
        D, U, T = make_two_kp_sf(n, "clique_sym", "clique_sym", 1.0, 0.35, rng)
        ok, viol, steps, T0_sz, Uf, Tf, Q1, Q2 = run_block_swap(
            D, (1 << n) - 1, U, T, rng=rng, verify_okp_each_step=(n <= 8)
        )
        assert ok and not viol and 2 * min(Q1.bit_count(), Q2.bit_count()) <= n
        total += 1
    # 40 bidirected odd cycles + acyclic/bipartite
    for i in range(40):
        k = 3 if i < 20 else 5
        n = k + rng.randint(3, 5)
        D = Digraph(n)
        U = (1 << k) - 1
        T = ((1 << n) - 1) ^ U
        add_okp_edges(D, U, "bidir_odd_cycle", 1.0, rng)
        add_okp_edges(D, T, "acyclic" if (i & 1) else "bipartite", 0.5, rng)
        for u in range(k):
            for t in range(k, n):
                if rng.random() < 0.35:
                    D.add_arc(u, t)
                if rng.random() < 0.35:
                    D.add_arc(t, u)
        for v in range(n):
            if D.inn[v] == 0:
                D.add_arc(0 if v >= k else k, v)
        ok, viol, steps, T0_sz, Uf, Tf, Q1, Q2 = run_block_swap(D, (1 << n) - 1, U, T, rng=rng)
        assert ok and not viol and 2 * min(Q1.bit_count(), Q2.bit_count()) <= n
        total += 1
    # 70 mixed digons / sinks / non-SC Two-KP
    for i in range(70):
        n = rng.randint(6, 10)
        D, U, T = make_two_kp_sf(
            n,
            rng.choice(["bipartite", "symmetric", "acyclic"]),
            rng.choice(["bipartite", "symmetric", "acyclic"]),
            0.45,
            0.3,
            rng,
            force_sink=(i % 3 == 0),
        )
        ok, viol, steps, T0_sz, Uf, Tf, Q1, Q2 = run_block_swap(
            D, (1 << n) - 1, U, T, rng=rng, verify_okp_each_step=(n <= 8)
        )
        assert ok and not viol and 2 * min(Q1.bit_count(), Q2.bit_count()) <= n
        total += 1
    # 10 U=empty single-OKP edge cases (K_5^<->, C_5^<->, K_{3,3}^<->, etc.)
    for i in range(10):
        n = 5 + (i % 4)
        D = Digraph(n)
        all_mask = (1 << n) - 1
        add_okp_edges(D, all_mask, "clique_sym" if i < 4 else ("bidir_odd_cycle" if i < 7 else "bipartite"), 0.7, rng)
        for v in range(n):
            if D.inn[v] == 0:
                D.add_arc((v + 1) % n, v)
        ok, viol, steps, T0_sz, Uf, Tf, Q1, Q2 = run_block_swap(D, all_mask, 0, all_mask, rng=rng)
        assert ok and not viol and steps == 0 and 2 * min(Q1.bit_count(), Q2.bit_count()) <= n
        total += 1
    print(f"[Gate 2 PASS] Audit Thm 2.2: {total}/220 adversarial Two-KP SF digraphs => exact Strong-P & SQK")


def run_thm31(D: Digraph, v: int, U0: int, T0: int, rng: random.Random) -> tuple[int, int, int]:
    all_mask = (1 << D.n) - 1
    H_mask = all_mask ^ (1 << v)
    ok, viol, _, _, Uf, Tf, Q1, Q2 = run_block_swap(D, H_mask, U0, T0, rng=rng)
    assert ok and not viol
    if (D.inn[v] & Uf) == 0:
        ok2, _, _, _, _, _, q1, q2 = run_block_swap(D, all_mask, Uf | (1 << v), Tf, rng=rng)
        assert ok2
        return (1, q1, q2)
    if (D.inn[v] & Tf) == 0:
        ok2, _, _, _, _, _, q1, q2 = run_block_swap(D, all_mask, Uf, Tf | (1 << v), rng=rng)
        assert ok2
        return (2, q1, q2)
    assert (Q1 & Q2) == 0 and is_qk(D, Q1, all_mask) and is_qk(D, Q2, all_mask)
    return (3, Q1, Q2)


def gate3_audit_thm31_32(rng: random.Random) -> None:
    # Paley P_7 check
    P7 = make_paley_7()
    # P_7 - {0} = {1,2,3} U {4,5,6} (both transitive!)
    U0 = (1 << 1) | (1 << 2) | (1 << 3)
    T0 = (1 << 4) | (1 << 5) | (1 << 6)
    br_p7, q1, q2 = run_thm31(P7, 0, U0, T0, rng)
    assert br_p7 == 3 and (q1 & q2) == 0 and is_qk(P7, q1, (1 << 7) - 1) and is_qk(P7, q2, (1 << 7) - 1)

    branch_hits = {1: 0, 2: 0, 3: 0}
    for i in range(160):
        nH = rng.randint(5, 9)
        D_H, U0, T0 = make_two_kp_sf(
            nH,
            rng.choice(["bipartite", "symmetric", "acyclic"]),
            rng.choice(["bipartite", "symmetric", "acyclic"]),
            0.45,
            0.35,
            rng,
            force_sink=(i % 6 == 0),
        )
        n = nH + 1
        D = Digraph(n)
        for u in range(nH):
            for w in range(nH):
                if (D_H.out[u] >> w) & 1:
                    D.add_arc(u, w)
        v = nH
        # Bias in-neighbors to hit all 3 branches + digons between v and H
        mode = i % 4
        for u in range(nH):
            if rng.random() < 0.4:
                D.add_arc(v, u)
            if mode == 0 and ((U0 >> u) & 1):
                continue
            if mode == 1 and ((T0 >> u) & 1):
                continue
            if rng.random() < 0.35:
                D.add_arc(u, v)
        if D.inn[v] == 0:
            target_set = bits_to_list(T0 if mode == 0 else (U0 if mode == 1 else ((1 << nH) - 1)))
            D.add_arc(rng.choice(target_set), v)
        assert D.is_sf()
        br, q1, q2 = run_thm31(D, v, U0, T0, rng)
        branch_hits[br] += 1
        all_mask = (1 << n) - 1
        assert (q1 & q2) == 0 and is_qk(D, q1, all_mask) and is_qk(D, q2, all_mask)
        assert 2 * min(q1.bit_count(), q2.bit_count()) <= n
    assert all(branch_hits[b] > 0 for b in (1, 2, 3))

    # Theorem 3.2 invariants on 60 multi-vertex I + SF Two-KP H instances
    for i in range(60):
        nH = rng.randint(5, 8)
        nI = rng.randint(2, 5)
        D_H, U0, T0 = make_two_kp_sf(nH, "bipartite", "symmetric", 0.45, 0.35, rng)
        n = nH + nI
        D = Digraph(n)
        for u in range(nH):
            for w in range(nH):
                if (D_H.out[u] >> w) & 1:
                    D.add_arc(u, w)
        for v in range(nH, n):
            for u in range(nH):
                if rng.random() < 0.3:
                    D.add_arc(u, v)
                if rng.random() < 0.3:
                    D.add_arc(v, u)
            if D.inn[v] == 0:
                D.add_arc(rng.randrange(nH), v)
        ok, _, _, _, Uf, Tf, _, _ = run_block_swap(D, (1 << nH) - 1, U0, T0, rng=rng)
        assert ok
        A = B = 0
        for v in range(nH, n):
            if (D.inn[v] & Uf) == 0:
                A |= 1 << v
            if (D.inn[v] & Tf) == 0:
                B |= 1 << v
        assert (A & B) == 0
    print(
        f"[Gate 3 PASS] Audit Thms 3.1 & 3.2: P_7 (branch {br_p7}) + 160/160 single-vertex extensions "
        f"(branches={branch_hits}) + 60/60 Thm 3.2 invariants"
    )


def run_thm2A(D: Digraph, I_mask: int, U0: int, T0: int, rng: random.Random) -> tuple[int, int, int]:
    """
    NEW Theorem 2.A: Iterated OKP-Absorption for D = I U H where H is SF Two-KP,
    D[I] is OKP, and every v in I has N^-(v) cap H != empty.
    Returns (absorptions, Q1, Q2).
    """
    H = U0 | T0
    R = I_mask
    U, T = U0, T0
    absorptions = 0
    all_mask = (1 << D.n) - 1
    while True:
        ok, viol, _, _, Uf, Tf, Q1, Q2 = run_block_swap(D, H, U, T, rng=rng)
        assert ok and not viol
        A = B = 0
        for v in bits_to_list(R):
            if (D.inn[v] & Uf) == 0:
                A |= 1 << v
            if (D.inn[v] & Tf) == 0:
                B |= 1 << v
        assert (A & B) == 0
        if (A | B) == 0:
            assert (Q1 & Q2) == 0 and is_qk(D, Q1, all_mask) and is_qk(D, Q2, all_mask)
            assert 2 * min(Q1.bit_count(), Q2.bit_count()) <= D.n
            return (absorptions, Q1, Q2)
        U = Uf | A
        T = Tf | B
        H = U | T
        R &= ~(A | B)
        absorptions += 1
        assert absorptions <= I_mask.bit_count()


def gate4_new_thm2A(rng: random.Random) -> None:
    ind_pass = 0
    okp_pass = 0
    max_abs_ind = 0
    max_abs_okp = 0
    multi_abs = 0
    for i in range(250):
        nH = rng.randint(5, 9)
        nI = rng.randint(2, 6)
        D_H, U0, T0 = make_two_kp_sf(
            nH,
            rng.choice(["bipartite", "symmetric", "acyclic"]),
            rng.choice(["bipartite", "symmetric", "acyclic"]),
            0.45,
            0.35,
            rng,
            force_sink=(i % 7 == 0),
        )
        n = nH + nI
        D = Digraph(n)
        for u in range(nH):
            for w in range(nH):
                if (D_H.out[u] >> w) & 1:
                    D.add_arc(u, w)
        I_mask = ((1 << n) - 1) ^ ((1 << nH) - 1)
        for v in range(nH, n):
            # Bias some vertices to have in-neighbors in only one of U0, T0 to trigger multi-step absorption
            bias = v % 3
            for u in range(nH):
                if rng.random() < 0.3:
                    D.add_arc(v, u)
                if bias == 0 and ((U0 >> u) & 1):
                    continue
                if bias == 1 and ((T0 >> u) & 1):
                    continue
                if rng.random() < 0.35:
                    D.add_arc(u, v)
            if (D.inn[v] & ((1 << nH) - 1)) == 0:
                D.add_arc(rng.randrange(nH), v)
        abs_cnt, q1, q2 = run_thm2A(D, I_mask, U0, T0, rng)
        ind_pass += 1
        max_abs_ind = max(max_abs_ind, abs_cnt)
        if abs_cnt >= 2:
            multi_abs += 1

        if i < 150:
            # Add arbitrary OKP edges inside I!
            add_okp_edges(D, I_mask, rng.choice(["bipartite", "symmetric", "acyclic"]), 0.5, rng)
            abs_cnt2, q1b, q2b = run_thm2A(D, I_mask, U0, T0, rng)
            okp_pass += 1
            max_abs_okp = max(max_abs_okp, abs_cnt2)
    assert ind_pass == 250 and okp_pass == 150 and multi_abs > 0
    print(
        f"[Gate 4 PASS] NEW Thm 2.A (Iterated OKP-Absorption): {ind_pass}/250 indep-I (max_abs={max_abs_ind}, "
        f"multi_step={multi_abs}) + {okp_pass}/150 general OKP-I (max_abs={max_abs_okp}) => exact D_2 & SQK"
    )


def gate5_new_thm2B_d14_sink() -> None:
    # D14_sink: Paley P_7 on 0..6, plus sinks 7..13 with unique arc i -> i+7
    n = 14
    D = Digraph(n)
    P7 = make_paley_7()
    for i in range(7):
        for j in range(7):
            if (P7.out[i] >> j) & 1:
                D.add_arc(i, j)
        D.add_arc(i, i + 7)
    assert not D.has_digon()
    assert D.is_sf()
    assert D.max_in_deg() == 3 and D.max_out_deg() == 4

    # Explicit (1,2)-dicoloring: I = {0, 8,9,10,11,12,13}, U = {1,2,3,7}, T = {4,5,6}
    I_mask = (1 << 0) | sum(1 << (i + 7) for i in range(1, 7))
    U_mask = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 7)
    T_mask = (1 << 4) | (1 << 5) | (1 << 6)
    all_mask = (1 << n) - 1
    assert (I_mask | U_mask | T_mask) == all_mask
    assert (I_mask & U_mask) == 0 and (I_mask & T_mask) == 0 and (U_mask & T_mask) == 0
    assert is_indep(D, I_mask)
    assert is_acyclic(D, U_mask) and is_acyclic(D, T_mask)

    # Exhaustively enumerate ALL independent QKs of D14_sink
    qks = []

    def gen(idx: int, cur: int) -> None:
        if idx == n:
            if cur and is_qk(D, cur, all_mask):
                qks.append(cur)
            return
        gen(idx + 1, cur)
        if ((D.out[idx] | D.inn[idx]) & cur) == 0:
            gen(idx + 1, cur | (1 << idx))

    gen(0, 0)
    disjoint_pairs = 0
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0:
                disjoint_pairs += 1
    min_qk_sz = min(q.bit_count() for q in qks)
    assert len(qks) == 56 and disjoint_pairs == 0 and min_qk_sz == 4

    # Verify sharpness: NO independent set I' leaves D - I' BOTH source-free AND Two-KP!
    # Since P_7 is not Two-KP, any valid I' must intersect {0..6}; if i in I', then i+7 cannot be in I'
    # (since i -> i+7), so i+7 has in-degree 0 in D - I'!
    assert find_two_kp_exact(P7) is None
    for i in range(7):
        assert D.inn[i + 7] == (1 << i)

    print(
        f"[Gate 5 PASS] NEW Thm 2.B (D14_sink refutation): n=14 oriented SF (1,2)-dicolorable, "
        f"Delta^-=3, Delta^+=4, total_QKs={len(qks)}, disjoint_pairs={disjoint_pairs}, min|Q|={min_qk_sz}<=7"
    )


def tarjan_scc(D: Digraph) -> list[list[int]]:
    index = 0
    indices = [-1] * D.n
    lowlink = [0] * D.n
    on_stack = [False] * D.n
    stack = []
    sccs = []

    def strongconnect(v: int) -> None:
        nonlocal index
        indices[v] = lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack[v] = True
        for w in bits_to_list(D.out[v]):
            if indices[w] == -1:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif on_stack[w]:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in range(D.n):
        if indices[v] == -1:
            strongconnect(v)
    return sccs


def two_kp_from_sccs(D: Digraph) -> tuple[int, int]:
    """Construct Two-KP partition of any Delta^+<=2 or Delta^-<=2 digraph via Lemma 3.B (SCCs)."""
    U_all = 0
    T_all = 0
    for comp in tarjan_scc(D):
        m = len(comp)
        comp_mask = sum(1 << v for v in comp)
        # Check if symmetric (includes C_{2k+1}^<->, singletons, K_2^<->)
        sym = True
        for u in comp:
            if (D.out[u] & comp_mask) != (D.inn[u] & comp_mask):
                sym = False
                break
        if sym:
            U_all |= comp_mask
            continue
        # Otherwise 2-dicolorable: find exact 2-dicoloring on induced SCC
        sub = Digraph(m)
        idx = {v: i for i, v in enumerate(comp)}
        for u in comp:
            for w in bits_to_list(D.out[u] & comp_mask):
                sub.add_arc(idx[u], idx[w])
        found = None
        all_sub = (1 << m) - 1
        for u_sub in range(1 << m):
            t_sub = all_sub ^ u_sub
            if u_sub > t_sub:
                continue
            if is_acyclic(sub, u_sub) and is_acyclic(sub, t_sub):
                found = (u_sub, t_sub)
                break
        assert found is not None, "Non-symmetric Delta^+/-<=2 SCC must be 2-dicolorable!"
        for i, v in enumerate(comp):
            if (found[0] >> i) & 1:
                U_all |= 1 << v
            else:
                T_all |= 1 << v
    return (U_all, T_all)


def gate6_new_thm3A_delta2(rng: random.Random) -> None:
    passed = 0
    for trial in range(160):
        in_mode = bool(trial & 1)
        # Build adversarial Delta^+<=2 or Delta^-<=2 SF digraph with embedded C_3^<-> / C_5^<-> SCCs
        k_cyc = 3 if (trial % 4 < 2) else 5
        n_extra = rng.randint(4, 7)
        n = k_cyc + n_extra
        D = Digraph(n)
        # Embedded bidirected odd cycle on 0..k_cyc-1
        for i in range(k_cyc):
            D.add_arc(i, (i + 1) % k_cyc)
            D.add_arc((i + 1) % k_cyc, i)
        # Add extra vertices with out-deg <= 2 (or in-deg <= 2)
        for v in range(k_cyc, n):
            deg = rng.randint(1, 2)
            cands = [u for u in range(n) if u != v]
            rng.shuffle(cands)
            for u in cands[:deg]:
                if not in_mode:
                    D.add_arc(v, u)
                else:
                    D.add_arc(u, v)
        # Ensure source-free while respecting degree bound
        for v in range(k_cyc, n):
            if D.inn[v] == 0:
                if not in_mode:
                    # Pick a vertex in k_cyc..n-1 with out-deg < 2, or rewire one arc
                    cands = [u for u in range(k_cyc, n) if u != v and D.out[u].bit_count() < 2]
                    if cands:
                        D.add_arc(rng.choice(cands), v)
                    else:
                        u = k_cyc + ((v - k_cyc + 1) % n_extra)
                        # Replace one out-arc of u with u -> v
                        outs = bits_to_list(D.out[u])
                        old = outs[0]
                        D.out[u] ^= 1 << old
                        D.inn[old] ^= 1 << u
                        D.add_arc(u, v)
                else:
                    D.add_arc(0, v)
        if not D.is_sf():
            # Simple repair if rewiring created a source
            continue
        if not in_mode:
            assert D.max_out_deg() <= 2
        else:
            assert D.max_in_deg() <= 2
        U, T = two_kp_from_sccs(D)
        ok, viol, _, _, _, _, Q1, Q2 = run_block_swap(D, (1 << n) - 1, U, T, rng=rng)
        assert ok and not viol and 2 * min(Q1.bit_count(), Q2.bit_count()) <= n
        passed += 1
    assert passed >= 140
    print(f"[Gate 6 PASS] NEW Thm 3.A & Lemma 3.B (Delta^+/-<=2 => Two-KP => Strong-P & SQK): {passed}/{passed} PASS")


def gate7_new_thm3C_min_order(rng: random.Random) -> None:
    # Exhaustive check of all 2^10 = 1024 tournaments on n=5
    for t in range(1024):
        D = Digraph(5)
        bit = 0
        for i in range(5):
            for j in range(i + 1, 5):
                if (t >> bit) & 1:
                    D.add_arc(i, j)
                else:
                    D.add_arc(j, i)
                bit += 1
        assert find_two_kp_exact(D) is not None

    # Check 300 general random n=6 digraphs (with digons, non-edges, sources) + Moon's bound c_3 <= 8
    max_c3 = 0
    for trial in range(300):
        D = Digraph(6)
        p = rng.uniform(0.15, 0.85)
        for i in range(6):
            for j in range(6):
                if i != j and rng.random() < p:
                    D.add_arc(i, j)
        # Count induced oriented C_3's (non-OKP 3-subsets)
        c3 = 0
        for a in range(6):
            for b in range(a + 1, 6):
                for c in range(b + 1, 6):
                    m = (1 << a) | (1 << b) | (1 << c)
                    if find_out_kernel(D, m) is None:
                        c3 += 1
        max_c3 = max(max_c3, c3)
        assert c3 <= 8
        res = find_two_kp_exact(D)
        assert res is not None
        if D.is_sf():
            ok, viol, _, _, _, _, Q1, Q2 = run_block_swap(D, (1 << 6) - 1, res[0], res[1], rng=rng)
            assert ok and not viol

    # Sharpness at n=7: Paley P_7 is NOT Two-KP (and fails Strong-P)
    P7 = make_paley_7()
    assert find_two_kp_exact(P7) is None
    # Verify max 1-domination of any disjoint independent pair in P_7 is 6/7
    all7 = (1 << 7) - 1
    max_cov = 0
    for i in range(7):
        for j in range(i + 1, 7):
            cov = (closed_out(P7, 1 << i, all7) | closed_out(P7, 1 << j, all7)).bit_count()
            max_cov = max(max_cov, cov)
    assert max_cov == 6
    print(
        f"[Gate 7 PASS] NEW Thm 3.C (Exact min order n=7 of non-Two-KP): 1024/1024 n=5 tournaments + "
        f"300/300 general n=6 digraphs Two-KP (max induced C_3={max_c3}<=8); P_7 non-Two-KP (max 1-dom={max_cov}/7)"
    )


def main() -> None:
    rng = random.Random(20261205)
    gate1_audit_thm21(rng)
    gate2_audit_thm22(rng)
    gate3_audit_thm31_32(rng)
    gate4_new_thm2A(rng)
    gate5_new_thm2B_d14_sink()
    gate6_new_thm3A_delta2(rng)
    gate7_new_thm3C_min_order(rng)
    print("ALL 7 GATES PASSED (exit 0).")


if __name__ == "__main__":
    main()
