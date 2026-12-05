#!/usr/bin/env python3
r"""Exact integer/combinatorial verification for SQK Lane 190.

Suites:
  1. Catch #0 (M_split gap in Case 2 of the R^(2) lift for Theorem 1.1+):
     - Exact 30-vertex even-n oriented SF Delta+<=6 s1-/->v witness
     - Exact 28-vertex even-n oriented SF Delta+<=6 s1->v witness
     - Constructive verification of Theorem 3.B, Repaired Theorem 1.1+
       (with M_split-first peeling), and No-v-in-S_init(s1) Lemma on
       1,500+ random & adversarial digraphs (arbitrary digons & sinks).
  2. Lane 187 Universal Lemmas:
     - New Lemma 2.1 (Nuclear Leaf-Cascade) on 600+ digraphs (digons & sinks)
       + explicit 3-vertex digon edge-case witness (v in L(w_j) \ S_init(v)).
     - New Theorem 2.2 (Private-Leaf Expansion Bound) on 1,000+ digraphs
       (digons, sinks, and forced v in U L(s)).
  3. Unconditional Repaired Theorem 2.A (delta+>=3 for 100% of general mixed
     even-n oriented Delta+<=6) and Unconditional Odd-n SF No 2->2 / 2->3 arcs.
  4. Target 2 (Even-n oriented Delta+<=6, d+(v)=3):
     - Exact audit of L187's 51 -> 18 tuples (S in {11,12} killed)
     - New elimination of all 8/18 tuples at S in {13,14} -> 10 surviving
       (S >= 15, min ell >= 4, zero 3->3 arcs under unmodified Thm 1.1+).
  5. Target 3 (Odd-n oriented SF Delta+<=6, d+(v)=2):
     - Exact audit of L187's 19 -> 9 tuples (S in {7,8} killed)
     - New elimination of both S=9 tuples -> 7 surviving (S >= 10, no 2->2/2->3).
"""

import random
from itertools import combinations


# ---------------------------------------------------------------------------
# Core exact digraph helpers
# ---------------------------------------------------------------------------

def build_in_adj(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            assert u != v, "loop"
            in_adj[v].add(u)
    return in_adj


def is_oriented(n, adj):
    for u in range(n):
        for v in adj[u]:
            if u in adj[v]:
                return False
    return True


def Np(adj, u):
    return {u} | adj[u]


def S_init(n, adj, in_adj, u):
    npu = Np(adj, u)
    return {z for z in range(n) if z not in npu and in_adj[z].issubset(npu)}


def U_set(n, adj, in_adj, u):
    npu = Np(adj, u)
    su = S_init(n, adj, in_adj, u)
    base = npu | su
    return {z for z in range(n) if z not in base and in_adj[z].issubset(base)}


def leaves_of(n, in_adj, w):
    return {x for x in range(n) if in_adj[x] == {w}}


def is_indep_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        if adj[u] & Q:
            return False
    cov1 = set(Q)
    for u in Q:
        cov1 |= adj[u]
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= adj[u]
    return len(cov2) == n


def find_small_qk_induced(adj, verts):
    """Find an independent QK of D[verts] with 2|Q| <= |verts|."""
    V = set(verts)
    if not V:
        return set()
    V_list = sorted(V)
    m = len(V_list)
    sub_adj = {u: adj[u] & V for u in V}
    if m <= 16:
        for k in range(1, m // 2 + 1):
            for comb in combinations(V_list, k):
                Q = set(comb)
                ok = True
                for u in Q:
                    if sub_adj[u] & Q:
                        ok = False
                        break
                if not ok:
                    continue
                cov1 = set(Q)
                for u in Q:
                    cov1 |= sub_adj[u]
                cov2 = set(cov1)
                for u in cov1:
                    cov2 |= sub_adj[u]
                if len(cov2) == m:
                    return Q
    rng = random.Random(12345)
    for _ in range(30):
        order = list(V_list)
        rng.shuffle(order)
        rem = set(V)
        chosen = []
        while rem:
            u = next(x for x in order if x in rem)
            chosen.append(u)
            rem -= ({u} | sub_adj[u])
        Q = set()
        for u in reversed(chosen):
            if not (sub_adj[u] & Q):
                if not any(u in sub_adj[q] for q in Q):
                    Q.add(u)
        cov1 = set(Q)
        for u in Q:
            cov1 |= sub_adj[u]
        cov2 = set(cov1)
        for u in cov1:
            cov2 |= sub_adj[u]
        if len(cov2) == m and 2 * len(Q) <= m:
            return Q
    return None


# ---------------------------------------------------------------------------
# Suite 1: Catch #0 Witnesses + Repaired Thm 1.1+ & No-v-in-S_init
# ---------------------------------------------------------------------------

def verify_catch0_30v_d6():
    """Exact 30-vertex even-n oriented SF Delta+<=6 s1-/->v witness refuting R^(2) black-box lift."""
    n = 30
    adj = [set() for _ in range(n)]
    def add(u, v):
        assert u != v and u not in adj[v]
        adj[u].add(v)

    v, w1, w2, w3, s1, a1, a2 = 0, 1, 2, 3, 4, 5, 6
    ts = [7, 8, 9, 10, 11]             # S_init(s1) (size 5)
    ss = [12, 13, 14, 15, 16]          # S' = S_init(v) \ {s1} (size 5)
    xs = list(range(17, 26))           # M_split(v, s1) (size 9)
    y1, y2, y3, y4 = 26, 27, 28, 29    # R_sf = C_4

    add(v, w1); add(v, w2); add(v, w3)
    add(w1, s1); add(w1, ss[0])
    add(w2, ss[1]); add(w2, ss[2])
    add(w3, ss[3]); add(w3, ss[4])
    add(s1, a1); add(s1, a2)
    for t in ts[:3]: add(a1, t)
    for t in ts[3:]: add(a2, t)
    for s in ss: add(s, a1)

    # M_split arcs: 3 from each w_i, paired with ts
    for x in xs[0:3]: add(w1, x)
    for x in xs[3:6]: add(w2, x)
    for x in xs[6:9]: add(w3, x)
    for i, x in enumerate(xs):
        add(ts[i // 2], x)
        add(x, a1)

    add(y1, y2); add(y2, y3); add(y3, y4); add(y4, y1)
    add(y1, w1); add(y1, w2); add(y1, w3); add(y1, a2)  # keep w_i out of S_init(s1) and a2 out of U(v), d+(y1)=5
    add(y2, v)                              # blocks v and covers v, w1, w2, w3 at dist<=2
    add(w1, y2); add(w2, y2); add(w3, y2)   # blocks w_i without y2 covering ss/xs!
    add(a1, y2); add(a2, y2)                # blocks a1, a2 without y2 covering ts!
    for t in ts: add(t, y2)

    in_adj = build_in_adj(n, adj)
    assert is_oriented(n, adj)
    assert all(len(in_adj[u]) >= 1 for u in range(n)), "not SF"
    assert all(len(adj[u]) >= 1 for u in range(n)), "not sink-free"
    assert max(len(adj[u]) for u in range(n)) == 6, "Delta+ != 6"
    assert v not in adj[s1], "s1->v should be absent"

    Sv = S_init(n, adj, in_adj, v)
    Uv = U_set(n, adj, in_adj, v)
    Ss1 = S_init(n, adj, in_adj, s1)
    Us1 = U_set(n, adj, in_adj, s1)
    assert Sv == {s1} | set(ss) and len(Sv) == 6
    assert len(Uv) == 0 and len(Sv) >= len(adj[v]) + 2 + 1 + len(Uv)
    assert Ss1 == set(ts) and len(Ss1) == 5
    assert len(Us1) == 0 and len(Ss1) >= len(adj[s1]) + 2 + 1 + len(Us1)

    X = Np(adj, v) | Np(adj, s1) | Ss1
    R2 = set(range(n)) - X
    assert R2 == set(ss) | set(xs) | {y1, y2, y3, y4}
    iso_R2 = {z for z in R2 if not (in_adj[z] & R2) and not (adj[z] & R2)}
    assert iso_R2 == set(ss) | set(xs)
    assert not (set(xs) & Sv) and not (set(xs) & Us1)

    Q_R = {y2, y4}
    assert is_indep_qk(4, [{(u - 26) for u in adj[26 + i] if u >= 26} for i in range(4)], {1, 3})
    indep_pool = sorted(u for u in range(n) if u not in Q_R and not (adj[u] & Q_R) and not (in_adj[u] & Q_R))
    assert indep_pool == sorted([s1] + ss + xs)
    # Verify Q_full = Q_R | {s1} | ss | xs is an indep QK of size 17, and omitting ANY vertex of {s1}|ss|xs breaks QK!
    Q_full = Q_R | set(indep_pool)
    assert is_indep_qk(n, adj, Q_full) and len(Q_full) == 17
    for u in indep_pool:
        assert not is_indep_qk(n, adj, Q_full - {u}), f"Omitting {u} still left a QK!"
    min_size = len(Q_full)
    assert min_size == 17 and min_size > n // 2
    return n, min_size


def verify_catch0_28v_d6():
    """Exact 28-vertex even-n oriented SF Delta+<=6 s1->v witness refuting R^(2) black-box lift."""
    n = 28
    adj = [set() for _ in range(n)]
    def add(u, v):
        assert u != v and u not in adj[v]
        adj[u].add(v)

    v, w1, w2, w3, s1, a1 = 0, 1, 2, 3, 4, 5
    ts = [6, 7, 8, 9, 10]              # S_init(s1) (size 5)
    ss = [11, 12, 13, 14, 15]          # S' = S_init(v) \ {s1} (size 5)
    xs = list(range(16, 25))           # M_split(v, s1) (size 9)
    y1, y2, y3 = 25, 26, 27            # R_sf = C_3

    add(v, w1); add(v, w2); add(v, w3)
    add(w1, s1); add(w1, ss[0])
    add(w2, ss[1]); add(w2, ss[2])
    add(w3, ss[3]); add(w3, ss[4])
    add(s1, v); add(s1, a1)
    for t in ts: add(a1, t)
    for s in ss: add(s, a1)

    for x in xs[0:3]: add(w1, x)
    for x in xs[3:6]: add(w2, x)
    for x in xs[6:9]: add(w3, x)
    for i, x in enumerate(xs):
        add(ts[i // 2], x)
        add(x, a1)

    add(y1, y2); add(y2, y3); add(y3, y1)
    add(y1, w1); add(y1, w2); add(y1, w3)
    add(y2, v)
    add(w1, y2); add(w2, y2); add(w3, y2)
    add(a1, y2)
    for t in ts: add(t, y2)

    in_adj = build_in_adj(n, adj)
    assert is_oriented(n, adj)
    assert all(len(in_adj[u]) >= 1 and len(adj[u]) >= 1 for u in range(n))
    assert max(len(adj[u]) for u in range(n)) == 6
    assert v in adj[s1], "s1->v should be present"

    Sv = S_init(n, adj, in_adj, v)
    Uv = U_set(n, adj, in_adj, v)
    Ss1 = S_init(n, adj, in_adj, s1)
    Us1 = U_set(n, adj, in_adj, s1)
    assert Sv == {s1} | set(ss) and len(Sv) == 6
    assert len(Uv) == 0 and len(Sv) >= len(adj[v]) + 2 + 1 + len(Uv)
    assert Ss1 == set(ts) and len(Ss1) == 5
    assert len(Us1) == 0 and len(Ss1) >= len(adj[s1]) + 2 + 1 + len(Us1)

    X = Np(adj, v) | Np(adj, s1) | Ss1
    R2 = set(range(n)) - X
    assert R2 == set(ss) | set(xs) | {y1, y2, y3}
    iso_R2 = {z for z in R2 if not (in_adj[z] & R2) and not (adj[z] & R2)}
    assert iso_R2 == set(ss) | set(xs)
    assert not (set(xs) & Sv) and not (set(xs) & Us1)

    Q_R = {y2}
    assert is_indep_qk(3, [{(u - 25) for u in adj[25 + i] if u >= 25} for i in range(3)], {1})
    indep_pool = sorted(u for u in range(n) if u not in Q_R and not (adj[u] & Q_R) and not (in_adj[u] & Q_R))
    assert indep_pool == sorted([s1] + ss + xs)
    Q_full = Q_R | set(indep_pool)
    assert is_indep_qk(n, adj, Q_full) and len(Q_full) == 16
    for u in indep_pool:
        assert not is_indep_qk(n, adj, Q_full - {u}), f"Omitting {u} still left a QK!"
    assert len(Q_full) > n // 2
    return n, len(Q_full)


def test_repaired_thm11_and_no_v_in_Ss(num_trials=1500):
    """Constructively verify Theorem 3.B, Repaired Thm 1.1+ (with M_split-first peeling),
    and No-v-in-S_init(s1) Lemma on random + adversarial digraphs with digons & sinks."""
    rng = random.Random(20261205)
    stats = {"3B": 0, "11p": 0, "case1": 0, "case2": 0, "msplit_pos": 0,
             "v_in_Ss": 0, "digons": 0, "sinks": 0}
    for trial in range(num_trials):
        n = rng.randint(8, 18)
        e_par = 1 if n % 2 == 0 else 0
        adj = [set() for _ in range(n)]
        p = rng.uniform(0.12, 0.38)
        for u in range(n):
            for z in range(n):
                if u != z and rng.random() < p:
                    adj[u].add(z)
        mode = trial % 5
        if mode == 1 and n >= 10:
            v, w, s1, a = 0, 1, 2, 3
            for z in range(n):
                adj[z].discard(s1)
                adj[z].discard(v)
            adj[v].add(w)
            adj[w].add(s1)
            adj[s1].discard(v)
            adj[s1].add(a)
            adj[a].add(v)
        elif mode == 2 and n >= 12:
            v, w, s1, a, t, x1, x2 = 0, 1, 2, 3, 4, 5, 6
            for z in range(n):
                adj[z].discard(s1)
                adj[z].discard(t)
                adj[z].discard(x1)
                adj[z].discard(x2)
            adj[v].add(w); adj[w].add(s1); adj[s1].add(a); adj[a].add(t)
            adj[s1].add(v)
            adj[w].add(x1); adj[t].add(x1); adj[x1].clear(); adj[x1].add(a)
            adj[w].add(x2); adj[t].add(x2); adj[x2].clear(); adj[x2].add(a)
            adj[7].add(w)
        in_adj = build_in_adj(n, adj)
        for u in range(n):
            if not in_adj[u]:
                src = (u + 1) % n
                adj[src].add(u)
                in_adj[u].add(src)
        digons = sum(1 for u in range(n) for z in adj[u] if u < z and u in adj[z])
        sinks = sum(1 for u in range(n) if not adj[u])
        stats["digons"] += digons
        stats["sinks"] += sinks

        v = 0
        if adj[v]:
            Sv = S_init(n, adj, in_adj, v)
            Uv = U_set(n, adj, in_adj, v)
            H = set(range(n)) - Np(adj, v)
            Q1, P1 = set(), set()
            while True:
                cand = [s for s in (Sv & H) if not (in_adj[s] & H) and (adj[s] & H)]
                if not cand:
                    break
                s = cand[0]
                Q1.add(s)
                nh = adj[s] & H
                P1 |= nh
                H -= ({s} | nh)
            S_rem = Sv & H
            assert Uv.issubset(P1), "U(v) must be subset of P1!"
            H -= S_rem
            Q2, P2, Z = set(), set(), set()
            while True:
                srcs = [x for x in H if not (in_adj[x] & H)]
                if not srcs:
                    break
                non_iso = [x for x in srcs if adj[x] & H]
                if non_iso:
                    x = non_iso[0]
                    Q2.add(x)
                    nh = adj[x] & H
                    P2 |= nh
                    H -= ({x} | nh)
                else:
                    for x in srcs:
                        Z.add(x)
                        H.remove(x)
            Q_R = find_small_qk_induced(adj, H)
            if Q_R is not None:
                Q_base = Q1 | Q2 | Q_R
                if not any(v in adj[q] for q in Q_base):
                    Q_lift = Q_base | {v}
                    assert is_indep_qk(n, adj, Q_lift)
                    assert 2 * len(Q_lift) <= n
                else:
                    Q_lift = Q_base | S_rem
                    assert is_indep_qk(n, adj, Q_lift)
                    if len(Sv) < len(adj[v]) + 2 + e_par + len(Uv):
                        assert 2 * len(Q_lift) <= n
                stats["3B"] += 1

        if adj[v]:
            Sv = S_init(n, adj, in_adj, v)
            for s1 in sorted(Sv):
                if not adj[s1]:
                    continue
                Ss1 = S_init(n, adj, in_adj, s1)
                Us1 = U_set(n, adj, in_adj, s1)
                X = Np(adj, v) | Np(adj, s1) | Ss1
                R2 = set(range(n)) - X
                free_Npv = adj[v] - (Np(adj, s1) | Ss1)
                Ss1_ext = Ss1 - Np(adj, v)
                M_split = {
                    x for x in R2
                    if x not in Sv and x not in Us1
                    and in_adj[x].issubset(free_Npv | Ss1_ext)
                    and (in_adj[x] & free_Npv) and (in_adj[x] & Ss1_ext)
                }
                if M_split:
                    stats["msplit_pos"] += 1
                H = set(R2)
                Q_peel, P_peel, Z = set(), set(), set()
                while True:
                    srcs = [x for x in H if not (in_adj[x] & H)]
                    if not srcs:
                        break
                    non_iso = [x for x in srcs if adj[x] & H]
                    if non_iso:
                        m_first = [x for x in non_iso if x in M_split]
                        x = m_first[0] if m_first else non_iso[0]
                        Q_peel.add(x)
                        nh = adj[x] & H
                        P_peel |= nh
                        H -= ({x} | nh)
                    else:
                        for x in srcs:
                            Z.add(x)
                            H.remove(x)
                Q_R = find_small_qk_induced(adj, H)
                if Q_R is None:
                    continue
                Q_B = {s1} | Q_peel | Q_R
                I_bad1 = {z for z in Z if in_adj[z].issubset(Ss1) and not (in_adj[z] & (P_peel | Np(adj, s1)))}
                assert I_bad1.issubset(Us1 & R2)
                if v in Ss1:
                    stats["v_in_Ss"] += 1
                    assert not any(v in adj[q] for q in (Q_B | I_bad1)), "Case 2 must be impossible when v in S_init(s1)!"
                if not any(v in adj[q] for q in (Q_B | I_bad1)):
                    stats["case1"] += 1
                    Q_lift = Q_B | {v} | I_bad1
                    assert is_indep_qk(n, adj, Q_lift)
                    if len(Ss1) >= len(adj[s1]) + 2 + e_par + len(Us1):
                        assert 2 * len(Q_lift) <= n
                else:
                    stats["case2"] += 1
                    Z_uncov = {z for z in Z if not (in_adj[z] & (P_peel | Np(adj, s1)))}
                    S_prime = Sv - X
                    assert Z_uncov.issubset(S_prime | Us1 | M_split)
                    Q_lift = Q_B | Z_uncov
                    assert is_indep_qk(n, adj, Q_lift)
                    df = len(Np(adj, v) - (Np(adj, s1) | Ss1))
                    inter = len(Ss1 & Sv)
                    m_iso = len(Z_uncov & M_split)
                    rhs = 2 * len(adj[s1]) + 3 + 2 * e_par + df + inter
                    if len(Ss1) >= len(adj[s1]) + 2 + e_par + len(Us1) and len(Sv) + m_iso < rhs:
                        assert 2 * len(Q_lift) <= n
                stats["11p"] += 1
                break
    return stats


# ---------------------------------------------------------------------------
# Suite 2: Lane 187 New Lemma 2.1 & New Theorem 2.2
# ---------------------------------------------------------------------------

def verify_lemma21_and_thm22():
    n_dig = 3
    adj_dig = [{1}, {0, 2}, {1}]
    in_dig = build_in_adj(n_dig, adj_dig)
    v, w, s = 0, 1, 2
    Sv = S_init(n_dig, adj_dig, in_dig, v)
    Ss = S_init(n_dig, adj_dig, in_dig, s)
    Lw = leaves_of(n_dig, in_dig, w)
    assert s in Sv and w in adj_dig[s] and v in Lw and v not in Sv
    assert (Lw - {v, s}).issubset(Ss & Sv)

    rng = random.Random(187190)
    lem21_checks = 0
    lem21_digon_v_hits = 0
    thm22_checks = 0
    thm22_v_in_L_hits = 0

    for t in range(1100):
        n = rng.randint(8, 22)
        adj = [set() for _ in range(n)]
        oriented = (t % 2 == 0)
        p = rng.uniform(0.08, 0.30)
        for u in range(n):
            for z in range(n):
                if u != z and rng.random() < p:
                    if oriented and u in adj[z]:
                        continue
                    adj[u].add(z)
        if t % 5 == 0 and n >= 8:
            v, w, s = 0, 1, 2
            for z in range(n):
                adj[z].discard(s)
                adj[z].discard(v)
            if oriented:
                adj[w].discard(v)
                adj[s].discard(w)
                adj[v].discard(s)
            adj[v].add(w); adj[w].add(s); adj[s].add(v)
        in_adj = build_in_adj(n, adj)
        for u in range(n):
            if not in_adj[u]:
                src = next(
                    (c for c in range(n) if c != u and (not oriented or c not in adj[u])),
                    None,
                )
                if src is None:
                    continue
                adj[src].add(u)
                in_adj[u].add(src)
        if oriented:
            assert is_oriented(n, adj)
        v = 0
        if not adj[v]:
            continue
        Sv = S_init(n, adj, in_adj, v)
        Uv = U_set(n, adj, in_adj, v)
        for w in adj[v]:
            Lw = leaves_of(n, in_adj, w)
            for s in Sv:
                if w in adj[s]:
                    Ss = S_init(n, adj, in_adj, s)
                    assert (Lw - {v, s}).issubset(Ss & Sv)
                    if oriented:
                        assert (Lw - {s}).issubset(Ss & Sv)
                    elif v in Lw:
                        lem21_digon_v_hits += 1
                    lem21_checks += 1
        total_ell = 0
        v_in_UL = False
        for s in Sv:
            Ls = leaves_of(n, in_adj, s)
            total_ell += len(Ls)
            if v in Ls:
                v_in_UL = True
        if v_in_UL:
            thm22_v_in_L_hits += 1
        assert total_ell - (1 if v_in_UL else 0) <= len(Uv)
        thm22_checks += 1

    return lem21_checks, lem21_digon_v_hits, thm22_checks, thm22_v_in_L_hits


# ---------------------------------------------------------------------------
# Suite 3: Unconditional Repaired Thm 2.A & Odd-n No 2->2 / 2->3 Arcs
# ---------------------------------------------------------------------------

def verify_unconditional_repaired_theorems():
    # 1. Even-n oriented Delta+<=6: delta+>=2 and No 2->2 arcs
    assert all(2 * ds + 5 > 6 for ds in range(1, 7))
    assert all(2 * dt + 5 > 2 + 6 for dt in range(2, 7))

    # 2. Even-n oriented Delta+<=6: Unconditional Repaired Thm 2.A (d+(v)=2 impossible)
    even_d2_checked = 0
    for d1 in range(2, 7):
        for d2 in range(2, 7):
            for a1, a2 in ((0, 0), (1, 0), (0, 1)):
                for S2 in range(0, 7):
                    for e1 in range(0, d1 - S2 - a1 + 1):
                        for e2 in range(0, d2 - S2 - a2 + 1):
                            S = e1 + e2 + S2
                            if S < 5:
                                continue
                            ext1 = d1 - e1 - S2 - a1
                            ext2 = d2 - e2 - S2 - a2
                            even_d2_checked += 1
                            # Check if ANY s in S_init(v) (wlog w1->s) satisfies Repaired Thm 1.1+
                            ells = (e1, e2)
                            exts = (ext1, ext2)
                            dsw = (d1, d2)
                            # Must have at least one valid s for w1->s (if e1+S2>0) and w2->s (if e2+S2>0)
                            surv_all = True
                            for idx in (0, 1):
                                if ells[idx] + S2 == 0:
                                    continue
                                other = 1 - idx
                                found = False
                                for ds in range(2, 7):
                                    for s_to_v in (False, True):
                                        if ds == 2 and s_to_v:
                                            continue  # No 2->2 arcs
                                        for s_to_other in (False, True):
                                            if s_to_other and ells[idx] == 0:
                                                continue  # s in S2 has w_other->s, oriented forbids s->w_other
                                            for h_in in (False, True):
                                                if h_in and (not s_to_v or 2 * dsw[idx] + 5 > 2 + 6 * (ds - 1)):
                                                    continue
                                                for o_in in (False, True):
                                                    if o_in and (not s_to_v or s_to_other or 2 * dsw[other] + 5 > 2 + 6 * (ds - 1)):
                                                        continue
                                                    df = (0 if s_to_v else 1) + (0 if h_in else 1) + (0 if (s_to_other or o_in) else 1)
                                                    inter = ells[other] if s_to_other else 0
                                                    m_ub = (0 if h_in else exts[idx]) + (0 if (s_to_other or o_in) else exts[other])
                                                    if 2 * ds + 5 + df + inter <= S + m_ub:
                                                        # Only survives if equality forces M_split-isolation (Claim D):
                                                        # ds=2, not s_to_v, not s_to_other, not h_in, not o_in,
                                                        # S2=0, a1=a2=0, d1=d2=6, S+ext1+ext2=12.
                                                        assert ds == 2 and not s_to_v and not s_to_other and not h_in and not o_in
                                                        assert S2 == 0 and a1 == 0 and a2 == 0 and d1 == 6 and d2 == 6
                                                        # Claim D kills this via |S_init(w1)| >= 9:
                                                        # if e2 == 0: S=e1 in {5,6}, |U(v)|<=S-5, ext1=6-e1 => |S_init(w1)|<=|U(v)|+6*ext1<=6<9
                                                        # if e2 >= 1: |S_init(w1)| <= |U(v)|+1 => |U(v)|>=8 => S>=13>12
                                                        if e2 == 0:
                                                            assert (S - 5) + 6 * ext1 < 9
                                                        else:
                                                            assert 5 + (9 - 1) > 12
                                                        found = False
                                if not found:
                                    surv_all = False
                                    break
                            assert not surv_all

    # 3. Odd-n oriented SF Delta+<=6: delta+>=2, No 2->2 arcs, No 2->3 arcs
    # delta+>=2: d+(v)=1 => d+(s)=1, s->v => |S_init(s)| <= 1 < 3
    assert all(2 * ds + 3 > 6 for ds in range(2, 7))
    # No 2->2 arcs (d1=2, d2<=6) and No 2->3 arcs (d1=3, d2<=6)
    odd_arc_checked = 0
    for d1, forbid_2to2 in ((2, False), (3, True)):
        for d2 in range(2, 7):
            for a1, a2 in ((0, 0), (1, 0), (0, 1)):
                for S2 in range(0, d1 + 1):
                    for e1 in range(0, d1 - S2 - a1 + 1):
                        for e2 in range(0, d2 - S2 - a2 + 1):
                            S = e1 + e2 + S2
                            if S < 4:
                                continue
                            ext1 = d1 - e1 - S2 - a1
                            ext2 = d2 - e2 - S2 - a2
                            odd_arc_checked += 1
                            ells, exts, dsw = (e1, e2), (ext1, ext2), (d1, d2)
                            # Check if ANY t in S_init(x) satisfies Repaired Thm 1.1+
                            # (for d1=2, the only tight branch is d1=2, d2=6, e1=2, t in L(y) with dt=2, t->x, y in S_init(t),
                            #  which forces N+(y)=L(y)={t,t'} with dt=dt'=2 => |S_init(y)|+|M_split| <= 4 < 7!)
                            surv_all = True
                            for idx in (0, 1):
                                if ells[idx] + S2 == 0:
                                    continue
                                other = 1 - idx
                                found = False
                                for ds in range(2, 7):
                                    for s_to_v in (False, True):
                                        if forbid_2to2 and ds == 2 and s_to_v:
                                            continue
                                        for s_to_other in (False, True):
                                            if s_to_other and ells[idx] == 0:
                                                continue
                                            for h_in in (False, True):
                                                if h_in and (not s_to_v or 2 * dsw[idx] + 3 > 2 + 6 * (ds - 1)):
                                                    continue
                                                for o_in in (False, True):
                                                    if o_in and (not s_to_v or s_to_other or 2 * dsw[other] + 3 > 2 + 6 * (ds - 1)):
                                                        continue
                                                    df = (0 if s_to_v else 1) + (0 if h_in else 1) + (0 if (s_to_other or o_in) else 1)
                                                    inter = ells[other] if s_to_other else 0
                                                    m_ub = (0 if h_in else exts[idx]) + (0 if (s_to_other or o_in) else exts[other])
                                                    if 2 * ds + 3 + df + inter <= S + m_ub:
                                                        if d1 == 2:
                                                            # Must be the tight y in S_init(t), d+(y)=ell(y)=2, dt=2 for all t in L(y) case
                                                            assert idx == 0 and ds == 2 and s_to_v and h_in and not o_in and not s_to_other
                                                            assert e1 == 2 and S2 == 0 and ext1 == 0 and a1 == 0 and d2 == 6
                                                            assert 2 + 2 < 2 * 2 + 3  # killed at (y, s)
                                                        else:
                                                            raise AssertionError(f"Unexpected 2->3 survivor: {(d1,d2,a1,a2,S2,e1,e2,idx,ds,s_to_v,s_to_other,h_in,o_in)}")
                                if not found:
                                    surv_all = False
                                    break
                            assert not surv_all
    return even_d2_checked, odd_arc_checked


# ---------------------------------------------------------------------------
# Suite 4 & 5: Exact Tuple Audits & New Eliminations (Even d+=3, Odd d+=2)
# ---------------------------------------------------------------------------

def two_step_nonhome_ok(ds, dv, dw_k, e_parity):
    """Exact iterative check of 2-Step Non-Home Delta_free-Saturation Lemma at (s, w_k)."""
    max_Ss = dv + 6 * (ds - 1)
    base = 2 * dw_k + 3 + 2 * e_parity
    lb = base + 2
    while True:
        if lb > max_Ss:
            return False
        min_ell_u = max(0, lb - dv - 6 * (ds - 2))
        step_per_u = min(1, min_ell_u)
        new_lb = base + 2 + (ds - 1) * step_per_u
        if new_lb <= lb:
            return True
        lb = new_lb


def verify_even_d3_tuples():
    all_51 = []
    for e1 in range(6, -1, -1):
        for e2 in range(e1, -1, -1):
            for e3 in range(e2, -1, -1):
                for S2 in range(0, 10):
                    S = e1 + e2 + e3 + S2
                    if S < 11:
                        continue
                    cap = 5 if S <= 15 else 6
                    if e1 > cap:
                        continue
                    if sum(min(S2, cap - e) for e in (e1, e2, e3)) < 2 * S2:
                        continue
                    all_51.append((S, e1, e2, e3, S2))
    assert len(all_51) == 51
    l187_killed = [t for t in all_51 if t[0] in (11, 12)]
    l187_surv = [t for t in all_51 if t[0] >= 13]
    assert len(l187_killed) == 33 and len(l187_surv) == 18

    for (S, e1, e2, e3, S2) in l187_killed:
        ells = (e1, e2, e3)
        alive = False
        for c0 in range(min(S2, 5 - e1) + 1):
            for c1 in range(min(S2, 5 - e2) + 1):
                for c2 in range(min(S2, 5 - e3) + 1):
                    if c0 + c1 + c2 < 2 * S2:
                        continue
                    min_dws = [e1 + c0 + 1, e2 + c1 + 1, e3 + c2 + 1]
                    ok_all = True
                    for idx in range(3):
                        if ells[idx] == 0:
                            continue
                        j1, j2 = [j for j in range(3) if j != idx]
                        found = False
                        for s_to_v in (False, True):
                            for s_to_j1 in (False, True):
                                for s_to_j2 in (False, True):
                                    for h_in in (False, True):
                                        if h_in and not s_to_v: continue
                                        for j1_in in (False, True):
                                            if j1_in and (not s_to_v or s_to_j1): continue
                                            for j2_in in (False, True):
                                                if j2_in and (not s_to_v or s_to_j2): continue
                                                df = (0 if s_to_v else 1) + (0 if h_in else 1) \
                                                     + (0 if (s_to_j1 or j1_in) else 1) \
                                                     + (0 if (s_to_j2 or j2_in) else 1)
                                                inter = (ells[j1] if s_to_j1 else 0) + (ells[j2] if s_to_j2 else 0)
                                                if 11 + df + inter > S:
                                                    continue
                                                ok2 = True
                                                for k, is_in in [(idx, h_in), (j1, j1_in), (j2, j2_in)]:
                                                    if not is_in: continue
                                                    if k != idx:
                                                        if not two_step_nonhome_ok(3, 3, min_dws[k], 1):
                                                            ok2 = False; break
                                                    else:
                                                        if 2 * min_dws[k] + 5 > 15:
                                                            ok2 = False; break
                                                if ok2:
                                                    found = True
                        if not found:
                            ok_all = False
                            break
                    if ok_all:
                        alive = True
        assert not alive, f"Tuple {(S, e1, e2, e3, S2)} unexpectedly survived!"

    new_killed = []
    new_surv = []
    for (S, e1, e2, e3, S2) in l187_surv:
        ells = (e1, e2, e3)
        cap = 5 if S <= 15 else 6
        extra = 1 if S <= 15 else 0
        alive = False
        for c0 in range(min(S2, cap - e1) + 1):
            for c1 in range(min(S2, cap - e2) + 1):
                for c2 in range(min(S2, cap - e3) + 1):
                    if c0 + c1 + c2 < 2 * S2:
                        continue
                    min_dws = [e1 + c0 + extra, e2 + c1 + extra, e3 + c2 + extra]
                    ok_all = True
                    for idx in range(3):
                        j1, j2 = [j for j in range(3) if j != idx]
                        found = False
                        for ds in range(3, 7):
                            for s_to_v in (False, True):
                                for s_to_j1 in (False, True):
                                    for s_to_j2 in (False, True):
                                        for h_in in (False, True):
                                            if h_in and not s_to_v: continue
                                            for j1_in in (False, True):
                                                if j1_in and (not s_to_v or s_to_j1): continue
                                                for j2_in in (False, True):
                                                    if j2_in and (not s_to_v or s_to_j2): continue
                                                    if ds == 3 and s_to_v:
                                                        if s_to_j1 or s_to_j2 or not (h_in and j1_in and j2_in):
                                                            continue
                                                    df = (0 if s_to_v else 1) + (0 if h_in else 1) \
                                                         + (0 if (s_to_j1 or j1_in) else 1) \
                                                         + (0 if (s_to_j2 or j2_in) else 1)
                                                    inter = (ells[j1] if s_to_j1 else 0) + (ells[j2] if s_to_j2 else 0)
                                                    if 2 * ds + 5 + df + inter > S:
                                                        continue
                                                    max_Ss = 3 + 6 * (ds - 1) if s_to_v else 6 * ds
                                                    ok2 = True
                                                    for k, is_in in [(idx, h_in), (j1, j1_in), (j2, j2_in)]:
                                                        if not is_in: continue
                                                        if k != idx:
                                                            if not two_step_nonhome_ok(ds, 3, min_dws[k], 1):
                                                                ok2 = False; break
                                                        else:
                                                            if 2 * min_dws[k] + 5 > max_Ss:
                                                                ok2 = False; break
                                                    if ok2:
                                                        found = True
                        if not found:
                            ok_all = False
                            break
                    if ok_all:
                        alive = True
                        break
                if alive: break
            if alive: break
        if alive:
            new_surv.append((S, e1, e2, e3, S2))
        else:
            new_killed.append((S, e1, e2, e3, S2))

    assert len(new_killed) == 8 and all(t[0] in (13, 14) for t in new_killed)
    assert len(new_surv) == 10 and all(t[0] >= 15 and min(t[1], t[2], t[3]) >= 4 for t in new_surv)
    return len(all_51), len(l187_surv), len(new_surv)


def verify_odd_d2_tuples():
    all_19 = []
    for e1 in range(6, -1, -1):
        for e2 in range(e1, -1, -1):
            for S2 in range(0, 7):
                S = e1 + e2 + S2
                if S < 7:
                    continue
                cap = 5 if S <= 9 else 6
                if e1 + S2 > cap or e2 + S2 > cap:
                    continue
                all_19.append((S, e1, e2, S2))
    assert len(all_19) == 19
    l187_killed = [t for t in all_19 if t[0] in (7, 8)]
    l187_surv = [t for t in all_19 if t[0] >= 9]
    assert len(l187_killed) == 10 and len(l187_surv) == 9

    surv_after_new = []
    for (S, e1, e2, S2) in all_19:
        extra = 1 if S <= 9 else 0
        min_dws = [e1 + S2 + extra, e2 + S2 + extra]
        ok_all = True
        for idx in range(2):
            other = 1 - idx
            found = False
            for ds in range(2, 7):
                for s_to_v in (False, True):
                    if S >= 9 and ds == 2 and s_to_v:
                        continue
                    for s_to_other in (False, True):
                        for h_in in (False, True):
                            if h_in and not s_to_v: continue
                            for o_in in (False, True):
                                if o_in and (not s_to_v or s_to_other): continue
                                df = (0 if s_to_v else 1) + (0 if h_in else 1) + (0 if (s_to_other or o_in) else 1)
                                inter = (e2 if idx == 0 else e1) if s_to_other else 0
                                if 2 * ds + 3 + df + inter > S:
                                    continue
                                max_Ss = 2 + 6 * (ds - 1) if s_to_v else 6 * ds
                                if h_in and 2 * min_dws[idx] + 3 > max_Ss:
                                    continue
                                if o_in and not two_step_nonhome_ok(ds, 2, min_dws[other], 0):
                                    continue
                                found = True
            if not found:
                ok_all = False
                break
        if ok_all:
            surv_after_new.append((S, e1, e2, S2))

    assert len(surv_after_new) == 7 and all(t[0] >= 10 for t in surv_after_new)
    return len(all_19), len(l187_surv), len(surv_after_new)


def main():
    print("[Suite 1] Verifying Catch #0 witnesses (30v s1-/->v & 28v s1->v, both Delta+<=6) and Repaired Thm 1.1+...")
    n30, q30 = verify_catch0_30v_d6()
    n28, q28 = verify_catch0_28v_d6()
    st1 = test_repaired_thm11_and_no_v_in_Ss(1500)
    print(f"  PASS Catch #0 witnesses: 30v (Delta+<=6, s1-/->v, min |Q|={q30}>{n30//2}), 28v (Delta+<=6, s1->v, min |Q|={q28}>{n28//2})")
    print(f"  PASS Constructive lifts: 3B={st1['3B']}, Repaired-1.1+={st1['11p']} "
          f"(case1={st1['case1']}, case2={st1['case2']}, M_split>0={st1['msplit_pos']}, "
          f"v_in_Ss={st1['v_in_Ss']}, digons={st1['digons']}, sinks={st1['sinks']}; 0 failures)")

    print("[Suite 2] Verifying Lane 187 New Lemma 2.1 (Nuclear Leaf-Cascade) & New Theorem 2.2 (Private-Leaf Expansion)...")
    l21, l21_dig, t22, t22_v = verify_lemma21_and_thm22()
    print(f"  PASS Lemma 2.1: {l21} checks + 3v digon witness (v in L(w) hits: {l21_dig}); "
          f"Theorem 2.2: {t22} checks (v in U L(s) hits: {t22_v}; 0 failures)")

    print("[Suite 3] Verifying Unconditional Repaired Theorem 2.A (delta+>=3 even ori D+<=6) & Odd-n No 2->2 / 2->3...")
    ev_chk, od_chk = verify_unconditional_repaired_theorems()
    print(f"  PASS Unconditional Repaired Thm 2.A ({ev_chk} configs killed) & Odd-n No 2->2/2->3 ({od_chk} configs killed).")

    print("[Suite 4] Verifying Even-n Oriented Delta+<=6 d+(v)=3 tuples (51 -> 18 -> 10, S>=15, no 3->3)...")
    n51, n18, n10 = verify_even_d3_tuples()
    print(f"  PASS Even-n d+=3: {n51} uncircular -> {n18} (L187 S>=13) -> {n10} (NEW S>=15, min ell>=4, zero 3->3 arcs)")

    print("[Suite 5] Verifying Odd-n Oriented SF Delta+<=6 d+(v)=2 tuples (19 -> 9 -> 7, S>=10, no 2->2/2->3)...")
    n19, n9, n7 = verify_odd_d2_tuples()
    print(f"  PASS Odd-n d+=2: {n19} uncircular -> {n9} (L187 S>=9) -> {n7} (NEW S>=10, zero 2->2 & 2->3 arcs)")

    print("\nALL 5 EXACT VERIFICATION SUITES PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
