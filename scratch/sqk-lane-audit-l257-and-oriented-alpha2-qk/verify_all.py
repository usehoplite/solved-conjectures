#!/usr/bin/env python3
"""
SQK Lane 259 — Self-Contained Exact Integer / fractions.Fraction Verification Suite
Covers:
  Gate 1: Independent Audit of Lane 257 Thm 2.5 (Strict-Arc C_3 Obstruction & Strict-Acyclic-N_Gbar Closure)
  Gate 2: Independent Audit of Lane 257 Prop 2.5a (Digon-Elimination + Thm 2.1 Non-SC -> SC Reduction)
  Gate 3: Independent Audit of Lane 257 Prop 2.5b (D6* & D8 Sharpness + NEW QK-FSP* Refutation at n=6,8)
  Gate 4: Independent Audit of Lane 257 Thm 2.6 (King-Repair Lemma & M^-=empty Auto-Closure)
  Gate 5: NEW Target 2 Results — G_9^KR Sharpness (14/31 < 1/2), Thm 2.8 (3-Pair C_3-Averaging M^-!=empty Closure),
          & Exact Fraction Simplex on Petersen(10), Grotzsch(11), And(3)(8), And(4)(11), Clebsch(16)
  Gate 6: Independent Audit of Lane 257 Target 3 Sharpness of Lemma 6.4 at n=9 (W_9^cyc & W_9^noOK)
  Gate 7: NEW Target 3 Results — |R|=1 One-Side-Direct Lemma & Minimal 11v Two-Sided Failure Witness W_11^both
"""

import random
from fractions import Fraction
from itertools import combinations


# ---------------------------------------------------------------------------
# Core exact digraph & LP primitives
# ---------------------------------------------------------------------------

def decode_adj(adj):
    n = len(adj)
    out = [set() for _ in range(n)]
    for u, mask in enumerate(adj):
        assert not ((mask >> u) & 1), f"Loop at vertex {u}"
        for v in range(n):
            if (mask >> v) & 1:
                out[u].add(v)
    return n, out


def closed_out(out, S, sub=None):
    res = set(S)
    for u in S:
        res |= (out[u] if sub is None else (out[u] & sub))
    return res


def two_out(out, S, sub=None):
    c1 = closed_out(out, S, sub)
    res = set(c1)
    for u in c1:
        res |= (out[u] if sub is None else (out[u] & sub))
    return res


def is_indep(out, S):
    for u in S:
        for v in S:
            if u != v and (v in out[u] or u in out[v]):
                return False
    return True


def is_qk(n, out, S):
    return is_indep(out, S) and len(two_out(out, S)) == n


def non_neighbors(n, out, u):
    return {v for v in range(n) if v != u and v not in out[u] and u not in out[v]}


def is_alpha2(n, out):
    nb = [non_neighbors(n, out, u) for u in range(n)]
    for u in range(n):
        for v in nb[u]:
            if v > u and (nb[u] & nb[v]):
                return False
    return True


def is_sc(n, out):
    for s in range(n):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in out[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


def is_sf(verts, out):
    vset = set(verts)
    return all(any(v in out[u] for u in vset) for v in vset)


def is_acyclic(verts, out):
    vset = set(verts)
    indeg = {v: 0 for v in vset}
    for u in vset:
        for v in out[u]:
            if v in vset:
                indeg[v] += 1
    q = [v for v in vset if indeg[v] == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        for v in out[u]:
            if v in vset:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(vset)


def is_2dicolorable(verts, out):
    vlist = list(verts)
    m = len(vlist)
    for mask in range(1 << m):
        a = [vlist[i] for i in range(m) if (mask >> i) & 1]
        b = [vlist[i] for i in range(m) if not ((mask >> i) & 1)]
        if is_acyclic(a, out) and is_acyclic(b, out):
            return True
    return False


def strict_out(n, out):
    return [{v for v in out[u] if u not in out[v]} for u in range(n)]


def has_strict_ge2_c3(verts, out):
    """Check if D[verts] contains a directed 3-cycle with >= 2 strict arcs."""
    vlist = sorted(verts)
    for a, b, c in combinations(vlist, 3):
        for x, y, z in [(a, b, c), (a, c, b)]:
            if y in out[x] and z in out[y] and x in out[z]:
                s_cnt = (int(x not in out[y]) + int(y not in out[z]) + int(z not in out[x]))
                if s_cnt >= 2:
                    return True
    return False


def weighted_king(out, subset, w):
    sub = set(subset)
    best = None
    best_key = None
    for v in sorted(sub):
        cov = (out[v] & sub) | {v}
        key = (sum(w[x] for x in cov), len(cov))
        if best_key is None or key > best_key:
            best_key = key
            best = v
    return best


def best_is_alpha2(n, out, w):
    best = None
    best_key = None
    cands = [(u,) for u in range(n)] + [
        (u, v) for u in range(n) for v in range(u + 1, n)
        if v not in out[u] and u not in out[v]
    ]
    for S in cands:
        c1 = closed_out(out, S)
        key = (sum(w[x] for x in c1), len(c1))
        if best_key is None or key > best_key:
            best_key = key
            best = S
    return best


def all_qks_alpha2(n, out):
    qks = []
    for u in range(n):
        if len(two_out(out, (u,))) == n:
            qks.append((u,))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in out[u] and u not in out[v]:
                if len(two_out(out, (u, v))) == n:
                    qks.append((u, v))
    return qks


def exact_simplex_qk_lp(n, out, qks, phi=False):
    """
    Exact Fraction Simplex solving:
      t* = min_{w >= 0, sum w = 1} max_{Q in qks} f(Q, w)
    where f(Q, w) = w(N^+[Q]) if phi=False, else 2*w(Q) + w(N^+(Q)).
    Returns (t_star, worst_case_w).
    """
    # Deduplicate dominated rows to keep tableau compact
    raw_rows = []
    for Q in qks:
        c1 = closed_out(out, Q)
        if phi:
            row = tuple(2 if v in Q else (1 if v in c1 else 0) for v in range(n))
        else:
            row = tuple(1 if v in c1 else 0 for v in range(n))
        raw_rows.append(row)
    uniq = list(dict.fromkeys(raw_rows))
    # Remove rows dominated by another row (r1 <= r2 entrywise)
    rows = []
    for i, r1 in enumerate(uniq):
        dom = False
        for j, r2 in enumerate(uniq):
            if i != j and all(r1[k] <= r2[k] for k in range(n)):
                dom = True
                break
        if not dom:
            rows.append([Fraction(x) for x in r1])

    m = len(rows)
    cols = n + m
    tab = []
    for i in range(m):
        tab.append(rows[i][:] + [Fraction(1 if j == i else 0) for j in range(m)] + [Fraction(1)])
    tab.append([Fraction(-1) for _ in range(n)] + [Fraction(0) for _ in range(m)] + [Fraction(0)])
    basis = [n + i for i in range(m)]

    while True:
        pcol = -1
        for j in range(cols):
            if tab[m][j] < 0:
                pcol = j
                break
        if pcol == -1:
            break
        prow = -1
        best_ratio = None
        for i in range(m):
            a = tab[i][pcol]
            if a > 0:
                ratio = tab[i][cols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[prow]):
                    best_ratio = ratio
                    prow = i
        assert prow != -1, "Unbounded LP"
        pv = tab[prow][pcol]
        tab[prow] = [x / pv for x in tab[prow]]
        for i in range(m + 1):
            if i != prow and tab[i][pcol] != 0:
                f = tab[i][pcol]
                tab[i] = [tab[i][j] - f * tab[prow][j] for j in range(cols + 1)]
        basis[prow] = pcol

    val = tab[m][cols]
    z = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            z[basis[i]] = tab[i][cols]
    t_star = Fraction(1) / val
    w = [zi / val for zi in z]
    return t_star, w


def random_alpha2_digraph(n, rng, dens=0.7, digon_prob=0.2, require_sc=False):
    for _ in range(400):
        g = [set() for _ in range(n)]
        edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(edges)
        for u, v in edges:
            if not (g[u] & g[v]) and rng.random() <= dens:
                g[u].add(v)
                g[v].add(u)
        out = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if v in g[u]:
                    continue
                r = rng.random()
                if r < digon_prob:
                    out[u].add(v)
                    out[v].add(u)
                elif rng.getrandbits(1):
                    out[u].add(v)
                else:
                    out[v].add(u)
        if not require_sc or is_sc(n, out):
            return out
    return None


def random_weight(n, rng):
    raw = [rng.randint(0, 20) for _ in range(n)]
    if sum(raw) == 0:
        raw[0] = 1
    s = sum(raw)
    return [Fraction(x, s) for x in raw]


def random_stressed_alpha2_sc(n, rng, digon_prob=0.0):
    """Generate SC alpha<=2 digraph with a forced strict C_3 on {1,2,3} inside N_Gbar(0)."""
    for _ in range(400):
        g = [set() for _ in range(n)]
        for b in [1, 2, 3]:
            g[0].add(b)
            g[b].add(0)
        edges = [(i, j) for i in range(n) for j in range(i + 1, n)
                 if not (i == 0 and j <= 3) and not (1 <= i <= 3 and 1 <= j <= 3)]
        rng.shuffle(edges)
        dens = rng.choice([0.5, 0.75, 1.0])
        for u, v in edges:
            if not (g[u] & g[v]) and rng.random() <= dens:
                g[u].add(v)
                g[v].add(u)
        out = [set() for _ in range(n)]
        out[1].add(2); out[2].add(3); out[3].add(1)
        for u in range(n):
            for v in range(u + 1, n):
                if v in g[u] or (1 <= u <= 3 and 1 <= v <= 3):
                    continue
                if rng.random() < digon_prob:
                    out[u].add(v); out[v].add(u)
                elif rng.getrandbits(1):
                    out[u].add(v)
                else:
                    out[v].add(u)
        if is_sc(n, out):
            return out
    return None


# ---------------------------------------------------------------------------
# Gate 1: Audit of Lane 257 Theorem 2.5 (Strict-Arc C_3 & Strict-Acyclic-N_Gbar)
# ---------------------------------------------------------------------------

def gate1_audit_thm25():
    rng = random.Random(25901)
    # 1a. Verify Strict-Acyclic-N_Gbar closure on 40 Delta>=3 digraphs (including digons!)
    checked_acyc = 0
    digon_c3_hits = 0
    while checked_acyc < 40:
        n = rng.choice([7, 8, 9])
        # Build bipartite Gbar with Delta >= 3 (e.g., K_{3,3} or K_{3,4} inside Gbar)
        out = [set() for _ in range(n)]
        # Non-edges: 0 non-adj to {1,2,3} (and maybe 4), make D_strict[N_Gbar(u)] acyclic by ordering + digons!
        g = [set() for _ in range(n)]
        for u in [0, 5]:
            for v in [1, 2, 3]:
                g[u].add(v)
                g[v].add(u)
        if n >= 8:
            g[0].add(4)
            g[4].add(0)
        # Orient all non-Gbar pairs so strict arcs go from lower index to higher index (globally strict-acyclic!),
        # plus add digons freely (which can create 2-digon / 3-digon C_3s while keeping D_strict acyclic!).
        for u in range(n):
            for v in range(u + 1, n):
                if v in g[u]:
                    continue
                r = rng.random()
                if r < 0.45:
                    out[u].add(v)
                    out[v].add(u)
                else:
                    out[u].add(v)
        # Ensure at least one vertex has Delta(Gbar) >= 3
        assert max(len(non_neighbors(n, out, u)) for u in range(n)) >= 3
        assert is_alpha2(n, out)
        sout = strict_out(n, out)
        assert all(is_acyclic(non_neighbors(n, out, u), sout) for u in range(n))
        # Check if there's a digon-assisted C_3 inside some N_Gbar(u)
        for u in range(n):
            nb = non_neighbors(n, out, u)
            for a, b, c in combinations(sorted(nb), 3):
                if (b in out[a] and c in out[b] and a in out[c]) or (c in out[a] and b in out[c] and a in out[b]):
                    digon_c3_hits += 1
                    break
        w = random_weight(n, rng)
        S = best_is_alpha2(n, out, w)
        assert is_qk(n, out, S), "Thm 2.5 failed: IS-maximizer not QK under strict-acyclic N_Gbar!"
        cov = sum(w[x] for x in closed_out(out, S))
        assert cov >= Fraction(n + 1, 2 * n), f"Coverage {cov} < {(n+1)}/{2*n}"
        checked_acyc += 1

    # 1b. Verify Strict-Arc C_3 Obstruction on 40 non-QK IS-maximizers (with digons allowed!)
    non_qk_checked = 0
    for _ in range(4000):
        if non_qk_checked >= 40:
            break
        n = rng.choice([6, 7, 8])
        out = random_stressed_alpha2_sc(n, rng, digon_prob=0.15)
        if out is None:
            continue
        raw = [rng.randint(0, 5) for _ in range(n)]
        raw[0] = 0
        for b in [1, 2, 3]:
            raw[b] = rng.randint(10, 20)
        w = [Fraction(x, sum(raw)) for x in raw]
        S = best_is_alpha2(n, out, w)
        if is_qk(n, out, S):
            continue
        non_qk_checked += 1
        U = set(range(n)) - two_out(out, S)
        # D[U] must be semicomplete
        for u1, u2 in combinations(sorted(U), 2):
            assert (u2 in out[u1] or u1 in out[u2]), "D[U] not semicomplete!"
        A = closed_out(out, S)
        for u in U:
            Bu = non_neighbors(n, out, u) & A
            assert len(Bu) >= 3, f"|B_u|={len(Bu)} < 3"
            assert has_strict_ge2_c3(Bu, out), "Strict-Arc C_3 obstruction violated!"

    assert non_qk_checked >= 40
    print(f"[Gate 1 PASS] Audited L257 Thm 2.5: {checked_acyc}/40 Strict-Acyclic-N_Gbar (Delta>=3, {digon_c3_hits} digon-C_3 hits) + {non_qk_checked}/40 Strict-Arc C_3 Obstruction PASS.")


# ---------------------------------------------------------------------------
# Gate 2: Audit of Lane 257 Prop 2.5a (Digon-Elimination + Thm 2.1 Reduction)
# ---------------------------------------------------------------------------

def gate2_audit_prop25a():
    rng = random.Random(25902)
    checked = 0
    while checked < 40:
        n = rng.choice([6, 7, 8])
        out = random_alpha2_digraph(n, rng, dens=0.7, digon_prob=0.35, require_sc=False)
        if out is None:
            continue
        # Keep only graphs that actually have at least one digon
        digons = [(u, v) for u in range(n) for v in range(u + 1, n) if v in out[u] and u in out[v]]
        if not digons:
            continue
        # Eliminate all digons by orienting each digon arbitrarily
        out_ori = [set(s) for s in out]
        for u, v in digons:
            if rng.getrandbits(1):
                out_ori[v].remove(u)
            else:
                out_ori[u].remove(v)
        assert is_alpha2(n, out_ori)
        qks_D = set(all_qks_alpha2(n, out))
        qks_ori = set(all_qks_alpha2(n, out_ori))
        assert qks_ori.issubset(qks_D), "QK(D') not subset of QK(D)!"
        t_D, _ = exact_simplex_qk_lp(n, out, list(qks_D), phi=False)
        t_ori, _ = exact_simplex_qk_lp(n, out_ori, list(qks_ori), phi=False)
        assert t_D >= t_ori, f"Monotonicity violated: t(D)={t_D} < t(D')={t_ori}"
        phi_D, _ = exact_simplex_qk_lp(n, out, list(qks_D), phi=True)
        phi_ori, _ = exact_simplex_qk_lp(n, out_ori, list(qks_ori), phi=True)
        assert phi_D >= phi_ori, f"Phi monotonicity violated: phi(D)={phi_D} < phi(D')={phi_ori}"
        checked += 1
    print(f"[Gate 2 PASS] Audited L257 Prop 2.5a (Digon-Elimination + QK/Phi LP Monotonicity): {checked}/40 exact Fraction PASS.")


# ---------------------------------------------------------------------------
# Gate 3: Audit of Lane 257 Prop 2.5b (D6* & D8) + NEW QK-FSP* Refutation
# ---------------------------------------------------------------------------

def gate3_audit_prop25b():
    # D6* and D8 from Lane 257
    n6, out6 = decode_adj([14, 20, 8, 2, 45, 1])
    assert is_sc(n6, out6) and is_alpha2(n6, out6)
    digons6 = sum(1 for u in range(n6) for v in range(u + 1, n6) if v in out6[u] and u in out6[v])
    assert digons6 == 0
    qks6 = all_qks_alpha2(n6, out6)
    t6_cov, _ = exact_simplex_qk_lp(n6, out6, qks6, phi=False)
    t6_phi, w6_phi = exact_simplex_qk_lp(n6, out6, qks6, phi=True)
    assert t6_cov == Fraction(2, 3), f"Expected 2/3, got {t6_cov}"
    assert t6_phi == Fraction(5, 6) < 1, f"Expected QK-Phi LP = 5/6 < 1, got {t6_phi}"
    # Verify D6* has a non-QK IS-maximizer under a non-uniform weight (e.g., weight on N^+[0]={0,1,2,3})
    w6_nonqk = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(0)]
    S6 = best_is_alpha2(n6, out6, w6_nonqk)
    assert not is_qk(n6, out6, S6), f"Expected non-QK IS-maximizer on D6*, got {S6}"

    n8, out8 = decode_adj([60, 52, 8, 2, 108, 78, 143, 49])
    assert is_sc(n8, out8) and is_alpha2(n8, out8)
    qks8 = all_qks_alpha2(n8, out8)
    t8_cov, _ = exact_simplex_qk_lp(n8, out8, qks8, phi=False)
    t8_phi, _ = exact_simplex_qk_lp(n8, out8, qks8, phi=True)
    assert t8_cov == Fraction(2, 3), f"Expected 2/3, got {t8_cov}"
    assert t8_phi == Fraction(11, 14) < 1, f"Expected QK-Phi LP = 11/14 < 1, got {t8_phi}"
    # Verify uniform-weight non-QK IS-maximizer (0, 1) on D8
    w8_unif = [Fraction(1, 8)] * 8
    max_unif = max(len(closed_out(out8, S)) for S in [(u,) for u in range(8)] +
                   [(u, v) for u in range(8) for v in range(u + 1, 8) if v not in out8[u] and u not in out8[v]])
    assert max_unif == 6
    assert len(closed_out(out8, (0, 1))) == 6 and not is_qk(n8, out8, (0, 1))

    print(f"[Gate 3 PASS] Audited L257 Prop 2.5b: D6* (6v ori SC, QK LP=2/3, non-QK IS={S6}, NEW QK-Phi LP=5/6<1) & D8 (8v uniform non-QK IS=(0,1), QK LP=2/3, NEW QK-Phi LP=11/14<1).")


# ---------------------------------------------------------------------------
# Gate 4: Audit of Lane 257 Thm 2.6 (King-Repair Lemma & M^-=empty Closure)
# ---------------------------------------------------------------------------

def gate4_audit_thm26():
    rng = random.Random(25904)
    checked = 0
    m_empty_closed = 0
    # 4a. 60 general oriented SC non-QK instances
    for _ in range(4000):
        if checked >= 60:
            break
        n = rng.choice([6, 7, 8, 9])
        out = random_stressed_alpha2_sc(n, rng, digon_prob=0.0)
        if out is None:
            continue
        raw = [rng.randint(0, 5) for _ in range(n)]
        for b in [1, 2, 3]:
            raw[b] = rng.randint(10, 20)
        w = [Fraction(x, sum(raw)) for x in raw]
        S = best_is_alpha2(n, out, w)
        if is_qk(n, out, S):
            continue
        checked += 1
        A = closed_out(out, S)
        M = two_out(out, S) - A
        U = set(range(n)) - two_out(out, S)
        u_star = weighted_king(out, U, w)
        nb = non_neighbors(n, out, u_star)
        B = A & nb
        M_plus = {m for m in M if m in out[u_star]}
        M_zero = M & nb
        M_minus = {m for m in M if u_star in out[m]}
        assert M == (M_plus | M_zero | M_minus)
        k_star = weighted_king(out, nb, w)
        Q_kr = (u_star, k_star)
        assert is_indep(out, Q_kr)
        missed = set(range(n)) - two_out(out, Q_kr)
        assert missed.issubset(M_minus), f"Missed set {missed} not subset of M^- {M_minus}!"
        cov = sum(w[x] for x in closed_out(out, Q_kr))
        lb = (Fraction(1, 2) * sum(w[x] for x in U)
              + sum(w[x] for x in (A - B))
              + sum(w[x] for x in M_plus)
              + Fraction(1, 2) * sum(w[x] for x in nb))
        assert cov >= lb, f"Coverage {cov} < Theorem 2.6 lower bound {lb}!"
        if not M_minus:
            assert is_qk(n, out, Q_kr) and cov >= Fraction(n + 1, 2 * n)
            m_empty_closed += 1

    # 4b. 20 explicit |U|>=2 oriented SC instances with M^- = empty (since |U|=1 in SF forces M^- != empty!)
    # Construct: U={0, 4} (4->0, 0 beats all of M so M^-=empty for u*=0, while M->4 keeps D SC!),
    # B={1,2,3} (C_3), S={5} -> {1,2,3,6}, 6 -> M={7} (or {7,8}), U -> {5,6}, U non-adj to B.
    for idx in range(20):
        n = 8 + (idx % 2)  # 8 or 9
        out = [set() for _ in range(n)]
        # B = {1,2,3} C_3
        out[1].add(2); out[2].add(3); out[3].add(1)
        # U = {0, 4} with 4->0 (weighted king u*=0 when w_0 > w_4? Wait: if 4->0, 4 covers {0,4}, so u*=4!
        # To make u*=0 be the king of U AND have an in-neighbor in U, use U = {0, 4, 5} = C_3: 0->4->5->0!)
        n = 9 + (idx % 2)
        out = [set() for _ in range(n)]
        out[1].add(2); out[2].add(3); out[3].add(1)  # B = {1,2,3}
        out[0].add(4); out[4].add(5); out[5].add(0)  # U = {0,4,5} C_3
        # S = {6}, a = {7}, M = {8} (or {8,9})
        s, a = 6, 7
        M_verts = list(range(8, n))
        # s -> B u {a}
        for v in [1, 2, 3, a]:
            out[s].add(v)
        # a -> M_verts; B -> a
        for m in M_verts:
            out[a].add(m)
        for b in [1, 2, 3]:
            out[b].add(a)
        # U -> {s, a}; U non-adj to B (bipartite Gbar between U and B => alpha=2!)
        for u in [0, 4, 5]:
            out[u].add(s); out[u].add(a)
        # M -> s (keeps M out of N^+[s]); 0 -> M (so M^- = empty for u*=0!), M -> 4 (keeps D SC!)
        for m in M_verts:
            out[m].add(s)
            out[0].add(m)
            out[m].add(4)
            if rng.getrandbits(1): out[5].add(m)
            else: out[m].add(5)
            # Ensure at least one b->m so m cannot beat all of B (keeping S=(s,) strictly unique)
            out[1].add(m)
            for b in [2, 3]:
                if rng.getrandbits(1): out[b].add(m)
                else: out[m].add(b)
        if len(M_verts) == 2:
            out[M_verts[0]].add(M_verts[1])
        assert is_sc(n, out) and is_alpha2(n, out)
        # Weights: heavy on B, slight tie-break w_0 > w_4 = w_5 so u*=0 is weighted king of U!
        raw = [0] * n
        raw[1] = raw[2] = raw[3] = 20
        raw[0] = 3; raw[4] = 1; raw[5] = 1
        w = [Fraction(x, sum(raw)) for x in raw]
        S = best_is_alpha2(n, out, w)
        assert S == (s,) and not is_qk(n, out, S)
        U = set(range(n)) - two_out(out, S)
        assert U == {0, 4, 5}
        u_star = weighted_king(out, U, w)
        assert u_star == 0
        A = closed_out(out, S)
        M = two_out(out, S) - A
        M_minus = {m for m in M if u_star in out[m]}
        assert not M_minus
        nb = non_neighbors(n, out, u_star)
        k_star = weighted_king(out, nb, w)
        Q_kr = (u_star, k_star)
        assert is_qk(n, out, Q_kr)
        cov = sum(w[x] for x in closed_out(out, Q_kr))
        assert cov >= Fraction(n + 1, 2 * n)
        checked += 1
        m_empty_closed += 1

    assert checked >= 80 and m_empty_closed >= 20
    print(f"[Gate 4 PASS] Audited L257 Thm 2.6 (King-Repair Lemma): {checked} non-QK instances satisfy missed<=M^- & exact coverage LB ({m_empty_closed} M^-=empty auto-closed >=(n+1)/(2n)).")


# ---------------------------------------------------------------------------
# Gate 5: NEW Target 2 Results — G_9^KR Sharpness, Thm 2.8, & Named TF Families
# ---------------------------------------------------------------------------

def build_named_gbar(name):
    if name == "And(3)":
        n = 8
        g = [set() for _ in range(n)]
        for u in range(n):
            for d in [3, 4, 5]:
                g[u].add((u + d) % n)
        return g
    if name == "Petersen":
        g = [set() for _ in range(10)]
        for i in range(5):
            for u, v in [(i, (i + 1) % 5), (i, 5 + i), (5 + i, 5 + (i + 2) % 5)]:
                g[u].add(v); g[v].add(u)
        return g
    if name == "Grotzsch":
        g = [set() for _ in range(11)]
        for i in range(5):
            for u, v in [(i, (i + 1) % 5), (5 + i, (i + 1) % 5), (5 + i, (i + 4) % 5), (10, 5 + i)]:
                g[u].add(v); g[v].add(u)
        return g
    if name == "And(4)":
        n = 11
        g = [set() for _ in range(n)]
        for u in range(n):
            for d in [4, 5, 6, 7]:
                g[u].add((u + d) % n)
        return g
    if name == "Clebsch":
        n = 16
        g = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if bin(u ^ v).count("1") in (1, 4):
                    g[u].add(v); g[v].add(u)
        return g
    raise ValueError(name)


def gate5_target2_new():
    # 5a. Verify NEW G_9^KR sharpness witness for 1-step King-Repair (and Thm 2.8 Hyp 3)
    adj9 = [384, 260, 264, 258, 161, 193, 145, 270, 112]
    n9, out9 = decode_adj(adj9)
    assert is_sc(n9, out9) and is_alpha2(n9, out9)
    digons9 = sum(1 for u in range(n9) for v in range(u + 1, n9) if v in out9[u] and u in out9[v])
    assert digons9 == 0
    assert max(len(non_neighbors(n9, out9, u)) for u in range(n9)) == 4
    # Verify Gbar is bipartite: {1,2,3} vs {0,4,5,6} (and 7,8 isolated in Gbar)
    for u in range(n9):
        for v in non_neighbors(n9, out9, u):
            assert (u in {1, 2, 3}) != (v in {1, 2, 3}), "Gbar(G_9^KR) not bipartite!"
    w9 = [Fraction(0), Fraction(7, 31), Fraction(7, 31), Fraction(7, 31),
          Fraction(10, 93), Fraction(10, 93), Fraction(10, 93), Fraction(0), Fraction(0)]
    assert sum(w9) == 1
    S9 = best_is_alpha2(n9, out9, w9)
    assert S9 == (7,) and sum(w9[x] for x in closed_out(out9, S9)) == Fraction(21, 31)
    assert not is_qk(n9, out9, S9)
    U9 = set(range(n9)) - two_out(out9, S9)
    assert U9 == {0}
    for b in [1, 2, 3]:
        assert is_qk(n9, out9, (0, b))
        cov_ub = sum(w9[x] for x in closed_out(out9, (0, b)))
        assert cov_ub == Fraction(14, 31) < Fraction(1, 2)
    assert is_qk(n9, out9, (1, 4)) and sum(w9[x] for x in closed_out(out9, (1, 4))) == Fraction(2, 3)
    t9, _ = exact_simplex_qk_lp(n9, out9, all_qks_alpha2(n9, out9), phi=False)
    assert t9 == Fraction(2, 3)

    # 5b. Verify NEW Thm 2.8 (3-Pair C_3-Averaging King-Repair Closure) on 60 Delta(Gbar)<=3 non-QK M^-!=empty instances
    rng = random.Random(25905)
    thm28_hits = 0
    for _ in range(8000):
        if thm28_hits >= 60:
            break
        n = rng.choice([6, 7, 8, 9, 10])
        g = [set() for _ in range(n)]
        for b in [1, 2, 3]:
            g[0].add(b); g[b].add(0)
        edges = [(i, j) for i in range(1, n) for j in range(i + 1, n) if not (i <= 3 and j <= 3)]
        rng.shuffle(edges)
        for u, v in edges:
            if len(g[u]) < 3 and len(g[v]) < 3 and not (g[u] & g[v]) and rng.random() <= 0.7:
                g[u].add(v); g[v].add(u)
        out = [set() for _ in range(n)]
        out[1].add(2); out[2].add(3); out[3].add(1)
        for u in range(n):
            for v in range(u + 1, n):
                if v in g[u] or (1 <= u <= 3 and 1 <= v <= 3):
                    continue
                if rng.getrandbits(1): out[u].add(v)
                else: out[v].add(u)
        if not is_sc(n, out):
            continue
        raw = [0] * n
        raw[1] = raw[2] = raw[3] = 10
        for v in range(4, n):
            if 0 in out[v]:
                raw[v] = rng.randint(1, 12)
        s = sum(raw)
        w = [Fraction(x, s) for x in raw]
        S = best_is_alpha2(n, out, w)
        if is_qk(n, out, S):
            continue
        A = closed_out(out, S)
        M = two_out(out, S) - A
        U = set(range(n)) - two_out(out, S)
        u_star = weighted_king(out, U, w)
        B = sorted(non_neighbors(n, out, u_star))
        if len(B) != 3:
            continue
        M_minus = {m for m in M if u_star in out[m]}
        if not M_minus:
            continue
        # Check Thm 2.8 hypotheses: all P_i QKs and D[M^-_0] has an out-dominating vertex
        if not all(is_qk(n, out, (u_star, b)) for b in B):
            continue
        M0 = {m for m in M_minus if not any(m in out[b] for b in B)}
        has_dom = (not M0) or any(M0.issubset((out[m] & M0) | {m}) for m in M0)
        if not has_dom:
            continue
        avg = sum(sum(w[x] for x in closed_out(out, (u_star, b))) for b in B) / 3
        assert avg >= Fraction(1, 2), f"Thm 2.8 violated: avg={avg} < 1/2!"
        thm28_hits += 1
    assert thm28_hits >= 60

    # 5c. Exact Fraction Simplex on named triangle-free complements (incl. Clebsch 16v!)
    named_mins = {}
    for gname in ["And(3)", "Petersen", "Grotzsch", "And(4)", "Clebsch"]:
        gbar = build_named_gbar(gname)
        n = len(gbar)
        trials = 4 if n <= 11 else 2
        best_t = Fraction(1)
        for _ in range(trials):
            for _attempt in range(100):
                out = [set() for _ in range(n)]
                for u in range(n):
                    for v in range(u + 1, n):
                        if v in gbar[u]:
                            continue
                        if rng.getrandbits(1): out[u].add(v)
                        else: out[v].add(u)
                if is_sc(n, out):
                    break
            qks = all_qks_alpha2(n, out)
            t_cov, _ = exact_simplex_qk_lp(n, out, qks, phi=False)
            assert t_cov >= Fraction(n + 1, 2 * n), f"{gname} t_cov={t_cov} < (n+1)/(2n)"
            if t_cov < best_t:
                best_t = t_cov
        named_mins[gname] = str(best_t)

    print(f"[Gate 5 PASS] NEW Target 2: G_9^KR sharpness (all 3 KR pairs QK w/ cov=14/31<1/2, LP=2/3) + Thm 2.8 ({thm28_hits}/60 M^-!=empty avg>=1/2) + Named TF exact LP {named_mins}.")


# ---------------------------------------------------------------------------
# Gate 6 & Gate 7: Audit of Lemma 6.4 Sharpness (W_9^cyc, W_9^noOK) & NEW W_11^both
# ---------------------------------------------------------------------------

def find_out_kernel(verts, out):
    vlist = sorted(verts)
    vset = set(vlist)
    for r in range(1, len(vlist) + 1):
        for comb in combinations(vlist, r):
            if not is_indep(out, comb):
                continue
            c1 = set(comb)
            for u in comb:
                c1 |= (out[u] & vset)
            if c1 == vset:
                return set(comb)
    return None


def run_iter_bwd(n, out, Qw):
    U = set(range(n)) - two_out(out, Qw)
    if not U:
        return ("direct_empty", sorted(Qw), [])
    M = find_out_kernel(U, out)
    if M is None:
        return ("no_ok_U", sorted(U), [])
    B = {q for q in Qw if any(q in out[m] for m in M)}
    if not B:
        Q = set(Qw) | M
        assert is_qk(n, out, Q)
        return ("direct", sorted(Q), [])
    Q = (set(Qw) - B) | M
    if is_qk(n, out, Q):
        return ("drop", sorted(Q), [])
    trace = [sorted(Q)]
    seen = {tuple(sorted(Q))}
    for _ in range(20):
        U_t = set(range(n)) - two_out(out, Q)
        if not U_t:
            return ("closed", sorted(Q), trace)
        c1 = closed_out(out, Q)
        c2 = two_out(out, Q)
        layer2 = c2 - c1
        Y_t = {y for y in layer2 if (out[y] & U_t)}
        # Verify Lemma 6.4 Invariant I2 (bridge propagation)
        assert all(any(u in out[y] for y in Y_t) for u in U_t)
        K_t = find_out_kernel(Y_t, out)
        if K_t is None:
            return ("no_ok", sorted(Y_t), trace)
        C_t = {q for q in Q if any(q in out[k] for k in K_t)}
        Q_next = (Q - C_t) | K_t
        # Verify Lemma 6.4 Invariant I1 (universal independence)
        assert is_indep(out, Q_next)
        trace.append((sorted(U_t), sorted(Y_t), sorted(K_t), sorted(C_t), sorted(Q_next)))
        tkey = tuple(sorted(Q_next))
        if tkey in seen:
            return ("cycle", sorted(Q_next), trace)
        seen.add(tkey)
        Q = Q_next
    return ("timeout", sorted(Q), trace)


def verify_sp_pair(Wset, out, Q0, Q1):
    assert Q0.issubset(Wset) and Q1.issubset(Wset) and not (Q0 & Q1)
    assert is_indep(out, Q0) and is_indep(out, Q1)
    assert two_out(out, Q0, Wset) == Wset and two_out(out, Q1, Wset) == Wset
    assert (closed_out(out, Q0, Wset) | closed_out(out, Q1, Wset)) == Wset


def gate6_audit_lemma64_w9():
    # W_9^cyc
    n_c, out_c = decode_adj([6, 300, 80, 288, 3, 12, 182, 32, 2])
    W_c, R_c = {0, 1, 2, 3, 4, 5, 6, 8}, {7}
    assert is_sf(range(n_c), out_c) and is_sf(W_c, out_c) and is_2dicolorable(W_c, out_c) and is_acyclic(R_c, out_c)
    Q0_c, Q1_c = {2, 3}, {4, 5}
    verify_sp_pair(W_c, out_c, Q0_c, Q1_c)
    r0_c = run_iter_bwd(n_c, out_c, Q0_c)
    r1_c = run_iter_bwd(n_c, out_c, Q1_c)
    assert r0_c[0] in ("direct", "direct_empty") and len(r0_c[1]) <= 4
    assert r1_c[0] == "cycle" and r1_c[1] == [4, 7]
    # Verify exact period-3 cycle [4,7] -> [2,7] -> [1,7] -> [4,7] and C^(1) = {2} not subset Q1_c
    states = [r1_c[2][0]] + [step[4] for step in r1_c[2][1:]]
    assert states == [[4, 7], [2, 7], [1, 7], [4, 7]], f"Unexpected cycle: {states}"
    assert r1_c[2][2][3] == [2] and not ({2}.issubset(Q1_c))

    # W_9^noOK
    n_n, out_n = decode_adj([16, 384, 16, 320, 296, 15, 273, 16, 33])
    W_n, R_n = {0, 1, 2, 3, 4, 5, 6, 8}, {7}
    assert is_sf(range(n_n), out_n) and is_sf(W_n, out_n) and is_2dicolorable(W_n, out_n) and is_acyclic(R_n, out_n)
    Q0_n, Q1_n = {5, 6}, {4}
    verify_sp_pair(W_n, out_n, Q0_n, Q1_n)
    r0_n = run_iter_bwd(n_n, out_n, Q0_n)
    r1_n = run_iter_bwd(n_n, out_n, Q1_n)
    assert r0_n[0] in ("direct", "direct_empty") and len(r0_n[1]) <= 4
    assert r1_n[0] == "no_ok" and r1_n[1] == [3, 5, 8]
    # Confirm D[{3,5,8}] is a directed C_3 (kernel-free)
    assert 8 in out_n[3] and 5 in out_n[8] and 3 in out_n[5]
    assert 3 not in out_n[8] and 8 not in out_n[5] and 5 not in out_n[3]
    assert find_out_kernel({3, 5, 8}, out_n) is None

    print("[Gate 6 PASS] Audited L257 Lemma 6.4 Sharpness at n=9: W_9^cyc ([4,7]->[2,7]->[1,7]->[4,7], C^(1)={2}!<=Q_W) & W_9^noOK (D[Y^(0)]=C_3({3,5,8})).")


def gate7_target3_two_sided():
    # Verify NEW 11-vertex two-sided Iterated Bridge-with-Drop failure witness W_11^both
    adj11 = [240, 512, 304, 0, 165, 139, 0, 262, 1544, 1, 80]
    n11, out11 = decode_adj(adj11)
    W11 = set(range(8))
    R11 = {8, 9, 10}
    assert is_sf(range(n11), out11), "W_11^both not source-free!"
    assert is_sf(W11, out11), "D[W] not source-free!"
    # Explicit 3-dicoloring V0={0,1,2,3}, V1={4,5,6,7}, R={8,9,10}
    assert is_acyclic({0, 1, 2, 3}, out11) and is_acyclic({4, 5, 6, 7}, out11) and is_acyclic(R11, out11)
    Q0, Q1 = {0, 3}, {1, 4}
    verify_sp_pair(W11, out11, Q0, Q1)
    r0 = run_iter_bwd(n11, out11, Q0)
    r1 = run_iter_bwd(n11, out11, Q1)
    assert r0[0] == "no_ok" and r0[1] == [2, 5, 7], f"Side 0 unexpected: {r0}"
    assert r1[0] == "no_ok" and r1[1] == [2, 5, 7], f"Side 1 unexpected: {r1}"
    # Verify D[{2,5,7}] is a kernel-free directed C_3 (2->5->7->2? check exact arcs!)
    assert find_out_kernel({2, 5, 7}, out11) is None
    # Verify W_11^both STILL satisfies SQK (has a small QK of size <= 5)
    small_qk = None
    for r in range(1, 6):
        for comb in combinations(range(n11), r):
            if is_qk(n11, out11, comb):
                small_qk = comb
                break
        if small_qk is not None:
            break
    assert small_qk is not None and 2 * len(small_qk) <= n11

    print(f"[Gate 7 PASS] NEW Target 3: W_11^both (11v k=3 SF-W, W={{0..7}}, R={{8,9,10}}) fails Iterated Bridge-with-Drop on BOTH sides (Side 0 Q0={{0,3}} -> no_ok C_3={{2,5,7}}, Side 1 Q1={{1,4}} -> no_ok C_3={{2,5,7}}); SQK holds via Q={list(small_qk)} (size {len(small_qk)}<=5).")


if __name__ == "__main__":
    gate1_audit_thm25()
    gate2_audit_prop25a()
    gate3_audit_prop25b()
    gate4_audit_thm26()
    gate5_target2_new()
    gate6_audit_lemma64_w9()
    gate7_target3_two_sided()
    print("ALL 7 GATES PASSED!")
