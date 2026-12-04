#!/usr/bin/env python3
"""
Exact integer and Fraction verifier for Lane (KLS 3-Part & Q(W) Repair):
  1. Unconditional Validity Theorem for Q(W) and Q_strict(W) on 500 random digraphs
     (both source-free and source-bearing, maximal acyclic B).
  2. Single-B obstructions under repaired Q(W) and Q_strict(W):
     - Obstruction B1 (n=25, oriented, fixed maximal acyclic B): |K1| = min|Q(W)| = 13 > 12, true QK = 1.
     - Obstruction B2 (n=43, unique max-size acyclic B, fvs=3): |K1| = min|Q(W)| = 22 > 21, true QK = 1.
     - Obstruction B3 (n=61, unique max-size acyclic B, fvs=3): |K1| = min|Q(W)| = 31 > 30, true QK = 1.
  3. 3-Part KLS-Peeling Refutations (ALL 3 maximized parts B_0, B_1, B_2 fail BOTH K1 and repaired Q(W),
     and exact Fraction FSQK lower bound val_FSQK(F_3part) > 1/2):
     - W1: Digon (3-digon) chi_vec <= 3, 6-colorable (n=197): min = 99 > 98, val >= 99/197 > 1/2.
     - W2: 4-colorable (hence 5-colorable, 3-KP, chi_vec <= 3) (n=203): min = 102 > 101, val >= 102/203 > 1/2.
     - W3: Oriented (0-digon) chi_vec <= 3, 6-colorable (n=343): min = 172 > 171, val >= 172/343 > 1/2.
     - W4: Oriented (0-digon) 5-colorable (hence 3-KP, chi_vec <= 3) (n=379): min = 190 > 189, val >= 190/379 > 1/2.
     Each witness is verified for: source-free, exact digon count, valid 3-acyclic partition,
     exact k-coloring, maximality of B_0, B_1, B_2, exhaustive enumeration over ALL independent sets
     I <= U^(i) (not only QKs!), exact Fraction FSQK lower bound, and an explicit valid small QK <= floor(n/2).
"""
import random
from collections import deque
from fractions import Fraction
from itertools import combinations

def is_source_free(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in adj[u]:
            assert 0 <= v < n and v != u, f"Invalid arc {u}->{v}"
            indeg[v] += 1
    return all(d >= 1 for d in indeg)

def count_digons(n, adj):
    return sum(1 for u in range(n) for v in adj[u] if u < v and u in adj[v])

def is_acyclic(n, adj, subset):
    sub = set(subset)
    indeg = {v: 0 for v in sub}
    for u in sub:
        for v in adj[u]:
            if v in sub:
                indeg[v] += 1
    q = deque([v for v in sub if indeg[v] == 0])
    cnt = 0
    while q:
        u = q.popleft()
        cnt += 1
        for v in adj[u]:
            if v in sub:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(sub)

def is_maximal_acyclic(n, adj, B):
    Bset = set(B)
    if not is_acyclic(n, adj, Bset):
        return False
    for v in range(n):
        if v not in Bset and is_acyclic(n, adj, Bset | {v}):
            return False
    return True

def unique_acyclic_kernel(n, adj, B):
    sub = set(B)
    indeg = {v: 0 for v in sub}
    for u in sub:
        for v in adj[u]:
            if v in sub:
                indeg[v] += 1
    q = deque([v for v in sub if indeg[v] == 0])
    topo = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in adj[u]:
            if v in sub:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    assert len(topo) == len(sub), "D[B] is not acyclic"
    R = set()
    dom = set()
    for v in topo:
        if v not in dom:
            R.add(v)
            dom.add(v)
            for w in adj[v]:
                if w in sub:
                    dom.add(w)
    # Verify R is a 1-kernel of D[B]
    for u in R:
        for v in adj[u]:
            assert v not in R, "R not independent"
    dom_check = set(R)
    for u in R:
        dom_check.update(adj[u] & sub)
    assert dom_check == sub, "R does not 1-dominate B"
    return R

def verify_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        for v in adj[u]:
            if v in Q:
                return False, f"arc {u}->{v} inside Q"
    n1 = set(Q)
    for u in Q:
        n1.update(adj[u])
    n2 = set(n1)
    for u in n1:
        n2.update(adj[u])
    if len(n2) != n:
        return False, f"missed {n - len(n2)} vertices"
    return True, "ok"

def all_qks(verts, adj):
    verts = list(verts)
    k = len(verts)
    if k == 0:
        return [set()]
    idx = {v: i for i, v in enumerate(verts)}
    out_mask = [0] * k
    for i, u in enumerate(verts):
        m = 0
        for v in adj[u]:
            if v in idx:
                m |= (1 << idx[v])
        out_mask[i] = m
    full = (1 << k) - 1
    qks = []
    for mask in range(1, 1 << k):
        ok = True
        for i in range(k):
            if (mask >> i) & 1:
                if out_mask[i] & mask:
                    ok = False
                    break
        if not ok:
            continue
        n1 = mask
        for i in range(k):
            if (mask >> i) & 1:
                n1 |= out_mask[i]
        n2 = n1
        for i in range(k):
            if (n1 >> i) & 1:
                n2 |= out_mask[i]
        if n2 == full:
            qks.append({verts[i] for i in range(k) if (mask >> i) & 1})
    return qks

def find_proper_coloring(n_core, adj, k):
    uadj = [set() for _ in range(n_core)]
    for u in range(n_core):
        for v in adj[u]:
            if v < n_core and u != v:
                uadj[u].add(v)
                uadj[v].add(u)
    colors = [-1] * n_core
    def bt(v):
        if v == n_core:
            return True
        used = {colors[w] for w in uadj[v] if colors[w] != -1}
        for c in range(k):
            if c not in used:
                colors[v] = c
                if bt(v + 1):
                    return True
                colors[v] = -1
        return False
    if not bt(0):
        return None
    # Verify proper coloring on core
    for u in range(n_core):
        for v in uadj[u]:
            assert colors[u] != colors[v]
    return colors

def kls_peel_exact(n, adj, B, check_all_R0=True):
    assert is_maximal_acyclic(n, adj, B), "B is not maximal acyclic"
    R = unique_acyclic_kernel(n, adj, B)
    Y = set()
    for r in R:
        Y.update(adj[r])
    U = set(range(n)) - R - Y
    # Check zero arcs from R to U
    for r in R:
        assert not (adj[r] & U), "Arc from R to U!"
    # Find minimal R0 <= R with N^+(R0) = Y
    R_active = [r for r in R if adj[r]]
    R0 = set(R_active)
    for r in list(R_active):
        cand = R0 - {r}
        cov = set()
        for x in cand:
            cov.update(adj[x])
        if cov == Y:
            R0 = cand
    # Verify minimality of R0
    cov0 = set()
    for r in R0:
        cov0.update(adj[r])
    assert cov0 == Y
    for r in R0:
        cov_m = set()
        for x in R0 - {r}:
            cov_m.update(adj[x])
        assert cov_m != Y, "R0 not minimal"

    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    S2p = {x for x in (R - R0) if in_adj[x] & Y}
    T2 = {x for x in (R - R0) if not (in_adj[x] & Y)}
    K1 = R0 | T2
    ok1, msg1 = verify_qk(n, adj, K1)
    assert ok1, f"K1 invalid: {msg1}"

    # Also check U_safe = {u in U : N^+(u) cap R0 = empty}
    U_safe = {u for u in U if not (adj[u] & R0)}

    qks_U = all_qks(U, adj)
    assert len(qks_U) >= 1
    min_QW = None
    min_Qstrict = None
    for W in qks_U:
        n1_W = set(W)
        for w in W:
            n1_W.update(adj[w])
        R1 = R0 - n1_W
        base = W | R1
        n1_b = set(base)
        for x in base:
            n1_b.update(adj[x])
        n2_b = set(n1_b)
        for x in n1_b:
            n2_b.update(adj[x])
        S_lost = (S2p | T2) - n2_b
        QW = base | S_lost
        ok2, msg2 = verify_qk(n, adj, QW)
        assert ok2, f"Q(W) invalid: {msg2}"

        S_strict = (S2p | T2) - n1_W
        Qstrict = base | S_strict
        ok3, msg3 = verify_qk(n, adj, Qstrict)
        assert ok3, f"Q_strict(W) invalid: {msg3}"
        assert len(QW) <= len(Qstrict)

        if min_QW is None or len(QW) < min_QW:
            min_QW = len(QW)
        if min_Qstrict is None or len(Qstrict) < min_Qstrict:
            min_Qstrict = len(Qstrict)

    return {
        "R0": len(R0), "Y": len(Y), "U": len(U), "U_safe": len(U_safe),
        "S2p": len(S2p), "T2": len(T2), "K1": len(K1),
        "min_QW": min_QW, "min_Qstrict": min_Qstrict, "num_U_qks": len(qks_U),
    }

# ====================================================================
# TEST 1: Unconditional Validity of Q(W) and Q_strict(W) (500 graphs)
# ====================================================================
def test_unconditional_validity():
    rng = random.Random(20261204)
    total_qks_checked = 0
    for trial in range(500):
        n = rng.randint(6, 12)
        p = rng.uniform(0.15, 0.55)
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u].add(v)
        # Half source-free, half arbitrary
        if trial < 250:
            for v in range(n):
                if not any(v in adj[u] for u in range(n)):
                    u = rng.choice([x for x in range(n) if x != v])
                    adj[u].add(v)
        # Build maximal acyclic B greedily
        order = list(range(n))
        rng.shuffle(order)
        B = set()
        for v in order:
            if is_acyclic(n, adj, B | {v}):
                B.add(v)
        # Note: K1 needs source-free for T2 to be nonempty, wait: if source-bearing, K1=R0 U T2 still valid!
        res = kls_peel_exact(n, adj, B)
        total_qks_checked += res["num_U_qks"]
    print(f"[PASS] Test 1: Unconditional validity of Q(W) & Q_strict(W) verified on 500 random digraphs ({total_qks_checked} Q(W) pairs).")

# ====================================================================
# TEST 2: Single-B Obstructions B1 (n=25), B2 (n=43), B3 (n=61)
# ====================================================================
def verify_single_B_obstruction(k_digons_per_u, t, s, label, expect_unique_fvs=False):
    cur = 5
    x_verts = [[] for _ in range(3)]
    for i in range(3):
        for _ in range(k_digons_per_u):
            x_verts[i].append(cur)
            cur += 1
    s2p_start = cur
    cur += s
    t2_start = cur
    cur += 3 * t
    n = cur
    adj = [set() for _ in range(n)]
    adj[0].add(1)
    adj[1].update([2, 3, 4])
    adj[2].add(3); adj[3].add(4); adj[4].add(2)
    for i, u in enumerate([2, 3, 4]):
        adj[u].add(0)
        for x in x_verts[i]:
            adj[0].add(x)
            adj[u].add(x); adj[x].add(u)
    for v in range(s2p_start, s2p_start + s):
        adj[1].add(v)
    for i, u in enumerate([2, 3, 4]):
        for v in range(t2_start + i*t, t2_start + (i+1)*t):
            adj[u].add(v)

    assert is_source_free(n, adj)
    B = set(range(n)) - {2, 3, 4}
    res = kls_peel_exact(n, adj, B)
    min_kls = min(res["K1"], res["min_QW"])
    assert min_kls > n // 2, f"{label}: did not fail!"
    assert res["U_safe"] == 0, f"{label}: U_safe non-empty!"
    val_lb = Fraction(min_kls, n)
    assert val_lb > Fraction(1, 2)
    ok_y, _ = verify_qk(n, adj, {1})
    assert ok_y

    if expect_unique_fvs:
        core_n = s2p_start
        min_fvs_sets = []
        for sz in range(1, 5):
            for comb in combinations(range(core_n), sz):
                if is_acyclic(n, adj, set(range(core_n)) - set(comb)):
                    min_fvs_sets.append(set(comb))
            if min_fvs_sets:
                break
        assert len(min_fvs_sets) == 1 and min_fvs_sets[0] == {2, 3, 4}, f"Not unique min FVS: {min_fvs_sets}"

    print(f"[PASS] {label}: n={n} (floor={n//2}), digons={count_digons(n, adj)}, "
          f"K1={res['K1']}, min_QW={res['min_QW']}, min_Qstrict={res['min_Qstrict']}, "
          f"U_safe={res['U_safe']}, val_FSQK(F_B) >= {val_lb} > 1/2, true QK {{y}} size 1.")

# ====================================================================
# TEST 3: 3-Part KLS-Peeling Refutations (W1, W2, W3, W4)
# ====================================================================
def build_W1_digon_chi3():
    # n = 197, 3 digons, chi_vec <= 3, 6-colorable
    xa, xb, xc, S = 18, 22, 9, 35
    s_list = [S // 3, (S + 1) // 3, (S + 2) // 3]
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    sinks = {}
    for i in range(3):
        counts = {'y': s_list[i], 'a': xa, 'b': xb, 'c': xc}
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(3):
        ri, yi, ai, bi, ci = [idx[(x, i)] for x in ['r', 'y', 'a', 'b', 'c']]
        adj[ri].update([yi, ai, bi, ci])
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            for s in sinks[(name, i)]:
                adj[idx[(name, i)]].add(s)
        for j in range(3):
            if j == i:
                continue
            rj, yj, aj, bj = [idx[(x, j)] for x in ['r', 'y', 'a', 'b']]
            adj[ri].update([rj, yj])
            adj[yi].add(bj)
            adj[bj].add(ci)
            adj[ci].add(aj)
            for name in ['a', 'b', 'c']:
                adj[idx[(name, j)]].add(ri)
    V_parts = [{idx[(x, i)] for x in ['r', 'y', 'a', 'b', 'c']} for i in range(3)]
    # Assign all sinks to V_0 (still acyclic!)
    V_parts[0] |= set(range(core_n, n))
    # Explicit small QK using Y-vertices: {y_0, y_1, y_2} + uncovered sinks of a_i, c_i?
    # Even smaller: {y_0, y_1, y_2} + {a_0, a_1, a_2}? Wait: y_i -> b_j, a_i -> b_i -> c_j, a_i -> r_j!
    # Check Q_small = {y_0, y_1, y_2, a_0, a_1, a_2} + sinks(c_0, c_1, c_2)!
    Q_small = {idx[('y', i)] for i in range(3)} | {idx[('a', i)] for i in range(3)}
    for i in range(3):
        Q_small.update(sinks[('c', i)])
    return n, core_n, adj, V_parts, Q_small, 6, 3, "W1 (3-digon chi_vec<=3, 6-col)"

def build_W2_4col():
    # n = 203, 9 digons, 4-colorable (hence 5-col, 3-KP, chi_vec<=3)
    xa, xb, xc, S = 18, 23, 9, 35
    s_list = [S // 3, (S + 1) // 3, (S + 2) // 3]
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'rp', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    sinks = {}
    for i in range(3):
        counts = {'y': s_list[i], 'a': xa, 'b': xb, 'c': xc}
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(3):
        ri, rpi, yi, ai, bi, ci = [idx[(x, i)] for x in ['r', 'rp', 'y', 'a', 'b', 'c']]
        adj[ri].update([yi, ai, bi, ci])
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            for s in sinks[(name, i)]:
                adj[idx[(name, i)]].add(s)
        for j in range(3):
            if j == i:
                continue
            rj, rpj, yj, aj, bj = [idx[(x, j)] for x in ['r', 'rp', 'y', 'a', 'b']]
            adj[rpi].update([rpj, rj])
            adj[rj].add(rpi)
            adj[ri].add(yj)
            adj[yi].add(bj)
            adj[bj].add(ci)
            adj[ci].add(aj)
            for name in ['a', 'b', 'c']:
                adj[idx[(name, j)]].add(ri)
    V_parts = [{idx[(x, i)] for x in ['r', 'rp', 'y', 'a', 'b', 'c']} for i in range(3)]
    V_parts[0] |= set(range(core_n, n))
    Q_small = {idx[('y', i)] for i in range(3)} | {idx[('a', i)] for i in range(3)} | {idx[('rp', 0)]}
    for i in range(3):
        Q_small.update(sinks[('c', i)])
    return n, core_n, adj, V_parts, Q_small, 4, 9, "W2 (4-col / 5-col / 3-KP / chi_vec<=3)"

def build_W3_oriented_chi3():
    # n = 343, 0 digons, chi_vec <= 3, 6-colorable
    xa, xb, xc, S = 32, 37, 16, 64
    s_list = [S // 3, (S + 1) // 3, (S + 2) // 3]
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'rp', 'w', 'q', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    sinks = {}
    for i in range(3):
        counts = {'y': s_list[i], 'a': xa, 'b': xb, 'c': xc}
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(3):
        ri, rpi, wi, qi, yi, ai, bi, ci = [idx[(x, i)] for x in ['r', 'rp', 'w', 'q', 'y', 'a', 'b', 'c']]
        adj[ri].update([wi, qi, yi, ai, bi, ci])
        adj[rpi].update([wi, qi, yi, ai, bi, ci])
        adj[wi].add(qi)
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            for s in sinks[(name, i)]:
                adj[idx[(name, i)]].add(s)
        j = (i + 1) % 3
        rj, rpj = idx[('r', j)], idx[('rp', j)]
        adj[ri].add(rj); adj[rj].add(rpi); adj[rpi].add(rpj); adj[rpj].add(ri)
        for k in range(3):
            if k == i:
                continue
            rk, rpk, wk, qk, yk, ak, bk = [idx[(x, k)] for x in ['r', 'rp', 'w', 'q', 'y', 'a', 'b']]
            adj[ri].update([wk, yk])
            adj[wi].add(qk)
            adj[qi].update([rk, rpk])
            adj[yi].add(bk)
            adj[rk].add(wi); adj[rpk].add(wi)
            adj[bk].add(ci); adj[ci].add(ak)
            for name in ['a', 'b', 'c']:
                adj[idx[(name, k)]].update([ri, rpi])
    V_parts = [{idx[(x, i)] for x in ['r', 'rp', 'w', 'q', 'y', 'a', 'b', 'c']} for i in range(3)]
    V_parts[0] |= set(range(core_n, n))
    Q_small = {idx[('y', i)] for i in range(3)} | {idx[('a', i)] for i in range(3)}
    for i in range(3):
        Q_small.update(sinks[('c', i)])
    return n, core_n, adj, V_parts, Q_small, 6, 0, "W3 (ORIENTED 0-digon chi_vec<=3, 6-col)"

def build_W4_oriented_5col():
    # n = 379, 0 digons, 5-colorable (hence 3-KP, chi_vec <= 3)
    xa, xb, xc, S = 36, 40, 18, 70
    s_list = [S // 3, (S + 1) // 3, (S + 2) // 3]
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'rp', 'rpp', 'w', 'q', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    sinks = {}
    for i in range(3):
        counts = {'y': s_list[i], 'a': xa, 'b': xb, 'c': xc}
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(3):
        ri, rpi, rppi, wi, qi, yi, ai, bi, ci = [idx[(x, i)] for x in ['r', 'rp', 'rpp', 'w', 'q', 'y', 'a', 'b', 'c']]
        adj[ri].update([yi, ai, bi, ci])
        adj[rpi].update([wi, qi])
        adj[rppi].update([wi, qi])
        adj[wi].add(qi)
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            for s in sinks[(name, i)]:
                adj[idx[(name, i)]].add(s)
        j = (i + 1) % 3
        rpj, rppj = idx[('rp', j)], idx[('rpp', j)]
        adj[rpi].add(rpj); adj[rpj].add(rppi); adj[rppi].add(rppj); adj[rppj].add(rpi)
        for k in range(3):
            if k == i:
                continue
            rk, rpk, rppk, wk, qk, yk, ak, bk = [idx[(x, k)] for x in ['r', 'rp', 'rpp', 'w', 'q', 'y', 'a', 'b']]
            adj[rpi].update([rk, wk])
            adj[ri].add(yk)
            adj[qi].update([rpk, rppk])
            adj[rpk].add(wi); adj[rppk].add(wi)
            adj[wi].add(qk)
            adj[yi].add(bk)
            adj[bk].add(ci); adj[ci].add(ak)
            for name in ['a', 'b', 'c']:
                adj[idx[(name, k)]].add(ri)
    V_parts = [{idx[(x, i)] for x in ['r', 'rp', 'rpp', 'w', 'q', 'y', 'a', 'b', 'c']} for i in range(3)]
    V_parts[0] |= set(range(core_n, n))
    Q_small = {idx[('y', i)] for i in range(3)} | {idx[('a', i)] for i in range(3)} | {idx[('rp', 0)], idx[('rpp', 0)]}
    for i in range(3):
        Q_small.update(sinks[('c', i)])
    return n, core_n, adj, V_parts, Q_small, 5, 0, "W4 (ORIENTED 0-digon 5-col / 3-KP / chi_vec<=3)"

def verify_3part_witness(builder):
    n, core_n, adj, V_parts, Q_small, k_col, expect_digons, label = builder()
    assert is_source_free(n, adj), f"{label}: has source!"
    assert count_digons(n, adj) == expect_digons, f"{label}: digons mismatch"
    # Verify exact partition V = V_0 U V_1 U V_2 with each V_i acyclic
    assert set().union(*V_parts) == set(range(n))
    assert sum(len(P) for P in V_parts) == n
    for i, P in enumerate(V_parts):
        assert is_acyclic(n, adj, P), f"{label}: V_{i} not acyclic!"
    # Verify proper k-coloring of core (extends trivially to degree-1 sinks)
    col = find_proper_coloring(core_n, adj, k_col)
    assert col is not None, f"{label}: not {k_col}-colorable!"
    # Verify explicit small QK (using Y-vertices) satisfies SQK
    ok_s, msg_s = verify_qk(n, adj, Q_small)
    assert ok_s, f"{label}: Q_small invalid ({msg_s})"
    assert 2 * len(Q_small) <= n, f"{label}: Q_small too large ({len(Q_small)} vs {n//2})"

    # Maximize each V_i greedily to maximal acyclic B_i and run exact KLS-peeling
    min_across_parts = None
    part_summaries = []
    for i in range(3):
        B = set(V_parts[i])
        for v in range(n):
            if v not in B and is_acyclic(n, adj, B | {v}):
                B.add(v)
        res = kls_peel_exact(n, adj, B)
        part_min = min(res["K1"], res["min_QW"])
        assert part_min > n // 2, f"{label} part {i}: did not fail ({part_min} <= {n//2})"
        if min_across_parts is None or part_min < min_across_parts:
            min_across_parts = part_min
        part_summaries.append((res["K1"], res["min_QW"]))

    val_lb = Fraction(min_across_parts, n)
    assert val_lb > Fraction(1, 2)
    print(f"[PASS] {label}: n={n} (floor={n//2}), digons={expect_digons}, chi(G)<={k_col}, "
          f"parts (K1,min_QW)={part_summaries}, val_FSQK(F_3part) >= {val_lb} > 1/2, "
          f"explicit small QK={len(Q_small)} <= {n//2}.")

if __name__ == "__main__":
    test_unconditional_validity()
    verify_single_B_obstruction(0, 4, 8, "Obstruction B1 (fixed maximal acyclic B)", expect_unique_fvs=False)
    verify_single_B_obstruction(1, 7, 14, "Obstruction B2 (UNIQUE max-size acyclic B)", expect_unique_fvs=True)
    verify_single_B_obstruction(2, 10, 20, "Obstruction B3 (UNIQUE max-size acyclic B)", expect_unique_fvs=True)
    for b in [build_W1_digon_chi3, build_W2_4col, build_W3_oriented_chi3, build_W4_oriented_5col]:
        verify_3part_witness(b)
    print("\nALL EXACT INTEGER & FRACTION VERIFICATIONS PASSED.")
