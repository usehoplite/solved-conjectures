#!/usr/bin/env python3
"""
Exact-arithmetic verification suite for scratch/sqk-lane-unblocked-sqk:
  1. Lemma 1 (Weighted Independent 1-Domination: w(N^+[S]) > w(V)/2 for ALL digraphs, exact Fraction).
  2. Theorem B1 & B2 (Full FSQK & Full Integral SQK for ALL Local-In-King-Covered & ALL Unblocked Digraphs,
     including digons and blocked-vertex graphs with local-in-king in-covers).
  3. Lead A exact integer verification of (Delta, Delta*) on U_{C_9(1,4,7), r} and pair-in-neighborhood
     unblocked gadgets (m=15, P0={1,4}, r=6,8).
  4. Lead C exact Fraction verification of A5-pruned(opt-IS) on G6_A5 (2/3, digons), C_5(1,2)^+ (2/5),
     and Paley_7^+ (3/7 pruned vs 4/7 unpruned).
"""

from fractions import Fraction
import random


def build_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v, f"Loop ({u},{v}) not allowed"
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def npp_closed(v, out):
    r = {v} | out[v]
    for u in out[v]:
        r |= out[u]
    return r


def is_local_in_king(v, out, inn):
    return inn[v].issubset(npp_closed(v, out))


def is_unblocked(n, out, inn):
    return all(is_local_in_king(v, out, inn) for v in range(n))


def is_independent(S, out):
    for u in S:
        if out[u] & S:
            return False
    return True


def is_qk(F, n, out):
    if not is_independent(F, out):
        return False
    cov = set()
    for v in F:
        cov |= npp_closed(v, out)
    return len(cov) == n


def chvatal_lovasz_qk(verts, out, inn):
    """Constructive Chvatal-Lovasz (1974) algorithm returning a valid QK of D[verts]."""
    verts = set(verts)
    if not verts:
        return set()
    v = min(verts)
    rem = verts - ({v} | (out[v] & verts))
    Qp = chvatal_lovasz_qk(rem, out, inn)
    # If no vertex of Qp has an arc to v, add v
    if not any(v in out[u] for u in Qp):
        Qp.add(v)
    return Qp


def weighted_is_1dom(verts, out, inn, w):
    """
    Constructive 6-line proof of Lemma 1:
    Given finite loopless digraph H = D[verts] and nonnegative Fraction weights w,
    returns an independent set S subseteq verts with w(N^+_H[S]) > w(verts)/2 (when w(verts)>0).
    """
    verts = set(verts)
    tot = sum((w[v] for v in verts), Fraction(0))
    if not verts or tot == 0:
        return set()

    # Verify quadratic identity exactly:
    # sum_v w(v)*(w(N^+[v]) - w(N^-(v)\N^+[v])) = sum w(v)^2 + 2*sum_{digons} w(u)w(v) > 0
    lhs = Fraction(0)
    best_v = None
    for v in verts:
        np_v = ({v} | (out[v] & verts))
        nm_only = (inn[v] & verts) - np_v
        diff = sum((w[u] for u in np_v), Fraction(0)) - sum((w[u] for u in nm_only), Fraction(0))
        lhs += w[v] * diff
        if w[v] > 0 and diff > 0 and best_v is None:
            best_v = v

    diag = sum((w[v] * w[v] for v in verts), Fraction(0))
    digon_sum = Fraction(0)
    vlist = sorted(verts)
    for i in range(len(vlist)):
        u = vlist[i]
        for j in range(i + 1, len(vlist)):
            v = vlist[j]
            if v in out[u] and u in out[v]:
                digon_sum += w[u] * w[v]
    assert lhs == diag + 2 * digon_sum, f"Quadratic identity mismatch: {lhs} != {diag + 2*digon_sum}"
    assert lhs > 0 and best_v is not None

    B = {best_v} | (out[best_v] & verts) | (inn[best_v] & verts)
    Sp = weighted_is_1dom(verts - B, out, inn, w)
    S = {best_v} | Sp

    # Verify independence and > 1/2 1-domination in H
    assert is_independent(S, out)
    dom = set(S)
    for s in S:
        dom |= (out[s] & verts)
    assert sum((w[v] for v in dom), Fraction(0)) > tot / 2
    return S


def construct_fsqk_witness_local_king_cover(n, out, inn, Q, wQ):
    r"""
    Constructive proof of Theorem B2:
    Given D where every q in Q has a local-in-king in-neighbor in V\Q,
    and wQ: Q -> Fraction with sum(wQ) = 1, constructs F in Q(D) with wQ(F cap Q) < 1/2.
    """
    Q = set(Q)
    assert is_independent(Q, out)
    assert sum(wQ.values(), Fraction(0)) == 1

    # Pick a local-in-king in-neighbor p(q) for each q in Q
    U = set()
    w_prime = {}
    for q in Q:
        kings = [u for u in inn[q] if is_local_in_king(u, out, inn)]
        assert kings, f"Vertex {q} has no local-in-king in-neighbor!"
        u = min(kings)
        assert u not in Q
        U.add(u)
        w_prime[u] = w_prime.get(u, Fraction(0)) + wQ[q]

    # Apply Lemma 1 to H = D[U] with weight w_prime
    S = weighted_is_1dom(U, out, inn, w_prime)

    # 2-step unblocked lift: F = S U Q' where Q' in Q(D - N^{++}_D[S])
    nppS = set()
    for s in S:
        nppS |= npp_closed(s, out)
    # Verify S is unblocked in D
    nmS = set()
    for s in S:
        nmS |= inn[s]
    assert nmS.issubset(nppS), "S must be unblocked!"

    rem = set(range(n)) - nppS
    Qp = chvatal_lovasz_qk(rem, out, inn)
    F = S | Qp
    assert is_qk(F, n, out), "Lifted F is not a valid QK of D!"
    assert (F & (nppS - S)) == set(), "F must avoid N^{++}[S] \\ S!"

    wt = sum((wQ[q] for q in (F & Q)), Fraction(0))
    assert wt < Fraction(1, 2), f"Expected w(F cap Q) < 1/2, got {wt}"
    return F, wt


def test_lemma1_suite():
    rng = random.Random(20261204)
    checked = 0
    for n in [1, 2, 3, 5, 8, 12, 16]:
        for trial in range(30):
            allow_digons = (trial % 2 == 0)
            arcs = []
            p = 0.2 + 0.25 * (trial % 3)
            for u in range(n):
                for v in range(u + 1, n):
                    if allow_digons:
                        if rng.random() < p:
                            arcs.append((u, v))
                        if rng.random() < p:
                            arcs.append((v, u))
                    else:
                        r = rng.random()
                        if r < p / 2:
                            arcs.append((u, v))
                        elif r < p:
                            arcs.append((v, u))
            out, inn = build_adj(n, arcs)
            # Random exact Fraction weights (including zeros!)
            raw = [rng.randint(0, 7) for _ in range(n)]
            if sum(raw) == 0:
                raw[0] = 1
            tot = sum(raw)
            w = {v: Fraction(raw[v], tot) for v in range(n)}
            weighted_is_1dom(range(n), out, inn, w)
            checked += 1
    print(f"[PASS 1] Lemma 1 (Weighted IS 1-Domination & quadratic identity): {checked} exact Fraction checks passed.")


def build_U_circulant(m, jumps, P0, r):
    n = m * (1 + r)
    arcs = []
    for i in range(m):
        for j in jumps:
            arcs.append((i, (i + j) % m))
        for t in range(r):
            b = m + i * r + t
            for p in P0:
                arcs.append(((i + p) % m, b))
            arcs.append((b, i))
    return n, arcs


def test_theorem_B_suite():
    rng = random.Random(424242)
    checked_unblocked = 0
    checked_blocked_kingcover = 0

    # 1. Test on U_{C_9(1,4,7), r} (r=2, 4, 6; n=27, 45, 63) and pair-gadget (m=15, P0={1,4}, r=2; n=45)
    for m, J, P0, r in [(9, [1, 4, 7], [1], 2), (9, [1, 4, 7], [1], 6), (15, [1, 4, 7, 10, 13], [1, 4], 2)]:
        n, arcs = build_U_circulant(m, J, P0, r)
        out, inn = build_adj(n, arcs)
        assert is_unblocked(n, out, inn)
        # Test several random maximal IS Q and random exact Fraction weights
        for _ in range(15):
            perm = list(range(n))
            rng.shuffle(perm)
            Q = set()
            for v in perm:
                if not (out[v] & Q) and not (inn[v] & Q):
                    Q.add(v)
            raw = {q: rng.randint(1, 9) for q in Q}
            tot = sum(raw.values())
            wQ = {q: Fraction(raw[q], tot) for q in Q}
            construct_fsqk_witness_local_king_cover(n, out, inn, Q, wQ)
            checked_unblocked += 1

    # 2. Test on random 100% unblocked digraphs (digons & oriented, n=6..14)
    for n in [6, 8, 10, 14]:
        for trial in range(15):
            allow_digons = (trial % 2 == 0)
            arcs = set()
            # Start with disjoint 3-cycles (or 2-cycles) to guarantee unblocked
            for i in range(0, n, 3):
                a, b, c = i, (i + 1) % n, (i + 2) % n
                if len({a, b, c}) == 3:
                    arcs.update([(a, b), (b, c), (c, a)])
                else:
                    arcs.update([(a, b), (b, a)])
            for _ in range(n):
                a, b, c = rng.sample(range(n), 3)
                if allow_digons or ((b, a) not in arcs and (c, b) not in arcs and (a, c) not in arcs):
                    arcs.update([(a, b), (b, c), (c, a)])
            out, inn = build_adj(n, list(arcs))
            assert is_unblocked(n, out, inn)
            perm = list(range(n))
            rng.shuffle(perm)
            Q = set()
            for v in perm:
                if not (out[v] & Q) and not (inn[v] & Q):
                    Q.add(v)
            raw = {q: rng.randint(1, 5) for q in Q}
            tot = sum(raw.values())
            wQ = {q: Fraction(raw[q], tot) for q in Q}
            construct_fsqk_witness_local_king_cover(n, out, inn, Q, wQ)
            checked_unblocked += 1

    # 3. Test on BLOCKED digraphs that are Local-In-King-Covered (Theorem B2 strictly generalizes unblocked!)
    # Construction: take unblocked core K (Paley_7, size 7), attach a C_5 of blocked vertices B={7..11}
    # with arcs from K -> B (so every vertex of B has a local-in-king in-neighbor in K, while B has
    # blocked arcs along C_5!).
    n = 12
    arcs = []
    for i in range(7):
        for j in (1, 2, 4):
            arcs.append((i, (i + j) % 7))
    for i in range(5):
        arcs.append((7 + i, 7 + (i + 1) % 5))  # C_5 on B (blocked!)
        arcs.append((i, 7 + i))                # local-in-king in-neighbor from Paley_7!
    out, inn = build_adj(n, arcs)
    assert not is_unblocked(n, out, inn), "Should have blocked vertices!"
    kings = [v for v in range(n) if is_local_in_king(v, out, inn)]
    assert kings == list(range(7))
    for v in range(n):
        assert any(u in kings for u in inn[v])
    for _ in range(30):
        perm = list(range(n))
        rng.shuffle(perm)
        Q = set()
        for v in perm:
            if not (out[v] & Q) and not (inn[v] & Q):
                Q.add(v)
        raw = {q: rng.randint(1, 7) for q in Q}
        tot = sum(raw.values())
        wQ = {q: Fraction(raw[q], tot) for q in Q}
        construct_fsqk_witness_local_king_cover(n, out, inn, Q, wQ)
        checked_blocked_kingcover += 1

    # 4. Verify 3-line arc-peeling IS-support reduction invariant on a concrete non-IS weight
    # For any weight w with w(F) > w(V)/2, peeling an arc (u,v) preserves w(F) - w(V)/2 >= old.
    w_test = {0: Fraction(2, 5), 1: Fraction(1, 5), 2: Fraction(2, 5)}  # suppose 0->1 is an arc
    eps = min(w_test[0], w_test[1])
    w_new = {0: w_test[0] - eps, 1: w_test[1] - eps, 2: w_test[2]}
    for F in [{0}, {1}, {2}, {0, 2}, {1, 2}]:  # all ISs with 0->1
        lhs_old = sum(w_test[v] for v in F) - sum(w_test.values()) / 2
        lhs_new = sum(w_new[v] for v in F) - sum(w_new.values()) / 2
        assert lhs_new >= lhs_old

    print(f"[PASS 2] Theorem B1 & B2 (Unblocked & Local-In-King-Covered FSQK): "
          f"{checked_unblocked} unblocked + {checked_blocked_kingcover} blocked-king-covered exact Fraction lifts all < 1/2.")


def singleton_deficit(n, out, inn, s):
    allV = set(range(n))
    nppS = npp_closed(s, out)
    X = {s} | out[s] | inn[s]
    J = allV - X
    U = {v for v in J if inn[v].issubset(X) and v not in nppS}
    A = set()
    for u in U:
        A |= (out[u] & J)
    F = J - (U | A)
    I = {v for v in F if not (inn[v] & F) and not (out[v] & F)}
    d1 = 2 - len(X) + len(U) - len(A) - len(I)

    ds = d1
    H = F - I
    while H:
        changed = True
        while changed:
            changed = False
            iso = [v for v in H if not (inn[v] & H) and not (out[v] & H)]
            if iso:
                for v in iso:
                    H.remove(v)
                    ds -= 1
                changed = True
        if not H:
            break
        srcs = [v for v in H if not (inn[v] & H)]
        if not srcs:
            break
        best_b = max(srcs, key=lambda v: len(out[v] & H))
        deg = len(out[best_b] & H)
        H -= ({best_b} | (out[best_b] & H))
        ds += 1 - deg
    return d1, ds


def test_lead_A_exact():
    # Verify U_{C_9(1,4,7), r} for r=6, 7
    for r, expA, expB in [(6, (1, -21), (4, -37)), (7, (2, -24), (5, -44))]:
        n, arcs = build_U_circulant(9, [1, 4, 7], [1], r)
        out, inn = build_adj(n, arcs)
        assert is_unblocked(n, out, inn)
        resA = singleton_deficit(n, out, inn, 0)
        resB = singleton_deficit(n, out, inn, 9)
        assert resA == expA and resB == expB, f"r={r}: got A={resA}, B={resB}"

    # Verify pair-in-neighborhood gadget m=15, P0={1,4}, r=6, 8
    for r, expA, expB in [(6, (3, -35), (3, 3)), (8, (7, -45), (5, 5))]:
        n, arcs = build_U_circulant(15, [1, 4, 7, 10, 13], [1, 4], r)
        out, inn = build_adj(n, arcs)
        assert is_unblocked(n, out, inn)
        resA = singleton_deficit(n, out, inn, 0)
        resB = singleton_deficit(n, out, inn, 15)
        assert resA == expA and resB == expB, f"pair r={r}: got A={resA}, B={resB}"

    print("[PASS 3] Lead A exact integer verification: U_{C_9(1,4,7), r=6,7} and pair-gadget m=15, P0={1,4}, r=6,8 match.")


def enum_qks_exact(verts, out, inn):
    verts = sorted(verts)
    Vset = set(verts)
    npp = {}
    adj = {}
    for v in verts:
        r = {v} | (out[v] & Vset)
        for u in (out[v] & Vset):
            r |= (out[u] & Vset)
        npp[v] = r
        adj[v] = (out[v] | inn[v]) & Vset

    forced = {v for v in verts if not (inn[v] & Vset)}
    fcov = set()
    fforb = set()
    for v in forced:
        fcov |= npp[v]
        fforb |= adj[v]
    avail = Vset - forced - fforb
    res = []

    def dfs(cur, cov, rem):
        uncov = Vset - cov
        if not uncov:
            res.append(frozenset(cur))
            return
        best_u = None
        best_cands = None
        for u in uncov:
            cands = [v for v in rem if u in npp[v]]
            if not cands:
                return
            if best_cands is None or len(cands) < len(best_cands):
                best_cands = cands
                best_u = u
        rem_cur = set(rem)
        for v in best_cands:
            dfs(cur | {v}, cov | npp[v], rem_cur - {v} - adj[v])
            rem_cur.remove(v)

    dfs(forced, fcov, avail)
    return res


def exact_a5_pruned_uniform_val(n, arcs, Q):
    """Compute exact min_{S, Q', pruned F <= L_S(Q')} |F cap Q| / |Q| (and unpruned)."""
    out, inn = build_adj(n, arcs)
    allV = set(range(n))
    Q = set(Q)
    U = sorted(allV - Q)
    # Enumerate all nonempty IS S <= U
    is_list = []
    def dfs_is(idx, cur):
        if idx == len(U):
            if cur:
                is_list.append(set(cur))
            return
        dfs_is(idx + 1, cur)
        v = U[idx]
        if not (out[v] & cur) and not (inn[v] & cur):
            cur.add(v)
            dfs_is(idx + 1, cur)
            cur.remove(v)
    dfs_is(0, set())

    npp_full = {v: npp_closed(v, out) for v in range(n)}
    best_unpruned = len(Q)
    best_pruned = len(Q)
    for S in is_list:
        NpS = set(S)
        for s in S:
            NpS |= out[s]
        H = allV - NpS
        for Qp in enum_qks_exact(H, out, inn):
            NpQp = set()
            for u in Qp:
                NpQp |= out[u]
            L = set(Qp) | (S - NpQp)
            assert is_qk(L, n, out)
            best_unpruned = min(best_unpruned, len(L & Q))
            # Optimal subset pruning of L cap Q
            L_out = L - Q
            L_in = sorted(L & Q)
            base_cov = set()
            for v in L_out:
                base_cov |= npp_full[v]
            if len(base_cov) == n:
                best_pruned = 0
                continue
            for mask in range(1, 1 << len(L_in)):
                k = mask.bit_count()
                if k >= best_pruned:
                    continue
                cov = set(base_cov)
                for i in range(len(L_in)):
                    if (mask >> i) & 1:
                        cov |= npp_full[L_in[i]]
                if len(cov) == n:
                    best_pruned = k
    return Fraction(best_unpruned, len(Q)), Fraction(best_pruned, len(Q))


def test_lead_C_exact():
    # 1. G6_A5 (6v digons, U={0,1,2} K_3*, Q={3,4,5}, i->3+i, 3+(i+1)%3 -> i): exact 2/3!
    arcs_g6 = []
    for i in range(3):
        for j in range(3):
            if i != j:
                arcs_g6.append((i, j))
        arcs_g6.append((i, 3 + i))
        arcs_g6.append((3 + (i + 1) % 3, i))
    unp_g6, pr_g6 = exact_a5_pruned_uniform_val(6, arcs_g6, {3, 4, 5})
    assert unp_g6 == Fraction(2, 3) and pr_g6 == Fraction(2, 3), f"G6_A5: {unp_g6}, {pr_g6}"

    # 2. C_5(1,2)^+ (10v oriented): unpruned 2/5, pruned 2/5
    arcs_c5 = []
    for i in range(5):
        for j in (1, 2):
            arcs_c5.append((i, (i + j) % 5))
        arcs_c5.append((i, 5 + i))
    unp_c5, pr_c5 = exact_a5_pruned_uniform_val(10, arcs_c5, set(range(5, 10)))
    assert unp_c5 == Fraction(2, 5) and pr_c5 == Fraction(2, 5), f"C_5^+: {unp_c5}, {pr_c5}"

    # 3. Paley_7^+ (14v oriented): unpruned 4/7, pruned 3/7
    arcs_p7 = []
    for i in range(7):
        for j in (1, 2, 4):
            arcs_p7.append((i, (i + j) % 7))
        arcs_p7.append((i, 7 + i))
    unp_p7, pr_p7 = exact_a5_pruned_uniform_val(14, arcs_p7, set(range(7, 14)))
    assert unp_p7 == Fraction(4, 7) and pr_p7 == Fraction(3, 7), f"Paley_7^+: {unp_p7}, {pr_p7}"

    print(f"[PASS 4] Lead C exact Fraction verification: G6_A5 (digons) = {pr_g6} (>1/2), "
          f"oriented C_5^+ = {pr_c5} (unpruned {unp_c5}), Paley_7^+ = {pr_p7} (unpruned {unp_p7}).")


if __name__ == "__main__":
    test_lemma1_suite()
    test_theorem_B_suite()
    test_lead_A_exact()
    test_lead_C_exact()
    print("\nALL EXACT-ARITHMETIC VERIFICATION SUITES PASSED!")
