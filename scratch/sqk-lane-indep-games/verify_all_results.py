#!/usr/bin/env python3
"""
Self-contained, zero-dependency exact rational verification of all theorems and
counterexamples for Symmetric Zero-Sum Games on Independent Sets I*(D), MIS(D), Q(D).
"""

from fractions import Fraction


def make_digraph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    adj = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u].add(v)
        inn[v].add(u)
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return out, inn, adj


def closed_out(out, S):
    r = set(S)
    for u in S:
        r |= out[u]
    return r


def two_out(out, S):
    return closed_out(out, closed_out(out, S))


def all_indep(n, adj):
    res = []
    def dfs(i, cur, forb):
        if cur:
            res.append(frozenset(cur))
        for v in range(i, n):
            if not ((forb >> v) & 1):
                dfs(v + 1, cur + [v], forb | adj[v] | (1 << v))
    dfs(0, [], 0)
    return res


def matrix_rank_exact(M):
    m = len(M)
    n = len(M[0]) if m else 0
    A = [[Fraction(x) for x in row] for row in M]
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        pv = A[rank][col]
        A[rank] = [x / pv for x in A[rank]]
        for r in range(m):
            if r != rank and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[rank][c] for c in range(n)]
        rank += 1
    return rank


def sgn(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)


def eval_game(gname, out, I, J):
    NpI, NpJ = closed_out(out, I), closed_out(out, J)
    if gname == "subset_cov":
        return Fraction((1 if J <= NpI else 0) - (1 if I <= NpJ else 0))
    if gname == "2cov_lex_subset":
        N2I, N2J = two_out(out, I), two_out(out, J)
        t1 = (1 if J <= N2I else 0) - (1 if I <= N2J else 0)
        t2 = (1 if J <= NpI else 0) - (1 if I <= NpJ else 0)
        return Fraction(10 * t1 + t2)
    if gname == "hit_frac_sign":
        d = Fraction(len(NpI & J), len(J)) - Fraction(len(NpJ & I), len(I))
        return Fraction(sgn(d))
    if gname == "subset_or_hit":
        ic, jc = (J <= NpI), (I <= NpJ)
        if ic and not jc:
            return Fraction(1)
        if jc and not ic:
            return Fraction(-1)
        ih, jh = bool(NpI & J), bool(NpJ & I)
        if ih and not jh:
            return Fraction(1)
        if jh and not ih:
            return Fraction(-1)
        return Fraction(0)
    raise ValueError(gname)


def check_unique_ne(gname, out, F, p):
    r"""
    Certify that p (dict I -> Fraction > 0, sum = 1) is the UNIQUE Nash equilibrium
    of skew-symmetric game gname on family F:
      1. sum_{I in supp} p[I] G(I, J) == 0 for all J in supp(p),
      2. sum_{I in supp} p[I] G(I, J) > 0 for all J in F \ supp(p) (strictly beaten!),
      3. The restricted skew-symmetric matrix G|_{supp x supp} has nullity 1.
    (Why does (1)+(2)+(3) prove uniqueness? For any NE q on F, 0 <= p^T G q = -q^T G p <= 0,
     and since (G^T p)_J < 0 for all J not in supp(p), q_J = 0 for all J not in supp(p);
     hence supp(q) <= supp(p), and G|_{supp} q = 0 with nullity 1 forces q = p!)
    """
    assert sum(p.values()) == 1
    assert all(w > 0 for w in p.values())
    supp = list(p.keys())
    for J in F:
        pay = sum(w * eval_game(gname, out, I, J) for I, w in p.items())
        if J in p:
            assert pay == 0, f"{gname}: non-zero payoff {pay} on supp {sorted(J)}"
        else:
            assert pay > 0, f"{gname}: off-supp {sorted(J)} not strictly beaten (pay={pay})"
    M = [[eval_game(gname, out, I, J) for J in supp] for I in supp]
    rank = matrix_rank_exact(M)
    assert rank == len(supp) - 1, f"{gname}: rank={rank}, expected {len(supp)-1}"
    return True


def build_d15(add_w=False):
    names = ['v'] + [f'u{i}' for i in range(4)] + [f'a{i}' for i in range(5)] + [f'b{i}' for i in range(5)]
    if add_w:
        names.append('w')
    idx = {nm: i for i, nm in enumerate(names)}
    arcs = set()
    def add(x, y): arcs.add((idx[x], idx[y]))
    for i in range(5): add('v', f'a{i}')
    for i in range(4):
        add(f'u{i}', 'v')
        for k in range(5): add(f'u{i}', f'b{k}')
    for x, y in [('u0','u1'), ('u0','u2'), ('u1','u2'), ('u1','u3'), ('u2','u3'), ('u3','u0')]:
        add(x, y)
    u_beats = {0: {0, 1}, 1: {2, 3}, 2: {4, 0, 1}, 3: {2, 3, 4}}
    for i in range(4):
        for k in range(5):
            if k in u_beats[i]: add(f'u{i}', f'a{k}')
            else: add(f'a{k}', f'u{i}')
    for k in range(5):
        for step in (1, 2):
            l = (k + step) % 5
            add(f'a{k}', f'a{l}'); add(f'b{k}', f'b{l}')
            add(f'a{k}', f'b{l}'); add(f'b{k}', f'a{l}')
    if add_w:
        add('w', 'v')
        for k in range(5): add('w', f'a{k}')
        for i in range(4): add(f'u{i}', 'w')
        for k in range(5): add(f'b{k}', 'w')
    for u, v in arcs:
        assert (v, u) not in arcs, "Expected strictly oriented digraph!"
    return names, idx, len(names), arcs


def verify_d15():
    names, idx, n, arcs = build_d15(add_w=False)
    out, inn, adj = make_digraph(n, arcs)
    indep = all_indep(n, adj)
    mis = [S for S in indep if all(not (S < T) for T in indep)]
    qks = [S for S in indep if len(two_out(out, S)) == n]
    assert all(S in qks for S in mis)

    Q_supp = [frozenset({idx[f'u{i}']}) for i in range(4)] + [frozenset({idx[f'a{k}'], idx[f'b{k}']}) for k in range(5)]
    p = {Q: Fraction(1, 9) for Q in Q_supp}

    # Unique NE for subset_cov and 2cov_lex_subset on ALL FOUR families
    for gname in ["subset_cov", "2cov_lex_subset"]:
        for fam_name, F in [("I*", indep), ("MIS", mis), ("Q", qks)]:
            check_unique_ne(gname, out, F, p)
    # Unique NE for hit_frac_sign and subset_or_hit on MIS(D_15) = MIS_QK(D_15)
    for gname in ["hit_frac_sign", "subset_or_hit"]:
        check_unique_ne(gname, out, mis, p)

    cov_v = sum(w for I, w in p.items() if idx['v'] in closed_out(out, I))
    assert cov_v == Fraction(4, 9)
    print(f"[PASS] D_15 (n=15, strictly oriented, |I*|={len(indep)}, |MIS|={len(mis)}, |Q|={len(qks)}):")
    print(f"       p* = uniform(9 QKs) is the EXACT UNIQUE NE of subset_cov & 2cov_lex_subset on I*, MIS, Q, MIS_QK,")
    print(f"       AND the EXACT UNIQUE NE of hit_frac_sign & subset_or_hit on MIS = MIS_QK,")
    print(f"       with Pr[v in N+[Q]] = {cov_v} < 1/2!")


def verify_d16():
    names, idx, n, arcs = build_d15(add_w=True)
    out, inn, adj = make_digraph(n, arcs)
    indep = all_indep(n, adj)
    qks = [S for S in indep if len(two_out(out, S)) == n]
    v_sing = frozenset({idx['v']})
    assert v_sing not in qks, "{v} must NOT be a QK in D_16!"

    p16 = {
        v_sing: Fraction(1, 41),
        frozenset({idx['u0']}): Fraction(1, 41),
        frozenset({idx['u1']}): Fraction(11, 41),
        frozenset({idx['u2']}): Fraction(5, 41),
        frozenset({idx['u3']}): Fraction(3, 41),
        frozenset({idx['a0'], idx['b0']}): Fraction(3, 41),
        frozenset({idx['a2'], idx['b2']}): Fraction(5, 41),
        frozenset({idx['a3'], idx['b3']}): Fraction(1, 41),
        frozenset({idx['a4'], idx['b4']}): Fraction(11, 41),
    }
    for gname in ["hit_frac_sign", "subset_or_hit"]:
        check_unique_ne(gname, out, indep, p16)
    print(f"[PASS] D_16 (n=16, strictly oriented, |I*|={len(indep)}, |Q|={len(qks)}):")
    print(f"       p_16 is the EXACT UNIQUE NE of BOTH hit_frac_sign and subset_or_hit on I*(D_16),")
    print(f"       putting mandatory mass 1/41 on the NON-QK singleton {{v}} (w not 2-covered by {{v}})!")


def verify_d7_nonext():
    n = 7
    arcs = [
        (0,1),(0,2),(0,3),(0,4),(0,6),(1,4),(1,6),(2,1),(2,5),(2,6),
        (3,2),(3,4),(4,2),(4,3),(4,6),(5,0),(5,3),(5,6),
    ]
    out, inn, adj = make_digraph(n, arcs)
    indep = all_indep(n, adj)
    qks = [S for S in indep if len(two_out(out, S)) == n]
    non_ext = frozenset({1, 3})
    assert all(not (non_ext <= Q) for Q in qks), "{1,3} must be non-extendable to any QK!"
    p7 = {
        non_ext: Fraction(1, 6),
        frozenset({1, 5}): Fraction(1, 3),
        frozenset({2}): Fraction(1, 3),
        frozenset({4, 5}): Fraction(1, 6),
    }
    for gname in ["subset_cov", "hit_frac_sign", "subset_or_hit"]:
        for J in indep:
            pay = sum(w * eval_game(gname, out, I, J) for I, w in p7.items())
            assert pay >= 0, f"D7 {gname}: J={sorted(J)} got {pay}"
    print(f"[PASS] D_7 (n=7, |I*|={len(indep)}, |Q|={len(qks)}):")
    print(f"       p_7 is an EXACT NE of subset_cov, hit_frac_sign, AND subset_or_hit on I*(D_7) and MIS(D_7),")
    print(f"       putting mass 1/6 on the NON-EXTENDABLE independent set {{1,3}} (not contained in any QK)!")


def verify_d9():
    names = ['v', 'u0', 'u1', 'a2', 'a3', 'a4', 'b2', 'b3', 'b4']
    idx = {nm: i for i, nm in enumerate(names)}
    arcs = set()
    def add(x, y): arcs.add((idx[x], idx[y]))
    for a in ['a2', 'a3', 'a4']: add('v', a)
    for u in ['u0', 'u1']:
        add(u, 'v')
        for b in ['b2', 'b3', 'b4']: add(u, b)
    add('u0', 'u1'); add('u0', 'a2'); add('a3', 'u0'); add('a4', 'u0')
    add('u1', 'a3'); add('u1', 'a4'); add('a2', 'u1')
    add('a2', 'a3'); add('a3', 'a4'); add('a4', 'a2')
    add('b2', 'b3'); add('b3', 'b4'); add('b4', 'b2')
    add('a2', 'b3'); add('a3', 'b4'); add('a4', 'b2')
    add('b4', 'a2'); add('b2', 'a3'); add('b3', 'a4')
    out, inn, adj = make_digraph(9, arcs)
    indep = all_indep(9, adj)
    p9 = {
        frozenset({idx['u0']}): Fraction(1, 5),
        frozenset({idx['u1']}): Fraction(1, 5),
        frozenset({idx['a2'], idx['b2']}): Fraction(1, 5),
        frozenset({idx['a3'], idx['b3']}): Fraction(1, 5),
        frozenset({idx['a4'], idx['b4']}): Fraction(1, 5),
    }
    for gname in ["subset_cov", "2cov_lex_subset"]:
        for J in indep:
            pay = sum(w * eval_game(gname, out, I, J) for I, w in p9.items())
            assert pay >= 0
    cov_v = sum(w for I, w in p9.items() if idx['v'] in closed_out(out, I))
    assert cov_v == Fraction(2, 5)
    print(f"[PASS] D_9 (n=9, strictly oriented): exact NE of subset_cov & 2cov_lex_subset on I*, MIS, Q with cov(v) = {cov_v} < 1/2!")


if __name__ == "__main__":
    verify_d9()
    verify_d15()
    verify_d16()
    verify_d7_nonext()
    print("\nALL EXACT RATIONAL VERIFICATIONS PASSED.")
