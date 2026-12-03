#!/usr/bin/env python3
"""
Exact, self-contained verification of the refutation of the
Weighted Banks Set Half-Coverage Conjecture (and Conjecture Q_maxAcyc / Q_maxKP)
via the 36-vertex Brandt-Grundbacher tournament T_36 (arXiv:2308.01881v3),
plus an unweighted 45-vertex blow-up T_45 refuting even uniform-weight Banks half-coverage.

Zero external dependencies (Python standard library only, exact Fraction arithmetic).
"""

from fractions import Fraction


def build_brandt_grundbacher_36():
    """
    Construct T_36 from Brandt & Grundbacher (arXiv:2308.01881v3, Section 3).
    Vertices: (i, j, k) with i in {0,1,2,3}, j,k in {1,2,3} (cyclic mod 3).
    Central vertices: Delta^0 = {(0, j, k)}.
    Outer vertices: Delta^1 U Delta^2 U Delta^3.
    """
    verts = [(i, j, k) for i in range(4) for j in (1, 2, 3) for k in (1, 2, 3)]
    idx = {v: r for r, v in enumerate(verts)}
    n = len(verts)
    assert n == 36

    def cyc_next(x):
        return (x % 3) + 1

    def cyc_prev(x):
        return ((x - 2) % 3) + 1

    adj = [0] * n  # bitmask of out-neighbors

    def add_arc(u, v):
        iu, iv = idx[u], idx[v]
        assert iu != iv
        adj[iu] |= (1 << iv)

    # Rule 1: Within each small triangle: (i, j, k) -> (i, j, k+1)
    for i in range(4):
        for j in (1, 2, 3):
            for k in (1, 2, 3):
                add_arc((i, j, k), (i, j, cyc_next(k)))

    # Rule 2: Between rows within each layer: (i, j, *) -> (i, j+1, *)
    for i in range(4):
        for j in (1, 2, 3):
            for k1 in (1, 2, 3):
                for k2 in (1, 2, 3):
                    add_arc((i, j, k1), (i, cyc_next(j), k2))

    # Rule 3: Central row to corresponding outer layer: (0, j, *) -> (j, *, *)
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for l in (1, 2, 3):
                for r in (1, 2, 3):
                    add_arc((0, j, k), (j, l, r))

    # Rule 4: Central to preceding outer layer: (0, j, k) -> (j-1, l, *) iff k == l
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for l in (1, 2, 3):
                for r in (1, 2, 3):
                    if k == l:
                        add_arc((0, j, k), (cyc_prev(j), l, r))
                    else:
                        add_arc((cyc_prev(j), l, r), (0, j, k))

    # Rule 5: Central to following outer layer: (0, j, k) -> (j+1, *, l) iff k == l
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for r in (1, 2, 3):
                for l in (1, 2, 3):
                    if k == l:
                        add_arc((0, j, k), (cyc_next(j), r, l))
                    else:
                        add_arc((cyc_next(j), r, l), (0, j, k))

    # Rule 6: Between adjacent outer layers: (j, k, *) -> (j-1, *, l) iff k == l - 1
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for r1 in (1, 2, 3):
                for r2 in (1, 2, 3):
                    for l in (1, 2, 3):
                        if k == cyc_prev(l):
                            add_arc((j, k, r1), (cyc_prev(j), r2, l))
                        else:
                            add_arc((cyc_prev(j), r2, l), (j, k, r1))

    # Verify it is a valid tournament (antisymmetric, complete, loopless)
    for u in range(n):
        assert not ((adj[u] >> u) & 1), f"Self-loop at {verts[u]}"
        for v in range(u + 1, n):
            uv = (adj[u] >> v) & 1
            vu = (adj[v] >> u) & 1
            assert uv + vu == 1, f"Non-tournament pair {verts[u]}, {verts[v]}: uv={uv}, vu={vu}"

    return verts, adj


def is_banks_winner(v, n, adj):
    """
    Exact check whether v in Banks(T):
    v is the unique source of some inclusion-maximal transitive subtournament S of T
    iff there exists a transitive subtournament S' subseteq N^+(v) that dominates N^-(v)
    (i.e. every u in N^-(v) has an in-neighbor in S', so no u in N^-(v) beats all of {v} U S').
    """
    full = (1 << n) - 1
    out_v = adj[v]
    in_v = full ^ out_v ^ (1 << v)

    def dfs(cand, uncov):
        if uncov == 0:
            return []
        if cand == 0:
            return None
        # Pruning: union of adj[c] for c in cand must cover uncov
        reach = 0
        m = cand
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            reach |= adj[u]
            m ^= lsb
        if (uncov & ~reach) != 0:
            return None

        cands = []
        mc = cand
        while mc:
            lc = mc & -mc
            c = lc.bit_length() - 1
            cands.append((bin(adj[c] & uncov).count("1"), c))
            mc ^= lc
        cands.sort(reverse=True)

        for _, c in cands:
            res = dfs(cand & adj[c], uncov & ~adj[c])
            if res is not None:
                return [c] + res
        return None

    res = dfs(out_v, in_v)
    if res is not None:
        S = [v] + res
        for i in range(len(S)):
            for j in range(i + 1, len(S)):
                assert (adj[S[i]] >> S[j]) & 1, "Witness not transitive!"
        dom = 0
        for u in S:
            dom |= (1 << u) | adj[u]
        assert dom == full, "Witness does not dominate V!"
        return True, S
    return False, None


def verify_t36():
    verts, adj = build_brandt_grundbacher_36()
    n = len(verts)
    central = [r for r, v in enumerate(verts) if v[0] == 0]
    outer = [r for r, v in enumerate(verts) if v[0] != 0]
    assert len(central) == 9 and len(outer) == 27

    banks = []
    non_banks = []
    for v in range(n):
        ok, wit = is_banks_winner(v, n, adj)
        if ok:
            banks.append(v)
        else:
            non_banks.append(v)

    print(f"T_36: |V| = {n}, |Banks(T_36)| = {len(banks)}, |V \\ Banks(T_36)| = {len(non_banks)}")
    assert non_banks == central, f"Expected non_banks == central, got {[verts[u] for u in non_banks]}"
    assert banks == outer
    print("[PASS] Exact exhaustive check: Banks(T_36) = Outer_27, and Central_9 is completely disjoint from Banks(T_36).")

    central_mask = sum(1 << u for u in central)
    outer_mask = sum(1 << u for u in outer)
    outer_central_beats = [bin(adj[u] & central_mask).count("1") for u in outer]
    outer_outer_beats = [bin(adj[u] & outer_mask).count("1") for u in outer]
    central_central_beats = [bin(adj[u] & central_mask).count("1") for u in central]

    print(f"  Outer -> Central out-degrees: min={min(outer_central_beats)}, max={max(outer_central_beats)}")
    print(f"  Outer -> Outer   out-degrees: min={min(outer_outer_beats)}, max={max(outer_outer_beats)}")
    print(f"  Central -> Central out-degrees: min={min(central_central_beats)}, max={max(central_central_beats)}")

    # Weighted counterexample: f = (1/9) on Central_9, 0 on Outer_27
    f = [Fraction(1, 9) if verts[u][0] == 0 else Fraction(0) for u in range(n)]
    assert sum(f) == 1
    max_banks_cov = max(
        f[v] + sum(f[u] for u in range(n) if (adj[v] >> u) & 1)
        for v in banks
    )
    print(f"  With f = (1/9) * 1_{{Central_9}}: max_{{v in Banks(T_36)}} f(N^+[v]) = {max_banks_cov} (< 1/2!)")
    assert max_banks_cov == Fraction(4, 9)
    assert max_banks_cov < Fraction(1, 2)

    # Exact game value via dual certificate p = (1/27) * 1_{Outer_27}
    p = [Fraction(1, 27) if verts[u][0] != 0 else Fraction(0) for u in range(n)]
    assert sum(p) == 1
    min_cov_p = min(
        p[w] + sum(p[v] for v in banks if (adj[v] >> w) & 1)
        for w in range(n)
    )
    print(f"  Dual lower bound via uniform p on Banks(T_36): min_w p(N^-[w]) = {min_cov_p}")
    assert min_cov_p == Fraction(4, 9)
    print(f"[PASS] EXACT game value: val_LQK(Banks(T_36)) = val(Q_maxAcyc(T_36)) = {min_cov_p} = 4/9 < 1/2!")

    return verts, adj, central, outer


def verify_unweighted_t45(verts36, adj36, central, outer):
    """
    Blow up each of the 9 central vertices of T_36 into a 2-vertex transitive tournament (1 edge),
    leaving all 27 outer vertices as singletons. Total vertices: 9*2 + 27 = 45.
    """
    n45 = 27 + 18
    adj45 = [0] * n45
    origin = []
    for u in outer:
        origin.append((u, 0))
    for u in central:
        origin.append((u, 0))
        origin.append((u, 1))
    assert len(origin) == n45

    for a in range(n45):
        ua, ca = origin[a]
        for b in range(n45):
            if a == b:
                continue
            ub, cb = origin[b]
            if ua != ub:
                if (adj36[ua] >> ub) & 1:
                    adj45[a] |= (1 << b)
            else:
                if ca < cb:
                    adj45[a] |= (1 << b)

    for a in range(n45):
        assert not ((adj45[a] >> a) & 1)
        for b in range(a + 1, n45):
            assert ((adj45[a] >> b) & 1) + ((adj45[b] >> a) & 1) == 1

    banks45 = []
    for a in range(n45):
        ok, _ = is_banks_winner(a, n45, adj45)
        if ok:
            banks45.append(a)

    assert banks45 == list(range(27)), f"Expected Banks(T_45) = 0..26, got {banks45}"
    max_closed_out = max(1 + bin(adj45[v]).count("1") for v in banks45)
    min_closed_out = min(1 + bin(adj45[v]).count("1") for v in banks45)
    print(f"\nUnweighted T_45 (central 9 blown up x2): |V| = {n45}, |Banks(T_45)| = {len(banks45)}")
    print(f"  For EVERY v in Banks(T_45): |N^+[v]| in [{min_closed_out}, {max_closed_out}], whereas n/2 = {Fraction(n45, 2)} = 22.5!")
    assert max_closed_out == 22
    assert Fraction(max_closed_out, n45) == Fraction(22, 45) < Fraction(1, 2)
    print("[PASS] UNWEIGHTED counterexample T_45 verified: every Banks winner has |N^+[v]| = 22 < 45/2!")


if __name__ == "__main__":
    verts, adj, central, outer = verify_t36()
    verify_unweighted_t45(verts, adj, central, outer)
    print("\nALL EXACT VERIFICATIONS PASSED.")
