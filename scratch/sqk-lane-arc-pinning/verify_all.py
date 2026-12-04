#!/usr/bin/env python3
"""Exact integer verifier for SQK Lane 55 (Arc-Minimal Counterexample Pinning & Tight Arc-Critical Digraphs)."""

from itertools import product


def build_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid arc {(u, v)}"
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def r2_sets(n, out):
    r2 = []
    for u in range(n):
        s = {u} | out[u]
        for w in out[u]:
            s |= out[w]
        r2.append(s)
    return r2


def is_qk(n, out, Q):
    for u in Q:
        if out[u] & Q:
            return False
    r2 = r2_sets(n, out)
    cov = set()
    for u in Q:
        cov |= r2[u]
    return len(cov) == n


def gamma_qk_and_witness(n, out, inn):
    r2 = r2_sets(n, out)
    all_v = set(range(n))
    for k in range(1, n + 1):
        found = [None]

        def dfs(k_rem, cov, avail, cur):
            if found[0] is not None:
                return
            if cov == all_v:
                found[0] = frozenset(cur)
                return
            if k_rem == 0:
                return
            uncov = all_v - cov
            best_u = min(uncov, key=lambda u: sum(1 for v in avail if u in r2[v]))
            cands = [v for v in avail if best_u in r2[v]]
            for v in cands:
                navail = avail - ({v} | out[v] | inn[v])
                dfs(k_rem - 1, cov | r2[v], navail, cur + [v])
                if found[0] is not None:
                    return

        dfs(k, set(), all_v, [])
        if found[0] is not None:
            assert is_qk(n, out, found[0])
            return k, found[0]
    raise AssertionError("No quasi-kernel found (impossible for finite digraph)")


def verify_pinning_invariants(name, n, arcs, expect_gamma, expect_full_crit, expect_tight, expect_min_drop=1):
    out, inn = build_adj(n, arcs)
    # Source-free check
    assert all(len(inn[v]) >= 1 for v in range(n)), f"{name}: not source-free"
    gam, Q0 = gamma_qk_and_witness(n, out, inn)
    assert gam == expect_gamma, f"{name}: expected gamma={expect_gamma}, got {gam}"
    if expect_tight:
        assert gam == n // 2, f"{name}: expected tight gamma={n//2}, got {gam}"

    r2 = r2_sets(n, out)
    dels = [(u, v) for v in range(n) if len(inn[v]) >= 2 for u in sorted(inn[v])]
    assert len(dels) > 0, f"{name}: functional (no deletable arcs)"

    drops = []
    for u, v in dels:
        arcs2 = [e for e in arcs if e != (u, v)]
        out2, inn2 = build_adj(n, arcs2)
        assert all(len(inn2[x]) >= 1 for x in range(n))
        g2, Qe = gamma_qk_and_witness(n, out2, inn2)
        drops.append(gam - g2)
        if g2 < gam:
            # Verify ALL Pinning Lemma invariants on (u, v)
            assert u in Qe and v in Qe, f"{name}: {u}->{v} not pinned in Q_e={sorted(Qe)}"
            # Unique internal arc in D[Q_e] is (u, v)
            internal = [(a, b) for a in Qe for b in Qe if b in out[a]]
            assert internal == [(u, v)], f"{name}: internal arcs in Q_e = {internal}"
            # Digon-endpoint impossibility at indeg >= 2
            assert u not in out[v], f"{name}: digon at indeg>=2 vertex {v}"
            # Q_e cap N^-(v) = {u}, Q_e cap N^+(v) = empty
            assert (Qe & inn[v]) == {u}
            assert (Qe & out[v]) == set()
            # P_e = Q_e \ {v}
            Pe = set(Qe) - {v}
            assert all(not (out[a] & Pe) for a in Pe), "P_e not independent"
            cov_Pe = set()
            for a in Pe:
                cov_Pe |= r2[a]
            Le = set(range(n)) - cov_Pe
            assert len(Le) >= 1, f"{name}: L_e empty!"
            assert Le.issubset(r2[v] - ({v} | out[v])), f"{name}: L_e not subset N++(v)\\N+[v]"
            # 2-reach subsumption & closed-out-neighborhood checks
            assert not r2[v].issubset(r2[u]), f"{name}: N++(v) subset N++[u]"
            assert not r2[v].issubset({v} | out[v]), f"{name}: N++(v) subset N+[v]"
            # Gateway check: every w in W_e has no in-neighbor in P_e
            We = {w for w in out[v] if out[w] & Le}
            assert len(We) >= 1
            for w in We:
                assert w not in Pe and not (inn[w] & Pe), f"{name}: w={w} in N+[P_e]"
            # If outdeg(v) == 1, verify eviction-repair obstruction
            if len(out[v]) == 1:
                w = next(iter(out[v]))
                A = Pe & out[w]
                assert len(A) >= 1, f"{name}: outdeg(v)=1 but A=empty!"
                Pe_prime = (Pe - A) | {w}
                assert all(not (out[a] & Pe_prime) for a in Pe_prime)
                assert len(Pe_prime) == len(Pe) - len(A) + 1 <= gam - 1 - len(A)
                cov_prime = set()
                for a in Pe_prime:
                    cov_prime |= r2[a]
                U = set(range(n)) - cov_prime
                assert len(U) >= 1, f"{name}: eviction repair succeeded!"
                r2_A = set()
                for a in A:
                    r2_A |= r2[a]
                assert U.issubset(r2_A), f"{name}: U not subset N++(A)"

    if expect_full_crit:
        assert min(drops) >= expect_min_drop, f"{name}: min drop {min(drops)} < {expect_min_drop}"
    print(f"[PASS] {name}: n={n}, gamma={gam}, h={n//2}, del={len(dels)}, drops={sorted(set(drops))}")


def build_G_out1_family(a, b):
    """Construct G_{5+2a+2b} (a,b>=2): fully arc-critical with outdeg(2)=1, indeg(2)=2."""
    n = 5 + 2 * a + 2 * b
    # Core: 0->2, 1->2, 2->3, 3->4, 3->0, 3->1, 4->0, 4->1
    arcs = [(0, 2), (1, 2), (2, 3), (3, 4), (3, 0), (3, 1), (4, 0), (4, 1)]
    nxt = 5
    for _ in range(a):
        arcs.append((0, nxt))
        arcs.append((nxt, nxt + 1))
        nxt += 2
    for _ in range(b):
        arcs.append((1, nxt))
        arcs.append((nxt, nxt + 1))
        nxt += 2
    assert nxt == n
    return n, arcs


def build_T_K2_fork(k):
    """Construct T(K_2^*, k): n=2k+3, gamma=k+1=floor(n/2), arc-deletion drop=k-1."""
    n = 2 * k + 3
    arcs = [(0, 1), (1, 0), (0, 2), (1, 2)]
    nxt = 3
    for _ in range(k):
        arcs.append((2, nxt))
        arcs.append((nxt, nxt + 1))
        nxt += 2
    assert nxt == n
    return n, arcs


def build_T_C4_fork(k):
    """Construct T(C_4, k): digon-free, connected, n=2k+5, gamma=k+2=floor(n/2), drop=k-1."""
    n = 2 * k + 5
    arcs = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4)]
    nxt = 5
    for _ in range(k):
        arcs.append((4, nxt))
        arcs.append((nxt, nxt + 1))
        nxt += 2
    assert nxt == n
    return n, arcs


def exhaustive_n4_python():
    n = 4
    h = 2
    # Enumerate all source-free non-functional digraphs on 4 vertices
    masks = [
        [m for m in range(1, 1 << n) if not (m & (1 << v))]
        for v in range(n)
    ]
    tested = 0
    found = 0
    for ins in product(*masks):
        if all(bin(m).count("1") == 1 for m in ins):
            continue
        tested += 1
        arcs = [(u, v) for v in range(n) for u in range(n) if ins[v] & (1 << u)]
        out, inn = build_adj(n, arcs)
        gam, _ = gamma_qk_and_witness(n, out, inn)
        if gam != h:
            continue
        dels = [(u, v) for v in range(n) if len(inn[v]) >= 2 for u in inn[v]]
        ok = True
        for u, v in dels:
            out2, inn2 = build_adj(n, [e for e in arcs if e != (u, v)])
            g2, _ = gamma_qk_and_witness(n, out2, inn2)
            if g2 >= gam:
                ok = False
                break
        if ok:
            found += 1
    assert tested == 2320 and found == 0
    print(f"[PASS] Exhaustive n=4 in Python: tested={tested}, tight_arc_critical={found}")


if __name__ == "__main__":
    # 1. Single-arc outdeg=1, indeg=2 witness G8
    G8_arcs = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 0), (3, 1), (0, 4), (4, 5), (0, 6), (6, 7)]
    verify_pinning_invariants("G8_single_out1", 8, G8_arcs, expect_gamma=3, expect_full_crit=False, expect_tight=False)

    # 2. Infinite fully arc-critical outdeg=1, indeg=2 family G_{5+2a+2b}
    for a, b in [(2, 2), (2, 3), (3, 3)]:
        n, arcs = build_G_out1_family(a, b)
        verify_pinning_invariants(f"G_out1({a},{b})", n, arcs, expect_gamma=1 + a + b,
                                  expect_full_crit=True, expect_tight=False, expect_min_drop=1)

    # 3. Tight arc-critical arbitrary-drop family T(K_2^*, k) for k=2..5 (includes unique n=7 T7_tight)
    for k in [2, 3, 4, 5]:
        n, arcs = build_T_K2_fork(k)
        verify_pinning_invariants(f"T(K2*,k={k})", n, arcs, expect_gamma=k + 1,
                                  expect_full_crit=True, expect_tight=True, expect_min_drop=k - 1)

    # 4. Digon-free connected tight arc-critical arbitrary-drop family T(C_4, k) for k=2, 3
    for k in [2, 3]:
        n, arcs = build_T_C4_fork(k)
        verify_pinning_invariants(f"T(C4,k={k})", n, arcs, expect_gamma=k + 2,
                                  expect_full_crit=True, expect_tight=True, expect_min_drop=k - 1)

    # 5. Exhaustive n=4 cross-check in Python
    exhaustive_n4_python()
    print("ALL CHECKS PASSED!")
