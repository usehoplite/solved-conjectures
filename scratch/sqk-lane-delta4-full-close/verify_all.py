#!/usr/bin/env python3
"""
Exact integer verification for Lane 115:
  - Suite 1: Audit of Lane 110 Theorems 1, 2, 3 + concrete sink-creation gap witness
  - Suite 2: Complete unconditional Delta^+(D) <= 4 (arbitrary digons & sinks)
             constructive SQK solver (R1 + R2 + R3) & Lemma 4 verification
  - Suite 3: Sharp Delta^+(D) = 5 refutations of BOTH Delta^* = 0 and t <= 2 pure-deletion
"""
import random
import sys


def build_in_adj(n, out_adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            assert u != v, "Self-loop detected"
            in_adj[v].add(u)
    return in_adj


def is_source_free(n, in_adj):
    return all(len(in_adj[v]) >= 1 for v in range(n))


def is_sink_free(n, out_adj):
    return all(len(out_adj[v]) >= 1 for v in range(n))


def is_oriented(n, out_adj):
    for u in range(n):
        for v in out_adj[u]:
            if u in out_adj[v]:
                return False
    return True


def compute_t1(n, out_adj, in_adj, v):
    np = {v} | out_adj[v]
    S = {w for w in range(n) if w not in np and in_adj[w].issubset(np)}
    nS = set()
    for s in S:
        nS |= out_adj[s]
    T = nS - np
    U = np | S | T
    a1 = 0 if v in nS else 1
    margin = len(U) - 2 * (len(S) + a1)
    delta = len(S) - len(out_adj[v])
    return margin, delta, S, T, U, a1


def compute_t2_arc(n, out_adj, in_adj, u, v):
    assert v in out_adj[u]
    np = {u, v} | out_adj[u] | out_adj[v]
    S = {w for w in range(n) if w not in np and in_adj[w].issubset(np)}
    nS = set()
    for s in S:
        nS |= out_adj[s]
    T = nS - np
    U = np | S | T
    a_arc = 0 if (u in nS and v in nS) else 1
    margin = len(U) - 2 * (len(S) + a_arc)
    return margin, S, T, U, a_arc


def compute_t2_is(n, out_adj, in_adj, u, v):
    assert v not in out_adj[u] and u not in out_adj[v]
    np = {u, v} | out_adj[u] | out_adj[v]
    S = {w for w in range(n) if w not in np and in_adj[w].issubset(np)}
    nS = set()
    for s in S:
        nS |= out_adj[s]
    T = nS - np
    U = np | S | T
    a_is = (0 if u in nS else 1) + (0 if v in nS else 1)
    margin = len(U) - 2 * (len(S) + a_is)
    return margin, S, T, U, a_is


def verify_qk(n, out_adj, Q):
    Q = set(Q)
    for u in Q:
        assert 0 <= u < n
        for v in out_adj[u]:
            if v in Q:
                return False, f"Not independent: arc {u}->{v} inside Q"
    dom1 = set(Q)
    for u in Q:
        dom1 |= out_adj[u]
    dom2 = set(dom1)
    for u in dom1:
        dom2 |= out_adj[u]
    if len(dom2) != n:
        return False, f"Not 2-dominating: missing {set(range(n)) - dom2}"
    if len(Q) > n // 2:
        return False, f"Too large: |Q|={len(Q)} > floor({n}/2)={n//2}"
    return True, "OK"


def covered_source_completion(verts, out_adj):
    """
    Given a subset verts of V (induced subgraph H = D[verts]) whose initial sources
    are already 2-dominated by the outer seed, peel sources into Q_loop until H* is source-free.
    Returns (Q_loop, H_star_verts).
    """
    rem = set(verts)
    Q_loop = set()
    while True:
        in_deg = {u: 0 for u in rem}
        for u in rem:
            for v in out_adj[u]:
                if v in rem:
                    in_deg[v] += 1
        sources = [u for u in rem if in_deg[u] == 0]
        if not sources:
            break
        w = min(sources)
        out_in_rem = out_adj[w] & rem
        if not out_in_rem:
            rem.remove(w)
        else:
            Q_loop.add(w)
            rem -= ({w} | out_in_rem)
    return Q_loop, rem


def solve_delta4_sqk(n, out_adj, stats=None):
    """
    Constructive polynomial-time SQK solver for ALL finite loopless source-free
    Delta^+(D) <= 4 digraphs (arbitrary digons & arbitrary sinks) using ONLY:
      R1: t=1 pure-deletion (margin_1 >= 0)
      R2: t=2 directed-arc pure-deletion on (v* -> x1) with Delta(v*)=0, k_{x1}=2 (Lemma 4: margin >= +1)
      R3: 1-sink-omitting t=1 reduction on minimum-out-degree minimizer v* with S(v*) cap Z != empty
    """
    if stats is None:
        stats = {"R1": 0, "R2": 0, "R3": 0}
    if n == 0:
        return set()
    in_adj = build_in_adj(n, out_adj)
    assert is_source_free(n, in_adj)
    assert max((len(out_adj[v]) for v in range(n)), default=0) <= 4

    # Helper to recurse on induced subgraph H*
    def recurse_on(rem_verts):
        rem_list = sorted(rem_verts)
        idx = {u: i for i, u in enumerate(rem_list)}
        sub_out = [{idx[v] for v in out_adj[u] if v in idx} for u in rem_list]
        sub_Q = solve_delta4_sqk(len(rem_list), sub_out, stats)
        return {rem_list[i] for i in sub_Q}

    # Try R1: t=1 pure-deletion
    deltas = {}
    S_map = {}
    for v in range(n):
        m1, d, S, T, U, a1 = compute_t1(n, out_adj, in_adj, v)
        deltas[v] = d
        S_map[v] = S
        if m1 >= 0:
            stats["R1"] += 1
            Q_loop, H_star = covered_source_completion(set(range(n)) - U, out_adj)
            Q_star = recurse_on(H_star)
            Q_rest = Q_loop | Q_star
            nQ_rest = set()
            for q in Q_rest:
                nQ_rest |= out_adj[q]
            Q0 = set(S)
            if a1 == 1 and v not in nQ_rest:
                Q0.add(v)
            return Q_rest | Q0

    # All vertices fail t=1. By Theorem 1, Delta^*_W = 0.
    W = [v for v in range(n) if len(out_adj[v]) > 0]
    Z = {v for v in range(n) if len(out_adj[v]) == 0}
    dsW = min(deltas[v] for v in W)
    assert dsW == 0, f"Theorem 1 violated: Delta^*_W = {dsW}"
    M = [v for v in W if deltas[v] == 0]

    # Try R2: minimizer u in M with x1 in N+(u) having k_{x1}(u) = 2
    for u in M:
        Su = S_map[u]
        for x1 in sorted(out_adj[u]):
            kx = len(out_adj[x1] & Su)
            assert kx <= 2, f"Lane 108 Thm 2.3 violated: kx={kx}"
            if kx == 2:
                m2, Sx, Tx, Ux, a_arc = compute_t2_arc(n, out_adj, in_adj, u, x1)
                assert m2 >= 1, f"Lemma 4 violated: margin_2arc({u}->{x1}) = {m2}"
                stats["R2"] += 1
                Q_loop, H_star = covered_source_completion(set(range(n)) - Ux, out_adj)
                Q_star = recurse_on(H_star)
                Q_rest = Q_loop | Q_star
                nQ_rest = set()
                for q in Q_rest:
                    nQ_rest |= out_adj[q]
                nSx = set()
                for s in Sx:
                    nSx |= out_adj[s]
                Q0 = set(Sx)
                if not (u in nSx and x1 in nSx):
                    # Pick seed vertex in {u, x1}
                    if u not in nSx and x1 in nSx:
                        cand = u
                    elif x1 not in nSx and u in nSx:
                        cand = x1
                    else:
                        cand = u  # u -> x1 dominates x1 and 2-dominates N+(x1)
                    if cand not in nQ_rest:
                        Q0.add(cand)
                return Q_rest | Q0

    # Try R3: minimum-out-degree minimizer v* in M must have S(v*) cap Z != empty (Lemma 5)
    v_star = min(M, key=lambda v: (len(out_adj[v]), v))
    m1, d, Sv, Tv, Uv, a1 = compute_t1(n, out_adj, in_adj, v_star)
    sinks_in_Sv = sorted(Sv & Z)
    assert a1 == 1 and len(sinks_in_Sv) >= 1, "Lemma 5 violated!"
    assert len(Uv) >= 2 * len(Sv) + 1
    stats["R3"] += 1
    z0 = sinks_in_Sv[0]
    Q_loop, H_star = covered_source_completion(set(range(n)) - Uv, out_adj)
    Q_star = recurse_on(H_star)
    Q_rest = Q_loop | Q_star
    nQ_rest = set()
    for q in Q_rest:
        nQ_rest |= out_adj[q]
    if v_star not in nQ_rest:
        Q0 = {v_star} | (Sv - {z0})
    else:
        Q0 = set(Sv)
    return Q_rest | Q0


def build_Ck_Im_partner(k, m, p, digon_leaf=False):
    H = k * m
    n = H * (1 + p)
    out_adj = [set() for _ in range(n)]
    for b in range(k):
        nb = (b + 1) % k
        for i in range(m):
            h = b * m + i
            for j in range(m):
                out_adj[h].add(nb * m + j)
            for t in range(p):
                lf = H + h * p + t
                out_adj[h].add(lf)
                if digon_leaf:
                    out_adj[lf].add(h)
                for j in range(m):
                    if j != i:
                        out_adj[lf].add(b * m + j)
    return n, out_adj


def build_C3_I2_1z_1lf(digon_leaf=False):
    n = 18
    out_adj = [set() for _ in range(n)]
    for b in range(3):
        nb = (b + 1) % 3
        for i in range(2):
            h = 2 * b + i
            for j in range(2):
                out_adj[h].add(2 * nb + j)
            z = 6 + 2 * h
            lf = 6 + 2 * h + 1
            out_adj[h].add(z)
            out_adj[h].add(lf)
            if digon_leaf:
                out_adj[lf].add(h)
            out_adj[lf].add(2 * b + (1 - i))
    return n, out_adj


def eval_all_margins(n, out_adj):
    in_adj = build_in_adj(n, out_adj)
    max_t1 = -999
    ds = 999
    for v in range(n):
        m1, d, _, _, _, _ = compute_t1(n, out_adj, in_adj, v)
        max_t1 = max(max_t1, m1)
        ds = min(ds, d)
    max_t2_arc = -999
    max_t2_is = -999
    for u in range(n):
        for v in out_adj[u]:
            m2, _, _, _, _ = compute_t2_arc(n, out_adj, in_adj, u, v)
            max_t2_arc = max(max_t2_arc, m2)
        for v in range(u + 1, n):
            if v not in out_adj[u] and u not in out_adj[v]:
                m2, _, _, _, _ = compute_t2_is(n, out_adj, in_adj, u, v)
                max_t2_is = max(max_t2_is, m2)
    return max_t1, max_t2_arc, max_t2_is, ds


def main():
    print("=== Suite 1: Audit of Lane 110 Theorems 1, 2, 3 & Sink-Creation Gap Witness ===")
    # 1a. Verify G_18^{ori} (C_3[I_2]+2partner, oriented sink-free, Delta+=4)
    n, out_adj = build_Ck_Im_partner(3, 2, 2, digon_leaf=False)
    in_adj = build_in_adj(n, out_adj)
    assert is_oriented(n, out_adj) and is_source_free(n, in_adj) and is_sink_free(n, out_adj)
    max_t1, max_t2_arc, max_t2_is, ds = eval_all_margins(n, out_adj)
    assert max_t1 == -1 and ds == 0 and max_t2_arc == 2
    # Check Lane 110 Thm 3 leaf-hub arc (6 -> 1) vs our Lemma 4 hub-hub arc (0 -> 2)
    m_leaf, _, _, U_leaf, _ = compute_t2_arc(n, out_adj, in_adj, 6, 1)
    m_hub, _, _, U_hub, _ = compute_t2_arc(n, out_adj, in_adj, 0, 2)
    assert m_leaf == 0 and m_hub == 2
    # Check sink-creation in H* after deleting U_leaf on G_18^{ori}!
    Q_loop, H_star = covered_source_completion(set(range(n)) - U_leaf, out_adj)
    sinks_in_H_star = [u for u in H_star if len(out_adj[u] & H_star) == 0]
    print(f"  [PASS] G_18^ori (n=18, ori sf, Delta+=4): max_t1={max_t1}, Delta*={ds}, m2(6->1)={m_leaf}, m2(0->2)={m_hub}")
    print(f"         After deleting U(6->1) + CSC: |H*|={len(H_star)}, sinks_in_H*={sinks_in_H_star}")
    # Also construct an explicit sink-free oriented Delta^+<=4 digraph where EVERY t<=2-passing
    # pure deletion of U(6->1) on G_18^ori leaves a sink in H* (or check H_star on G_24^ori):
    n24, out24 = build_Ck_Im_partner(4, 2, 2, digon_leaf=False)
    in24 = build_in_adj(n24, out24)
    m_leaf24, _, _, U_leaf24, _ = compute_t2_arc(n24, out24, in24, 8, 1)
    _, H_star24 = covered_source_completion(set(range(n24)) - U_leaf24, out24)
    sinks_in_H24 = [u for u in H_star24 if len(out24[u] & H_star24) == 0]
    assert m_leaf24 == 0 and len(sinks_in_H24) >= 1, "Expected sink creation in H* of G_24^ori!"
    print(f"  [PASS] SINK-CREATION GAP WITNESS on G_24^ori (C_4[I_2]+2partner, n=24, ori sf, Delta+=4):")
    print(f"         Lane 110 Thm 3 arc (8->1) has margin={m_leaf24}; deleting U(8->1) + CSC leaves")
    print(f"         |H*|={len(H_star24)} (ODD={len(H_star24)%2==1}) with {len(sinks_in_H24)} NEW SINKS: {sinks_in_H24}!")

    # 1b. Verify G_18^{dig,2} (digons sink-free, 2<=d+<=4)
    n_d, out_d = build_Ck_Im_partner(3, 2, 2, digon_leaf=True)
    max_t1_d, max_t2_arc_d, max_t2_is_d, ds_d = eval_all_margins(n_d, out_d)
    assert max_t1_d == -1 and ds_d == 0 and max_t2_arc_d == 1
    print(f"  [PASS] G_18^(dig,2) (n=18, dig sf, 2<=d+<=4): max_t1={max_t1_d}, Delta*={ds_d}, max_t2_arc={max_t2_arc_d}")

    print("\n=== Suite 2: Complete Unconditional Delta^+(D) <= 4 Constructive SQK Solver (R1+R2+R3) ===")
    stats = {"R1": 0, "R2": 0, "R3": 0}
    structured_tests = [
        ("G_18^ori", build_Ck_Im_partner(3, 2, 2, False)),
        ("G_24^ori", build_Ck_Im_partner(4, 2, 2, False)),
        ("G_18^dig2", build_Ck_Im_partner(3, 2, 2, True)),
        ("G_24^dig2", build_Ck_Im_partner(4, 2, 2, True)),
        ("C3[I2]+1z+1lf (ori, sinks)", build_C3_I2_1z_1lf(False)),
        ("C3[I2]+1z+1lf (dig, sinks)", build_C3_I2_1z_1lf(True)),
    ]
    for name, (nt, adj) in structured_tests:
        Q = solve_delta4_sqk(nt, adj, stats)
        ok, msg = verify_qk(nt, adj, Q)
        assert ok, f"Failed on {name}: {msg}"
        print(f"  [PASS] {name} (n={nt}): |Q|={len(Q)} <= {nt//2}")

    # Explicitly exercise R3 (1-sink-omitting reduction) on C3[I2]+1z+1lf (v*=0, Delta(0)=0, S(0) cap Z != empty)
    n_r3, adj_r3 = build_C3_I2_1z_1lf(False)
    in_r3 = build_in_adj(n_r3, adj_r3)
    m1_0, d_0, S_0, T_0, U_0, a1_0 = compute_t1(n_r3, adj_r3, in_r3, 0)
    Z_r3 = {v for v in range(n_r3) if len(adj_r3[v]) == 0}
    sinks_0 = sorted(S_0 & Z_r3)
    assert m1_0 == -1 and d_0 == 0 and a1_0 == 1 and len(sinks_0) == 2
    assert len(U_0) - 2 * len(S_0) == 1
    Q_loop_0, H_star_0 = covered_source_completion(set(range(n_r3)) - U_0, adj_r3)
    rem_list = sorted(H_star_0)
    idx = {u: i for i, u in enumerate(rem_list)}
    sub_out = [{idx[v] for v in adj_r3[u] if v in idx} for u in rem_list]
    Q_star_0 = {rem_list[i] for i in solve_delta4_sqk(len(rem_list), sub_out)}
    Q_rest_0 = Q_loop_0 | Q_star_0
    nQ_rest_0 = set()
    for q in Q_rest_0:
        nQ_rest_0 |= adj_r3[q]
    Q_r3 = Q_rest_0 | ({0} | (S_0 - {sinks_0[0]}) if 0 not in nQ_rest_0 else S_0)
    ok_r3, msg_r3 = verify_qk(n_r3, adj_r3, Q_r3)
    assert ok_r3, f"Explicit R3 check failed: {msg_r3}"
    print(f"  [PASS] Explicit R3 (1-sink-omitting) on C3[I2]+1z+1lf at v*=0: |U(0)|={len(U_0)}, |S(0)|={len(S_0)}, "
          f"margin=+1, |Q|={len(Q_r3)} <= {n_r3//2}")

    # Stress-test 2,000 diverse Delta^+ <= 4 digraphs (oriented & digons, sink-free & arbitrary sinks, even & odd)
    rng = random.Random(20261204)
    tested = 0
    for trial in range(2000):
        nt = rng.randint(5, 25)
        ori = (trial % 2 == 0)
        allow_sinks = (trial % 3 != 0)
        ns = rng.randint(1, max(1, nt // 3)) if allow_sinks else 0
        W = nt - ns
        adj = [set() for _ in range(nt)]
        # Hamiltonian cycle on W
        for i in range(W):
            adj[i].add((i + 1) % W)
        # Attach sinks (both d-=1 and d->=2)
        for z in range(W, nt):
            k_in = 1 if (trial % 4 < 2) else rng.randint(1, min(3, W))
            cands = [u for u in range(W) if len(adj[u]) < 4]
            rng.shuffle(cands)
            for u in cands[:k_in]:
                adj[u].add(z)
        # Add random arcs inside W
        for _ in range(rng.randint(0, 3 * W)):
            u = rng.randrange(W)
            v = rng.randrange(nt)
            if u == v or v in adj[u] or len(adj[u]) >= 4:
                continue
            if ori and u in adj[v]:
                continue
            adj[u].add(v)
        in_adj = build_in_adj(nt, adj)
        if not is_source_free(nt, in_adj):
            continue
        Q = solve_delta4_sqk(nt, adj, stats)
        ok, msg = verify_qk(nt, adj, Q)
        assert ok, f"Trial {trial} failed: {msg}"
        tested += 1
    print(f"  [PASS] End-to-end constructive SQK verified on {tested} random Delta^+<=4 digraphs (ori & digons, arbitrary sinks, even & odd)")
    print(f"         Reduction counts across all calls: {stats}")

    print("\n=== Suite 3: Sharp Delta^+(D) = 5 Refutations of Delta^* = 0 and t <= 2 Pure-Deletion ===")
    delta5_witnesses = [
        ("C3[I3]+2partner (n=27, ori SC sf, Delta+=5)", build_Ck_Im_partner(3, 3, 2, False), -2, -1, -1, 1),
        ("C4[I3]+2partner (n=36, bip ori SC sf, Delta+=5)", build_Ck_Im_partner(4, 3, 2, False), -2, -1, -1, 1),
        ("C3[I2]+3partner (n=24, ori SC sf, Delta+=5)", build_Ck_Im_partner(3, 2, 3, False), -2, 2, 0, 1),
    ]
    for name, (nt, adj), exp_t1, exp_t2a, exp_t2i, exp_ds in delta5_witnesses:
        in_adj = build_in_adj(nt, adj)
        assert is_oriented(nt, adj) and is_source_free(nt, in_adj) and is_sink_free(nt, adj)
        assert max(len(adj[v]) for v in range(nt)) == 5
        mt1, mt2a, mt2i, ds = eval_all_margins(nt, adj)
        assert (mt1, mt2a, mt2i, ds) == (exp_t1, exp_t2a, exp_t2i, exp_ds), (mt1, mt2a, mt2i, ds)
        print(f"  [PASS] {name}: max_t1={mt1}, max_t2_arc={mt2a}, max_t2_is={mt2i}, Delta*={ds}")

    print("\nALL SUITES PASSED (exit code 0).")


if __name__ == "__main__":
    main()
