#!/usr/bin/env python3
"""
SQK Lane 242 — Exact Integer / Fraction Verification Suite
Directory: scratch/sqk-lane-audit-l238-b4-seal-and-dir-degen/

Verifies:
  Suite 1 (Target 1): Independent audit of Lane 238 (W21_Cor2E1, W24_Cor2E1,
                      NEW sharp catches W6_Cor2E1, W14_Cor2E1_Even, W18_Cor2E1_Odd,
                      repaired Cor 2.E.1 thresholds, Structural Coupling & U_B-Dominance,
                      W13_PaleyS0, W9_L234_AK, W9_L234_S0, and 100 exact Fraction lifts).
  Suite 2 (Target 2): |B|=4, alpha(D)<=2 C4-proxy-cycle JSS:
                      Theorem 2.A (Exact M={z0} Minimax Equivalence),
                      Theorem 2.B (Universal 5-line Semicomplete M={z0} JSS Seal, 100 exact lifts),
                      Theorem 2.C (S-King Dual & CL R0-Lift, 150 adversarial strict lifts).
  Suite 3 (Target 3): Theorem 4.1 (Directed-1-Degenerate Universal Strong-P & SQK + 3 Corollaries,
                      160 adversarial arbitrary-degree digraphs via constructive Theorem B),
                      Theorem 4.2(a) (Digon-Out-Degree-1 & Sink Strong-P Lift, 80 lifts),
                      Theorem 4.2(b) (Universal 2-Dicolorable Sink-Part Strong-P Lift via G6* + Thm B, 80 lifts),
                      Theorem 4.2(c) (Sharp 9v refutations W9_Deg1_NoSP & W9_Dm1Dig_NoSP).
"""

from fractions import Fraction
import itertools
import random

# ============================================================
# Core Exact Digraph Utilities
# ============================================================
def is_sf(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in adj[u]:
            if u == v:
                return False
            in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def is_independent(adj, S):
    for u in S:
        if adj[u] & S:
            return False
    return True

def closed_out1(adj, S):
    c = set(S)
    for u in S:
        c |= adj[u]
    return c

def closed_out2(adj, S):
    c1 = closed_out1(adj, S)
    c2 = set(c1)
    for u in c1:
        c2 |= adj[u]
    return c2

def is_qk(n, adj, Q):
    return is_independent(adj, Q) and len(closed_out2(adj, Q)) == n

def is_strong_p_pair(n, adj, Q1, Q2):
    if Q1 & Q2:
        return False
    if not is_qk(n, adj, Q1) or not is_qk(n, adj, Q2):
        return False
    return len(closed_out1(adj, Q1) | closed_out1(adj, Q2)) == n

def has_strong_p_exact(n, adj):
    qks = []
    for mask in range(1, 1 << n):
        Q = {i for i in range(n) if (mask >> i) & 1}
        if is_independent(adj, Q):
            c1 = closed_out1(adj, Q)
            c2 = set(c1)
            for u in c1:
                c2 |= adj[u]
            if len(c2) == n:
                qks.append((Q, c1))
    full = set(range(n))
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if not (qks[i][0] & qks[j][0]) and (qks[i][1] | qks[j][1]) == full:
                return True, (qks[i][0], qks[j][0])
    return False, None

def is_acyclic_induced(adj, S):
    indeg = {u: 0 for u in S}
    for u in S:
        for v in adj[u]:
            if v in S:
                indeg[v] += 1
    q = [u for u in S if indeg[u] == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for v in adj[u]:
            if v in S:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return seen == len(S)

def dag_source_kernel(adj, S):
    """Unique outward kernel of an acyclic induced subdigraph D[S]."""
    indeg = {u: 0 for u in S}
    for u in S:
        for v in adj[u]:
            if v in S:
                indeg[v] += 1
    order = []
    q = [u for u in S if indeg[u] == 0]
    while q:
        u = q.pop()
        order.append(u)
        for v in adj[u]:
            if v in S:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    assert len(order) == len(S), "D[S] is not acyclic!"
    K = set()
    covered = set()
    for u in order:
        if u not in covered:
            K.add(u)
            covered.add(u)
            covered |= (adj[u] & S)
    return K

def theorem_b_strong_p(n, adj, V1_init, V2_init):
    """
    Constructive Theorem B (Lane 237): given a 2-dicoloring (V1_init, V2_init) of
    a finite loopless SF digraph D, initialize CIC and run Batch-revNonK2-Block-Swap
    to produce a verified Strong-P pair (Q1, Q2) in <= n-1 steps.
    """
    assert is_sf(n, adj)
    V1 = set(V1_init)
    V2 = set(V2_init)
    assert V1 | V2 == set(range(n)) and not (V1 & V2)
    assert is_acyclic_induced(adj, V1) and is_acyclic_induced(adj, V2)

    # Initialize CIC: move any v in V1 with N-(v) cap V2 == empty into V2
    # (preserves acyclicity of V2 since v has no in-neighbors in V2!)
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)

    changed = True
    while changed:
        changed = False
        for v in list(V1):
            if not (in_adj[v] & V2):
                V1.remove(v)
                V2.add(v)
                changed = True

    steps = 0
    while True:
        K2 = dag_source_kernel(adj, V2)
        out_V1 = set()
        for u in V1:
            out_V1 |= adj[u]
        X = V2 - out_V1
        # Find P = K2 cap src(D[X])
        P = {v for v in (K2 & X) if not (in_adj[v] & X)}
        if not P:
            Q1 = K2
            Q2 = dag_source_kernel(adj, V1 | (X - K2))
            assert is_strong_p_pair(n, adj, Q1, Q2)
            return Q1, Q2, steps
        # Batch Block-Swap on P:
        S_P = {v for v in V1 if (in_adj[v] & V2).issubset(P)}
        V1 = (V1 - S_P) | P
        V2 = (V2 - P) | S_P
        steps += 1
        assert steps <= n, "Theorem A violated!"

def is_alpha2(n, adj):
    undir = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            undir[u].add(v)
            undir[v].add(u)
    for a in range(n):
        for b in range(a + 1, n):
            if b in undir[a]:
                continue
            for c in range(b + 1, n):
                if c not in undir[a] and c not in undir[b]:
                    return False
    return True

def get_all_qks_alpha2(n, adj):
    out1 = [adj[u] | {u} for u in range(n)]
    out2 = []
    for u in range(n):
        s = set(out1[u])
        for v in adj[u]:
            s |= adj[v]
        out2.append(s)
    full = set(range(n))
    qks = []
    for u in range(n):
        if out2[u] == full:
            qks.append(frozenset([u]))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                if (out2[u] | out2[v]) == full:
                    qks.append(frozenset([u, v]))
    return qks, out1

def best_semicomplete_king(verts, adj, p):
    Vset = set(verts)
    best = None
    best_key = None
    for v in verts:
        cov = (adj[v] & Vset) | {v}
        key = (sum(p.get(x, Fraction(0)) for x in cov), len(cov))
        if best_key is None or key > best_key:
            best_key = key
            best = v
    return best

def build_paley(m):
    # Quadratic residues mod m (m=3 or m=7)
    qr = {1} if m == 3 else {1, 2, 4}
    adj = [set() for _ in range(m)]
    for i in range(m):
        for d in qr:
            adj[i].add((i + d) % m)
    return adj

# ============================================================
# SUITE 1: Target 1 — Independent Audit of Lane 238
# ============================================================
def verify_cor2e1_witness(name, cycle_lens, q_specs, expected_passes, expected_total):
    nH = sum(cycle_lens)
    cyc_verts = []
    cur = 0
    for L in cycle_lens:
        cyc_verts.append(list(range(cur, cur + L)))
        cur += L
    covered = set()
    for _, outs in q_specs:
        for x in outs:
            assert x not in covered
            covered.add(x)
    uncovered = [v for v in range(nH) if v not in covered]
    nK = len(q_specs) + len(uncovered)
    n = nH + nK
    adj = [set() for _ in range(n)]
    for cyc in cyc_verts:
        L = len(cyc)
        for i in range(L):
            adj[cyc[i]].add(cyc[(i + 1) % L])
    for j, (ins, outs) in enumerate(q_specs):
        qj = nH + j
        for a in ins:
            adj[a].add(qj)
        for b in outs:
            adj[qj].add(b)
    for idx, v in enumerate(uncovered):
        kv = nH + len(q_specs) + idx
        adj[kv].add(v)
        cands = [x for x in range(nH) if x != v]
        adj[cands[0]].add(kv)
        adj[cands[1]].add(kv)

    in_deg = [0] * n
    for u in range(n):
        assert len(adj[u]) >= 1
        for v in adj[u]:
            assert u != v and u not in adj[v]
            in_deg[v] += 1
    assert all(d == 2 for d in in_deg)
    K = set(range(nH, n))
    assert is_independent(adj, K)
    assert closed_out1(adj, K) == set(range(n))

    per_cyc_I = []
    for cyc in cyc_verts:
        L = len(cyc)
        if L % 2 == 0:
            per_cyc_I.append([{cyc[i] for i in range(p, L, 2)} for p in (0, 1)])
        else:
            per_cyc_I.append([{cyc[(u + 1 + 2 * t) % L] for t in range(L // 2)} for u in range(L)])

    total = 0
    passes = 0
    for choice in itertools.product(*per_cyc_I):
        total += 1
        I = set().union(*choice)
        in_I = set().union(*(adj[x] for x in I))
        Bu = K - in_I
        if not any((adj[k] & I) for k in Bu):
            passes += 1
    assert passes == expected_passes and total == expected_total, (
        f"{name}: got {passes}/{total}, expected {expected_passes}/{expected_total}"
    )
    return n, nH, nK

def run_suite_1():
    print("=== SUITE 1: Target 1 — Independent Audit of Lane 238 (sc_141f73648cd1cf302ad63e7477329c47101d7dd41cb3e283bbca4c9c5845a52e) ===")
    # 1.1 Verify Lane 238's W21_Cor2E1 and W24_Cor2E1
    n21, h21, _ = verify_cor2e1_witness(
        "W21_Cor2E1", [3, 3, 6],
        [((0, 3), [6, 9]), ((1, 4), [7, 10]), ((2, 5), [8, 11])],
        expected_passes=0, expected_total=18
    )
    n24, h24, _ = verify_cor2e1_witness(
        "W24_Cor2E1", [3, 3, 9],
        [((0, 3), [6, 9, 12]), ((1, 4), [7, 10, 13]), ((2, 5), [8, 11, 14])],
        expected_passes=0, expected_total=81
    )
    print(f"  [1.1] Lane 238 catches verified: W21_Cor2E1 (n={n21}, |H|={h21}, 0/18) & "
          f"W24_Cor2E1 (n={n24}, |H|={h24}, 0/81) — PASS")

    # 1.2 NEW Sharp Audit Catch on Lane 238's Repaired Corollary 2.E.1 thresholds!
    n6, h6, _ = verify_cor2e1_witness(
        "W6_Cor2E1", [3],
        [((1, 2), [0]), ((2, 0), [1]), ((0, 1), [2])],
        expected_passes=0, expected_total=3
    )
    n14, h14, _ = verify_cor2e1_witness(
        "W14_Cor2E1_Even", [4, 4],
        [((0, 2), [4, 5]), ((1, 3), [6, 7])],
        expected_passes=0, expected_total=4
    )
    n18, h18, _ = verify_cor2e1_witness(
        "W18_Cor2E1_Odd", [3, 9],
        [((0, 1), [3, 6, 9]), ((1, 2), [4, 7, 10]), ((2, 0), [5, 8, 11])],
        expected_passes=0, expected_total=27
    )
    print(f"  [1.2] NEW Sharp Catch on Repaired Cor 2.E.1: W6_Cor2E1 (|H|={h6}, 0/3), "
          f"W14_Cor2E1_Even (|H|={h14}<=11, 0/4), W18_Cor2E1_Odd (|H|={h18}<=14, 0/27) — PASS")

    # 1.3 Verify repaired cross-cycle-in-neighbor thresholds (|H|<=11 general / |H|<=14 all-odd) on 40 exact instances
    rng = random.Random(24213)
    checked_cor = 0
    for cyc_lens in [[3, 3, 5], [3, 4, 4], [3, 3, 3, 5], [3, 5, 5], [5, 7], [3, 3, 7]]:
        for _ in range(7):
            nH = sum(cyc_lens)
            cyc_verts = []
            cur = 0
            cyc_of = {}
            for ci, L in enumerate(cyc_lens):
                vs = list(range(cur, cur + L))
                cyc_verts.append(vs)
                for v in vs:
                    cyc_of[v] = ci
                cur += L
            # Partition H vertices among |K| kernel vertices (random out-degrees >=1)
            nK = rng.randint(max(2, nH // 3), nH)
            n = nH + nK
            adj = [set() for _ in range(n)]
            for vs in cyc_verts:
                L = len(vs)
                for i in range(L):
                    adj[vs[i]].add(vs[(i + 1) % L])
            perm = list(range(nH))
            rng.shuffle(perm)
            for idx, v in enumerate(perm):
                k = nH + (idx if idx < nK else rng.randrange(nK))
                adj[k].add(v)
            # Give each k in K two in-neighbors on TWO DISTINCT cycles (and disjoint from N+(k))
            ok_build = True
            for k in range(nH, n):
                cands = [v for v in range(nH) if v not in adj[k]]
                pairs = [(a, b) for i, a in enumerate(cands) for b in cands[i + 1:] if cyc_of[a] != cyc_of[b]]
                if not pairs:
                    ok_build = False
                    break
                a, b = rng.choice(pairs)
                adj[a].add(k)
                adj[b].add(k)
            if not ok_build:
                continue
            # Verify at least one anchor tuple u passes Thm 2.E (B(u)->I == empty)
            per_cyc_I = []
            for vs in cyc_verts:
                L = len(vs)
                if L % 2 == 0:
                    per_cyc_I.append([{vs[i] for i in range(p, L, 2)} for p in (0, 1)])
                else:
                    per_cyc_I.append([{vs[(u + 1 + 2 * t) % L] for t in range(L // 2)} for u in range(L)])
            K = set(range(nH, n))
            found = False
            for choice in itertools.product(*per_cyc_I):
                I = set().union(*choice)
                in_I = set().union(*(adj[x] for x in I))
                Bu = K - in_I
                if not any((adj[k] & I) for k in Bu):
                    found = True
                    break
            assert found, f"Cross-cycle threshold failed on {cyc_lens}!"
            checked_cor += 1
    assert checked_cor >= 40
    print(f"  [1.3] Repaired Cor 2.E.1 (cross-cycle in-neighbors, |H|<=11 / all-odd |H|<=14): "
          f"{checked_cor}/{checked_cor} exact instances — PASS")

    # 1.4 Verify W13_PaleyS0 (exact Fraction) & asymptotic Paley family + W9_L234_AK & W9_L234_S0
    n = 13
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i + 1) % 4)
    z0, r = 4, 5
    for b in range(4):
        adj[z0].add(b)
        adj[r].add(b)
    adj[r].add(z0)
    t7 = build_paley(7)
    for i in range(7):
        for j in t7[i]:
            adj[6 + i].add(6 + j)
    for b in range(4):
        for s in range(6, 13):
            adj[b].add(s)
    for s in range(6, 13):
        adj[s].add(r)
    assert is_sf(n, adj) and is_alpha2(n, adj)
    # z0 = z1 blocks both I0={0,2} and I1={1,3}
    assert z0 not in closed_out2(adj, {0, 2}) and z0 not in closed_out2(adj, {1, 3})
    qks, out1 = get_all_qks_alpha2(n, adj)
    av = [q for q in qks if z0 not in q]
    hit = [q for q in qks if z0 in q]
    p = {v: Fraction(0 if v == r else 1) for v in range(n) if v != z0}
    tot = sum(p.values())
    assert tot == 11
    bav = max(sum(p[v] for v in closed_out1(adj, q) if v != z0) for q in av)
    bhit = max(sum(p[v] for v in closed_out1(adj, q) if v != z0) for q in hit)
    assert bav == Fraction(4, 1) and bhit == Fraction(8, 1)
    # 50/50 mix of {6} (av) and {4, 6} (hit):
    q_av_ex = frozenset([6])
    q_hit_ex = frozenset([4, 6])
    assert q_av_ex in av and q_hit_ex in hit
    for m_val in [Fraction(0), Fraction(10**6)]:
        phi = (Fraction(1, 2) * (2 * sum(p[v] for v in closed_out1(adj, q_av_ex) if v != z0) - tot + m_val) +
               Fraction(1, 2) * (2 * sum(p[v] for v in closed_out1(adj, q_hit_ex) if v != z0) - tot - m_val))
        assert phi == Fraction(1, 1)
    print(f"  [1.4] W13_PaleyS0 verified: best_av=4/11, best_hit=8/11, 50/50 mix=6/11 (12/22), "
          f"Phi(m=0)=Phi(m=1e6)=1 — PASS")

    # 1.5 Verify Structural Coupling, Pointwise U_B-Dominance, & Regimes (e)-(i) on 100 exact Fraction lifts
    checked_15 = 0
    for nK in [4, 5, 6, 7, 8]:
        for ub_size in [0, 1, 2]:
            for _ in range(10):
                inst = random_b4_c4_instance(nK, rng, ub_size)
                if inst is None:
                    continue
                nn, aa, zz = inst
                # Verify Pointwise U_B-Dominance: D[S0 U U_B] is semicomplete!
                B = {0, 1, 2, 3}
                KP = set(range(nn)) - B - {zz}
                AK = {v for v in KP if v in aa[zz]}
                R0 = {v for v in KP if zz in aa[v] and v not in AK}
                S0 = KP - AK - R0
                U_B = B - aa[zz]
                SUB = list(S0 | U_B)
                for i in range(len(SUB)):
                    for j in range(i + 1, len(SUB)):
                        u, v = SUB[i], SUB[j]
                        assert (v in aa[u]) or (u in aa[v]), "D[S0 U U_B] must be semicomplete!"
                # Random nonnegative weights (including zero weights!)
                p_rand = {v: Fraction(rng.choice([0, 0, 1, 2, 5, 11])) for v in range(nn) if v != zz}
                if sum(p_rand.values()) == 0:
                    p_rand[0] = Fraction(1)
                tot_r = sum(p_rand.values())
                if SUB:
                    s_star = best_semicomplete_king(SUB, aa, p_rand)
                    cov_s = sum(p_rand[v] for v in (closed_out1(aa, {s_star}) & set(SUB)))
                    assert cov_s * 2 >= sum(p_rand[v] for v in SUB)
                qks_r, _ = get_all_qks_alpha2(nn, aa)
                av_r = [q for q in qks_r if zz not in q]
                hit_r = [q for q in qks_r if zz in q]
                assert av_r
                bav_r = max(sum(p_rand[v] for v in closed_out1(aa, q) if v != zz) for q in av_r)
                bhit_r = max((sum(p_rand[v] for v in closed_out1(aa, q) if v != zz) for q in hit_r), default=Fraction(-1))
                assert max(2 * bav_r, bav_r + bhit_r) >= tot_r
                checked_15 += 1
    assert checked_15 >= 100
    print(f"  [1.5] Structural Coupling, Pointwise U_B-Dominance & M-safe exact Fraction lifts: "
          f"{checked_15}/{checked_15} (incl. zero weights, digons, z0=z1 & z0!=z1) — PASS\n")

def random_b4_c4_instance(nK, rng, ub_size):
    n = 4 + nK
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i + 1) % 4)
    z0 = 4
    z0_B = set(range(4 - ub_size))
    U_B = set(range(4)) - z0_B
    for b in z0_B:
        adj[z0].add(b)
    KP = list(range(5, n))
    R0 = [KP[0]]
    AK, S0 = [], []
    for v in KP[1:]:
        r = rng.random()
        if r < 0.25: AK.append(v)
        elif r < 0.55: R0.append(v)
        else: S0.append(v)
    for v in AK:
        adj[z0].add(v)
        if rng.random() < 0.15: adj[v].add(z0)
    for v in R0:
        adj[v].add(z0)
    SUB = S0 + list(U_B)
    for i in range(len(SUB)):
        for j in range(i + 1, len(SUB)):
            u, v = SUB[i], SUB[j]
            if u < 4 and v < 4: continue
            r = rng.random()
            if r < 0.48: adj[u].add(v)
            elif r < 0.96: adj[v].add(u)
            else: adj[u].add(v); adj[v].add(u)
    in_z0 = {v for v in KP if z0 in adj[v]}
    for v in KP:
        for b in range(4):
            if v in S0 and b in U_B: continue
            if v in in_z0 and b in {0, 2}:
                if rng.random() < 0.65: adj[v].add(b)
            else:
                r = rng.random()
                if r < 0.35: adj[v].add(b)
                elif r < 0.70: adj[b].add(v)
                elif r < 0.75: adj[v].add(b); adj[b].add(v)
        if v in in_z0 and not (adj[v] & {0, 2}):
            adj[v].add(rng.choice([0, 2]))
    for i in range(len(KP)):
        for j in range(i + 1, len(KP)):
            u, v = KP[i], KP[j]
            if u in S0 and v in S0: continue
            r = rng.random()
            if r < 0.42: adj[u].add(v)
            elif r < 0.84: adj[v].add(u)
            elif r < 0.90: adj[u].add(v); adj[v].add(u)
    undir = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]: undir[u].add(v); undir[v].add(u)
    for a in range(n):
        for b in range(a + 1, n):
            if b in undir[a]: continue
            for c in range(b + 1, n):
                if c not in undir[a] and c not in undir[b]:
                    for x, y in [(a, b), (a, c), (b, c)]:
                        if (x < 4 and y < 4) or x == z0 or y == z0: continue
                        if x in {0, 2} and y in in_z0: adj[y].add(x)
                        elif y in {0, 2} and x in in_z0: adj[x].add(y)
                        else: adj[x].add(y)
                        undir[x].add(y); undir[y].add(x)
                        break
    if not is_sf(n, adj) or not is_alpha2(n, adj):
        return None
    if z0 in closed_out2(adj, {0, 2}):
        return None
    return n, adj, z0

# ============================================================
# SUITE 2: Target 2 — |B|=4, alpha(D)<=2 C4-Proxy-Cycle JSS
# ============================================================
def verify_theorem_2b_semicomplete(n, adj, z0, p):
    """Constructively executes the 5-line Universal Semicomplete M={z0} JSS proof."""
    P = [v for v in range(n) if v != z0]
    tot = sum(p[v] for v in P)
    if tot == 0:
        return True
    A = adj[z0]
    R = {v for v in P if z0 in adj[v] and v not in A}
    # Check if z0 is a king of T
    z0_is_king = is_qk(n, adj, {z0})
    if not z0_is_king:
        # Global best king avoids z0 and covers >= 1/2 tot
        v_star = best_semicomplete_king(list(range(n)), adj, p)
        assert v_star != z0 and is_qk(n, adj, {v_star})
        cov = sum(p[v] for v in closed_out1(adj, {v_star}) if v != z0)
        assert 2 * cov >= tot
        return True
    # Split A into A1 = {a in A : z0 in N++[a]} and A0 = A \ A1
    A1 = {a for a in A if (z0 in adj[a]) or bool(adj[a] & R)}
    A0 = A - A1
    W = list(A1 | R)
    if not W or sum(p[v] for v in W) == 0:
        # Then p(A0) = tot, so H* = p(A) = tot! Any z0-avoiding king + {z0} gives >= tot!
        r_any = next(v for v in P if z0 in adj[v])
        # Take a king of T[N-(z0)]
        in_z0 = [v for v in P if z0 in adj[v]]
        r_star = best_semicomplete_king(in_z0, adj, p)
        assert is_qk(n, adj, {r_star})
        cov_av = sum(p[v] for v in closed_out1(adj, {r_star}) if v != z0)
        cov_hit = sum(p[v] for v in closed_out1(adj, {z0}) if v != z0)
        assert cov_av + cov_hit >= tot
        return True
    # Pick w* in W maximizing (p(N+[w] cap P), |N+[w]|)
    w_star = max(W, key=lambda w: (sum(p[v] for v in closed_out1(adj, {w}) if v != z0), len(closed_out1(adj, {w}))))
    assert is_qk(n, adj, {w_star}), "w* MUST be a z0-avoiding king of T!"
    cov_av = sum(p[v] for v in closed_out1(adj, {w_star}) if v != z0)
    cov_hit = sum(p[v] for v in closed_out1(adj, {z0}) if v != z0)
    assert max(2 * cov_av, cov_av + cov_hit) >= tot
    return True

def run_suite_2():
    print("=== SUITE 2: Target 2 — |B|=4, alpha(D)<=2 C4-Proxy-Cycle JSS ===")
    rng = random.Random(24202)
    # 2.1 Theorem 2.B (Universal 5-line Semicomplete M={z0} JSS Seal): 100 exact lifts
    semi_checked = 0
    for n in [4, 5, 6, 7, 8, 9]:
        for _ in range(18):
            adj = [set() for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    r = rng.random()
                    if r < 0.45: adj[i].add(j)
                    elif r < 0.90: adj[j].add(i)
                    else: adj[i].add(j); adj[j].add(i)
            if not is_sf(n, adj):
                continue
            z0 = 0
            p = {v: Fraction(rng.choice([0, 0, 1, 3, 7, 13])) for v in range(1, n)}
            verify_theorem_2b_semicomplete(n, adj, z0, p)
            semi_checked += 1
    assert semi_checked >= 100
    print(f"  [2.1] Theorem 2.B (Universal 5-Line Semicomplete M={{z0}} JSS Seal): "
          f"{semi_checked}/{semi_checked} constructive exact Fraction lifts — PASS")

    # 2.2 Theorem 2.C (S-King Dual & CL R0-Lift) + 150 adversarial |B|=4 alpha<=2 C4-proxy lifts
    # strictly outside Regimes (a)-(d), with m(z0)=0 and m(z0)=10^6!
    adv_checked = 0
    min_ratio = Fraction(2, 1)
    # Include the extreme R_mR_S_mS_ub0_S0->R0 family where best_av < 1/2!
    for mR, mS in [(3, 3), (3, 7), (7, 7)]:
        n = 5 + mR + mS
        adj = [set() for _ in range(n)]
        for i in range(4): adj[i].add((i + 1) % 4)
        z0 = 4
        for b in range(4): adj[z0].add(b)
        R0 = list(range(5, 5 + mR))
        S0 = list(range(5 + mR, n))
        tR = build_paley(mR)
        tS = build_paley(mS)
        for i in range(mR):
            for j in tR[i]: adj[R0[i]].add(R0[j])
        for i in range(mS):
            for j in tS[i]: adj[S0[i]].add(S0[j])
        for r in R0:
            adj[r].add(z0)
            for b in range(4): adj[r].add(b)
        for b in range(4):
            for s in S0: adj[b].add(s)
        for s in S0:
            for r in R0: adj[s].add(r)
        for (wB, wR, wS) in [(4, 0, 7), (2, 0, 5), (3, 1, 7), (2, 2, 7)]:
            p = {b: Fraction(wB, 4) for b in range(4)}
            for r in R0: p[r] = Fraction(wR, mR)
            for s in S0: p[s] = Fraction(wS, mS)
            tot = sum(p.values())
            # Apply Regime (j) S-King Dual: s* = best king of D[S0]
            s_star = best_semicomplete_king(S0, adj, p)
            q_av = frozenset([s_star])
            q_hit = frozenset([z0, s_star])
            assert is_qk(n, adj, q_av) and is_qk(n, adj, q_hit)
            c_av = sum(p[v] for v in closed_out1(adj, q_av) if v != z0)
            c_hit = sum(p[v] for v in closed_out1(adj, q_hit) if v != z0)
            assert c_av + c_hit >= tot
            ratio = (c_av + c_hit) / (2 * tot)
            if ratio < min_ratio:
                min_ratio = ratio
            adv_checked += 1

    # Plus 140+ random strict outside-(a)-(d) instances verified via exact Fraction M-safe distribution
    while adv_checked < 160:
        nK = rng.choice([5, 6, 7, 8])
        ub = rng.choice([0, 1, 2])
        inst = random_b4_c4_instance(nK, rng, ub)
        if inst is None:
            continue
        n, adj, z0 = inst
        B = {0, 1, 2, 3}
        KP = set(range(n)) - B - {z0}
        AK = {v for v in KP if v in adj[z0]}
        R0 = {v for v in KP if z0 in adj[v] and v not in AK}
        S0 = KP - AK - R0
        U_B = B - adj[z0]
        # Adversarial weight bias: keep p(B) < 1/2 p(P) and p(AK) < 1/2 p(KP)
        p = {}
        for b in B: p[b] = Fraction(rng.randint(0, 2))
        for a in AK: p[a] = Fraction(rng.randint(0, 1))
        for r in R0: p[r] = Fraction(rng.randint(2, 6))
        for s in S0: p[s] = Fraction(rng.randint(2, 6))
        tot = sum(p.values())
        if tot == 0: continue
        pB = sum(p[b] for b in B)
        pKP = sum(p[v] for v in KP)
        pAK = sum(p[v] for v in AK)
        pR0 = sum(p[v] for v in R0)
        if pB * 2 >= tot or pAK * 2 >= pKP: continue
        if len(U_B) == 0 and pAK >= pR0: continue
        Y_cand = [v for v in KP if not any(v in adj[b] for b in B)]
        if any((R0 | S0).issubset(closed_out1(adj, {y})) for y in Y_cand): continue

        qks, _ = get_all_qks_alpha2(n, adj)
        av = [q for q in qks if z0 not in q]
        hit = [q for q in qks if z0 in q]
        assert av
        bav_q = max(av, key=lambda q: sum(p[v] for v in closed_out1(adj, q) if v != z0))
        bav = sum(p[v] for v in closed_out1(adj, bav_q) if v != z0)
        if hit:
            bhit_q = max(hit, key=lambda q: sum(p[v] for v in closed_out1(adj, q) if v != z0))
            bhit = sum(p[v] for v in closed_out1(adj, bhit_q) if v != z0)
        else:
            bhit = Fraction(-1)
        ms = max(bav, (bav + bhit) / 2)
        assert ms * 2 >= tot
        # Verify Phi >= 0 at m(z0)=0 and m(z0)=10^6
        for m_val in [Fraction(0), Fraction(10**6)]:
            if bav * 2 >= tot:
                phi = 2 * bav - tot + m_val
            else:
                phi = bav + bhit - tot
            assert phi >= 0
        if ms / tot < min_ratio:
            min_ratio = ms / tot
        adv_checked += 1
    print(f"  [2.2] Theorem 2.A/2.C Strict Outside-(a)-(d) Exact Fraction Lifts: "
          f"{adv_checked}/{adv_checked} PASS (0 fails, min M-safe ratio = {min_ratio} = {float(min_ratio):.6f})\n")

# ============================================================
# SUITE 3: Target 3 — Directed-1-Degeneracy & Degree-1/Sink-Part Lifts
# ============================================================
def directed_1_degenerate_2dicol(n, adj):
    """
    Constructive 5-line proof of Theorem 4.1:
    Peel vertices with min(d^+_H(v), d^-_H(v)) <= 1, then greedily 2-dicolor in reverse.
    """
    rem = set(range(n))
    stack = []
    while rem:
        chosen = None
        for v in rem:
            dp = sum(1 for w in adj[v] if w in rem)
            dm = sum(1 for u in rem if v in adj[u])
            if min(dp, dm) <= 1:
                chosen = (v, dp <= 1)
                break
        assert chosen is not None, "Digraph is not directed-1-degenerate!"
        v, is_out = chosen
        rem.remove(v)
        stack.append((v, is_out))
    V1, V2 = set(), set()
    while stack:
        v, is_out = stack.pop()
        if is_out:
            if not (adj[v] & V1):
                V1.add(v)
            else:
                assert not (adj[v] & V2)
                V2.add(v)
        else:
            in_v = {u for u in (V1 | V2) if v in adj[u]}
            if not (in_v & V1):
                V1.add(v)
            else:
                assert not (in_v & V2)
                V2.add(v)
    assert is_acyclic_induced(adj, V1) and is_acyclic_induced(adj, V2)
    return V1, V2

def build_H8():
    qr = {1, 2, 4}
    adj = [set() for _ in range(8)]
    for i in range(7):
        for d in qr:
            adj[i].add((i + d) % 7)
    adj[0].add(7)
    adj[7].update([3, 5, 6])
    return 8, adj

def lift_digon_outdeg1(nH, H_adj, Q1, Q2, w, in_v):
    """Constructive 5-line proof of Theorem 4.2(a): d^+(v)=1 with digon v <-> w."""
    n = nH + 1
    v = nH
    adj = [set(s) for s in H_adj] + [{w}]
    assert w in in_v
    for u in in_v:
        adj[u].add(v)
    c1 = closed_out1(H_adj, Q1)
    c2 = closed_out1(H_adj, Q2)
    q1_2cov = bool(in_v & c1)
    q2_2cov = bool(in_v & c2)
    q1_1cov = bool(in_v & Q1)
    q2_1cov = bool(in_v & Q2)
    if q1_2cov and q2_2cov:
        if q1_1cov or q2_1cov:
            res = (Q1, Q2)
        else:
            res = (Q1 | {v}, Q2)
    elif not q1_2cov:
        res = (Q1 | {v}, Q2)
    else:
        res = (Q1, Q2 | {v})
    assert is_strong_p_pair(n, adj, res[0], res[1])
    return adj, res

def lift_2dicol_sink_part(nH, H_adj, Q1H, Q2H, nR, R_adj, U1, U2, cross_H_to_R):
    """
    Constructive proof of Theorem 4.2(b): Universal 2-Dicolorable Sink-Part Strong-P Lift
    via the 6-vertex 2-dicolorable gadget G6* + Theorem B.
    """
    n = nH + nR
    D_adj = [set(s) for s in H_adj] + [set() for _ in range(nR)]
    for u in range(nR):
        for v in R_adj[u]:
            D_adj[nH + u].add(nH + v)
    for u, r in cross_H_to_R:
        D_adj[u].add(nH + r)
    assert is_sf(n, D_adj)

    # Compute R1, R2, S1, S2 in 0..nR-1
    N1H = closed_out1(H_adj, Q1H) - Q1H
    N2H = closed_out1(H_adj, Q2H) - Q2H
    R1 = {r for u, r in cross_H_to_R if u in Q1H}
    R2 = {r for u, r in cross_H_to_R if u in Q2H}
    S1 = {r for u, r in cross_H_to_R if u in N1H}
    S2 = {r for u, r in cross_H_to_R if u in N2H}

    # Build auxiliary digraph D_tilde on G6* (indices 0..5) U R (indices 6..6+nR-1)
    # 0=h1, 1=a2, 2=x1 (in V2), 3=h2, 4=a1, 5=x2 (in V1)
    h1, a2, x1, h2, a1, x2 = 0, 1, 2, 3, 4, 5
    nt = 6 + nR
    T_adj = [set() for _ in range(nt)]
    T_adj[h1].update([a2, x1])
    T_adj[h2].update([a1, x2])
    T_adj[a1].add(h1)
    T_adj[a2].update([h2, a1, x2])
    for r in R1: T_adj[h1].add(6 + r)
    for r in S1: T_adj[x1].add(6 + r)
    for r in R2: T_adj[h2].add(6 + r)
    for r in S2: T_adj[x2].add(6 + r)
    for u in range(nR):
        for v in R_adj[u]:
            T_adj[6 + u].add(6 + v)

    V1_init = {h2, a1, x2} | {6 + u for u in U1}
    V2_init = {h1, a2, x1} | {6 + u for u in U2}
    TQ1, TQ2, _ = theorem_b_strong_p(nt, T_adj, V1_init, V2_init)
    assert TQ1 & {0, 1, 2, 3, 4, 5} == {h1}
    assert TQ2 & {0, 1, 2, 3, 4, 5} == {h2}
    A1 = {nH + (v - 6) for v in TQ1 if v >= 6}
    A2 = {nH + (v - 6) for v in TQ2 if v >= 6}
    Q1D = Q1H | A1
    Q2D = Q2H | A2
    assert is_strong_p_pair(n, D_adj, Q1D, Q2D)
    return D_adj, (Q1D, Q2D)

def run_suite_3():
    print("=== SUITE 3: Target 3 — Directed-1-Degeneracy & Degree-1 / Sink-Part Strong-P Lifts ===")
    rng = random.Random(24203)

    # 3.1 Theorem 4.1 (Directed-1-Degenerate Universal Strong-P & SQK): 160 adversarial arbitrary-degree digraphs
    # Construct by reverse-peeling: start from a small base (digon or C3), repeatedly add a vertex
    # with either d^+(v) <= 1 (and arbitrary large in-degree, incl. digons) or d^-(v) <= 1 (and arbitrary large out-degree)!
    t41_checked = 0
    max_deg_seen = 0
    for trial in range(160):
        n = rng.randint(5, 16)
        adj = [set() for _ in range(n)]
        # Base on {0, 1, 2}: either C3 or K2<-> + sink/etc.
        if trial % 3 == 0:
            adj[0].add(1); adj[1].add(2); adj[2].add(0)
        elif trial % 3 == 1:
            adj[0].add(1); adj[1].add(0); adj[0].add(2); adj[2].add(1)
        else:
            # Disconnected / non-SC base
            adj[0].add(1); adj[1].add(0); adj[1].add(2)
        for v in range(3, n):
            if rng.random() < 0.5:
                # d^+_prefix(v) <= 1, arbitrary in-neighbors (including digons and high in-degree!)
                if rng.random() < 0.85:
                    w = rng.randrange(v)
                    adj[v].add(w)
                in_cands = [u for u in range(v) if rng.random() < 0.55]
                if not in_cands:
                    in_cands = [rng.randrange(v)]
                for u in in_cands:
                    adj[u].add(v)
            else:
                # d^-_prefix(v) = 1, arbitrary out-neighbors (high out-degree + possible digon!)
                u = rng.randrange(v)
                adj[u].add(v)
                for w in range(v):
                    if rng.random() < 0.55:
                        adj[v].add(w)
        # Make sure source-free (vertex 2 in disconnected base already has in-deg 1)
        assert is_sf(n, adj)
        V1, V2 = directed_1_degenerate_2dicol(n, adj)
        Q1, Q2, steps = theorem_b_strong_p(n, adj, V1, V2)
        assert 2 * min(len(Q1), len(Q2)) <= n
        max_deg_seen = max(max_deg_seen, max(len(adj[u]) for u in range(n)))
        t41_checked += 1
    # Also verify K3<-> sharpness witness for Corollary 3 (digon-free is load-bearing)
    K3_bidir = [{1, 2}, {0, 2}, {0, 1}]
    assert not has_strong_p_exact(3, K3_bidir)[0]
    print(f"  [3.1] Theorem 4.1 (Directed-1-Degenerate Universal Strong-P & SQK): "
          f"{t41_checked}/{t41_checked} constructive Theorem B runs (max d^+={max_deg_seen}, digons/sinks/non-SC) "
          f"+ K3<-> Cor 3 sharpness — PASS")

    # 3.2 Theorem 4.2(a) (Digon-Out-Degree-1 Strong-P Lift): 80 lifts on non-2-dicolorable Strong-P bases!
    nH8, H8 = build_H8()
    Q1_H8, Q2_H8 = {0}, {7}
    assert is_strong_p_pair(nH8, H8, Q1_H8, Q2_H8)
    # Also K3<-> + vertex 3 (4v non-2-dicolorable Strong-P base)
    H4 = [{1, 2, 3}, {0, 2}, {0, 1}, {1, 2}]
    Q1_H4, Q2_H4 = {0}, {3}
    assert is_strong_p_pair(4, H4, Q1_H4, Q2_H4)
    t42a_checked = 0
    for base_n, base_adj, bQ1, bQ2 in [(nH8, H8, Q1_H8, Q2_H8), (4, H4, Q1_H4, Q2_H4)]:
        for _ in range(40):
            w = rng.randrange(base_n)
            in_v = {w} | {u for u in range(base_n) if rng.random() < 0.4}
            lift_digon_outdeg1(base_n, base_adj, bQ1, bQ2, w, in_v)
            t42a_checked += 1
    print(f"  [3.2] Theorem 4.2(a) (Universal Digon-Out-Degree-1 Strong-P Lift): "
          f"{t42a_checked}/{t42a_checked} constructive lifts on non-2-dicolorable bases — PASS")

    # 3.3 Theorem 4.2(b) (Universal 2-Dicolorable Sink-Part Strong-P Lift via G6* + Thm B): 80 lifts!
    t42b_checked = 0
    for base_n, base_adj, bQ1, bQ2 in [(nH8, H8, Q1_H8, Q2_H8), (4, H4, Q1_H4, Q2_H4)]:
        for _ in range(40):
            nR = rng.randint(2, 7)
            split = rng.randint(1, nR - 1)
            U1 = set(range(split))
            U2 = set(range(split, nR))
            R_adj = [set() for _ in range(nR)]
            for u in range(split):
                for v in range(u + 1, split):
                    if rng.random() < 0.5: R_adj[u].add(v)
            for u in range(split, nR):
                for v in range(u + 1, nR):
                    if rng.random() < 0.5: R_adj[u].add(v)
            for u in U1:
                for v in U2:
                    if rng.random() < 0.45: R_adj[u].add(v)
                    if rng.random() < 0.45: R_adj[v].add(u)
            cross = []
            for u in range(base_n):
                for r in range(nR):
                    if rng.random() < 0.25:
                        cross.append((u, r))
            # Ensure every source of D[R] gets at least one in-arc from H
            in_R = set().union(*R_adj) if R_adj else set()
            in_cross = {r for _, r in cross}
            for r in range(nR):
                if r not in in_R and r not in in_cross:
                    cross.append((rng.randrange(base_n), r))
            lift_2dicol_sink_part(base_n, base_adj, bQ1, bQ2, nR, R_adj, U1, U2, cross)
            t42b_checked += 1
    print(f"  [3.3] Theorem 4.2(b) (Universal 2-Dicolorable Sink-Part Lift via G6* + Thm B): "
          f"{t42b_checked}/{t42b_checked} constructive lifts on non-2-dicolorable bases — PASS")

    # 3.4 Theorem 4.2(c) Sharp 9-vertex Refutations W9_Deg1_NoSP & W9_Dm1Dig_NoSP
    # W9_Deg1_NoSP: H8 + vertex 8 with 0 -> 8 -> 7 (oriented, d^+(8)=1, d^-(8)=1, 0 digons)
    W9_deg1 = [set(s) for s in H8] + [{7}]
    W9_deg1[0].add(8)
    assert is_sf(9, W9_deg1)
    assert all(u not in W9_deg1[v] for u in range(9) for v in W9_deg1[u])  # oriented
    assert not has_strong_p_exact(9, W9_deg1)[0]

    # W9_Dm1Dig_NoSP: H8 + vertex 8 with 0 <-> 8, 8 -> 7 (d^-(8)=1 with digon)
    W9_dm1dig = [set(s) for s in H8] + [{0, 7}]
    W9_dm1dig[0].add(8)
    assert is_sf(9, W9_dm1dig)
    assert not has_strong_p_exact(9, W9_dm1dig)[0]
    print(f"  [3.4] Theorem 4.2(c) Sharp 9v Refutations verified: W9_Deg1_NoSP (oriented, d^+=d^-=1, 0 SP) "
          f"& W9_Dm1Dig_NoSP (d^-=1 digon, 0 SP) — PASS\n")

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("ALL SQK LANE 242 EXACT INTEGER / FRACTION VERIFICATION SUITES PASSED (EXIT 0).")
