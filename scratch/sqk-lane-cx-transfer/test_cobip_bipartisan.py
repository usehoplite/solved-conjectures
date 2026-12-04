#!/usr/bin/env python3
"""
Test explicit Bipartisan-T(x) two-stage construction for FH on strong-in-domination-free
co-bipartite digraphs, and dissect its exact failure/success modes.
"""
from fractions import Fraction
import random
from exact_lp_dissect import build_digraph, check_props, npp, enum_qks, cov1, exact_simplex_max, solve_fh

def bipartisan_dist(n, out, subset):
    S = sorted(subset)
    k = len(S)
    if k == 0:
        return {}
    if k == 1:
        return {S[0]: Fraction(1)}
    c = [Fraction(1)] + [Fraction(0)] * k
    A = []
    b = []
    A.append([Fraction(0)] + [Fraction(1)] * k); b.append(Fraction(1))
    A.append([Fraction(0)] + [Fraction(-1)] * k); b.append(Fraction(-1))
    for v in S:
        row = [Fraction(1)] + [Fraction(-1) if (u == v or v in out[u]) else Fraction(0) for u in S]
        A.append(row); b.append(Fraction(0))
    val, sol, _ = exact_simplex_max(c, A, b)
    assert val >= Fraction(1, 2), f"Not semicomplete? val={val}"
    return {S[i]: sol[1 + i] for i in range(k) if sol[1 + i] > 0}

def random_indomfree_cobip(n1, n2, p_cross, rng):
    n = n1 + n2
    for _ in range(500):
        arcs = []
        for u in range(n1):
            for v in range(u+1, n1):
                if rng.random() < 0.5: arcs.append((u, v))
                else: arcs.append((v, u))
        for u in range(n1, n):
            for v in range(u+1, n):
                if rng.random() < 0.5: arcs.append((u, v))
                else: arcs.append((v, u))
        for u in range(n1):
            for v in range(n1, n):
                if rng.random() < p_cross:
                    if rng.random() < 0.5: arcs.append((u, v))
                    else: arcs.append((v, u))
        _, out, inn = build_digraph(n, arcs)
        pr = check_props(n, out, inn)
        if pr['sf'] and pr['strong_if']:
            return n, out, inn, arcs
    return None

def test_two_stage_bipartisan(n, out, inn, S1, S2, qks):
    qk_set = set(qks)
    mus = [{} for _ in range(n)]
    fallback_reasons = []
    for x in range(n):
        same = S1 if x in S1 else S2
        opp = S2 if x in S1 else S1
        Bx = inn[x] - npp(n, out, x)
        Mx = set(range(n)) - {x} - out[x] - inn[x]
        Tx = Mx | (Bx & opp)
        if len(Bx & same) > 0:
            fallback_reasons.append((x, "same_side_blocker", sorted(Bx & same)))
        if len(Tx) == 0:
            if frozenset([x]) in qk_set:
                mus[x][frozenset([x])] = Fraction(1)
                continue
            else:
                fallback_reasons.append((x, "empty_Tx_not_king", sorted(Bx)))
                return None, fallback_reasons
        pi = bipartisan_dist(n, out, Tx)
        for v, pv in pi.items():
            if v in Mx:
                Q = frozenset([x, v])
                if Q in qk_set:
                    mus[x][Q] = mus[x].get(Q, Fraction(0)) + pv
                else:
                    fallback_reasons.append((x, f"xv_not_qk({x},{v})", sorted(Bx & same)))
                    return None, fallback_reasons
            else:
                if frozenset([v]) in qk_set:
                    Q = frozenset([v])
                    mus[x][Q] = mus[x].get(Q, Fraction(0)) + pv
                else:
                    Mv = set(range(n)) - {v} - out[v] - inn[v]
                    valid_u = [u for u in Mv if frozenset([v, u]) in qk_set]
                    if not valid_u:
                        fallback_reasons.append((x, f"v_no_Mv_ext({v})", []))
                        return None, fallback_reasons
                    pi2 = bipartisan_dist(n, out, valid_u)
                    for u, pu in pi2.items():
                        Q = frozenset([v, u])
                        mus[x][Q] = mus[x].get(Q, Fraction(0)) + pv * pu
    min_pair = Fraction(10)
    worst_pair = None
    for x in range(n):
        for y in range(x + 1, n):
            pxy = sum(p for Q, p in mus[x].items() if y in cov1(out, Q))
            pyx = sum(p for Q, p in mus[y].items() if x in cov1(out, Q))
            if pxy + pyx < min_pair:
                min_pair = pxy + pyx
                worst_pair = (x, y, pxy, pyx)
    return (min_pair, worst_pair), fallback_reasons

if __name__ == "__main__":
    arcs_g11 = [
        (0,1), (0,2), (0,3), (10,0),
        (1,2), (2,3), (3,1),
        (1,10), (2,10), (3,10),
        (4,5), (5,6), (6,4),
        (7,8), (8,9), (9,7),
        (7,4), (8,5), (9,6),
        (4,8), (5,9), (6,7),
        (4,9), (5,7), (6,8),
        (4,0), (5,0), (6,0),
        (1,7), (2,8), (3,9),
        (10,4), (10,5), (10,6),
    ]
    n, out, inn = build_digraph(11, arcs_g11)
    qks = enum_qks(n, out, inn)
    res, fb = test_two_stage_bipartisan(n, out, inn, {0,1,2,3,10}, {4,5,6,7,8,9}, qks)
    print("G11_cobip_empty_1cov two-stage bipartisan:", res, "fallback:", fb)

    rng = random.Random(2026)
    stats = {"total": 0, "built": 0, "ge1": 0, "lt1": 0, "fb_same": 0, "fb_other": 0}
    worst_lt1 = None
    for trial in range(120):
        n1 = rng.choice([4, 5])
        n2 = rng.choice([4, 5])
        p_c = rng.choice([0.25, 0.4, 0.55])
        g = random_indomfree_cobip(n1, n2, p_c, rng)
        if g is None: continue
        n, out, inn, arcs = g
        qks = enum_qks(n, out, inn)
        stats["total"] += 1
        res, fb = test_two_stage_bipartisan(n, out, inn, set(range(n1)), set(range(n1, n)), qks)
        if res is None:
            if any(r[1] == "same_side_blocker" for r in fb):
                stats["fb_same"] += 1
            else:
                stats["fb_other"] += 1
                print("  other fb:", fb[:3])
        else:
            stats["built"] += 1
            min_p, wp = res
            if min_p >= 1:
                stats["ge1"] += 1
            else:
                stats["lt1"] += 1
                if worst_lt1 is None or min_p < worst_lt1[0]:
                    worst_lt1 = (min_p, wp, n1, n2, arcs)
    print("Random strong-indom-free co-bip stats:", stats)
    if worst_lt1:
        print("Worst <1 for two-stage bipartisan:", worst_lt1[0], worst_lt1[1])
