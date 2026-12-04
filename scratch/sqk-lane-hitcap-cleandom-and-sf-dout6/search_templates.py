#!/usr/bin/env python3
"""
Search over k-cyclic block-template oriented sink-free digraphs:
Each block c in Z_k has T vertex types; type t has multiplicity mult[t] (1 for hubs/guards, L for leaves).
Arcs are specified by a directed template between (0, t1) -> (dc, t2) for dc in {0, 1, ..., k-1},
where for dc=0 and t1=t2 no self-loops (and no digons: if (0,t1)->(dc,t2) then not (0,t2)->(-dc,t1)).
Wait: for distinct vertices of the same type (mult[t] > 1), we also allow intra-type arcs or no intra-type arcs (independent set).
"""
import random
import sys
sys.path.insert(0, "scratch/sqk-lane-hitcap-cleandom-and-sf-dout6")
from audit_l165 import greedy_peel

def build_from_template(k, mults, edges):
    """
    mults: list of multiplicities for T types
    edges: set of (t1, dc, t2) meaning all vertices of (c, t1) -> all vertices of ((c+dc)%k, t2)
           (if dc==0 and t1==t2, disallowed to keep oriented/loopless)
    """
    T = len(mults)
    # Check orientation: no (t1, dc, t2) and (t2, (-dc)%k, t1)
    for (t1, dc, t2) in edges:
        assert not (dc == 0 and t1 == t2)
        assert (t2, (-dc) % k, t1) not in edges, f"digon {(t1, dc, t2)}"
    idx = {}
    cnt = 0
    reps = []
    for c in range(k):
        for t in range(T):
            for r in range(mults[t]):
                idx[(c, t, r)] = cnt
                if c == 0 and r == 0:
                    reps.append((t, cnt))
                cnt += 1
    out = [set() for _ in range(cnt)]
    in_adj = [set() for _ in range(cnt)]
    for c in range(k):
        for (t1, dc, t2) in edges:
            c2 = (c + dc) % k
            for r1 in range(mults[t1]):
                u = idx[(c, t1, r1)]
                for r2 in range(mults[t2]):
                    v = idx[(c2, t2, r2)]
                    out[u].add(v)
                    in_adj[v].add(u)
    return cnt, out, in_adj, reps

def eval_template(k, mults, edges):
    n, out, in_adj, reps = build_from_template(k, mults, edges)
    e = 1 if n % 2 == 0 else 0
    score = 0
    thm21_pen = 0
    hit_pen = 0
    cd_pen = 0
    sf_pen = 0
    sink_pen = 0
    for t, v in reps:
        if not in_adj[v]:
            sf_pen += 100
        if not out[v]:
            sink_pen += 100
            continue
        for mode in ("min", "max"):
            res = greedy_peel(n, out, in_adj, {v}, mode)
            margin = len(res["S_rem"]) - (len(out[v]) + 2 + e + (len(res["P0"]) - len(res["Q0"])) + len(res["I_cov"]))
            if margin < 0:
                thm21_pen += -margin
            if not (in_adj[v] & (res["Q0"] | res["R_sf"])):
                hit_pen += 20
            cov = set()
            for x in res["S_iso_all"]:
                cov |= out[x]
            if out[v] <= cov:
                cd_pen += 20
    score = sf_pen + sink_pen + thm21_pen + hit_pen + cd_pen
    return score, (thm21_pen, hit_pen, cd_pen, sf_pen, sink_pen), n

def sa_template(k, mults, restarts=10, steps=1500, seed=1):
    rng = random.Random(seed)
    T = len(mults)
    # Canonical pairs of opposite directed template edges
    pairs = []
    seen = set()
    for t1 in range(T):
        for dc in range(k):
            for t2 in range(T):
                if dc == 0 and t1 == t2:
                    continue
                if (t1, dc, t2) in seen:
                    continue
                opp = (t2, (-dc) % k, t1)
                if opp == (t1, dc, t2):
                    continue  # self-opposite (e.g. k even, dc=k/2, t1=t2) -> would create digon if included
                seen.add((t1, dc, t2))
                seen.add(opp)
                pairs.append(((t1, dc, t2), opp))

    best_score = 10**9
    best_info = None
    best_edges = None
    for r in range(restarts):
        state = [rng.choice([0, 0, 1, 2]) for _ in pairs]
        edges = set()
        for i, st in enumerate(state):
            if st == 1: edges.add(pairs[i][0])
            elif st == 2: edges.add(pairs[i][1])
        cur, info, n = eval_template(k, mults, edges)
        if cur < best_score:
            best_score, best_info, best_edges = cur, info, set(edges)
        for s in range(steps):
            if cur == 0:
                break
            Temp = 10.0 * ((0.1 / 10.0) ** (s / steps))
            i = rng.randrange(len(pairs))
            old_st = state[i]
            new_st = (old_st + rng.choice([1, 2])) % 3
            if old_st == 1: edges.remove(pairs[i][0])
            elif old_st == 2: edges.remove(pairs[i][1])
            if new_st == 1: edges.add(pairs[i][0])
            elif new_st == 2: edges.add(pairs[i][1])
            nxt, nxt_info, n = eval_template(k, mults, edges)
            diff = nxt - cur
            if diff <= 0 or rng.random() < (2.718281828 ** (-diff / Temp)):
                state[i] = new_st
                cur, info = nxt, nxt_info
                if cur < best_score:
                    best_score, best_info, best_edges = cur, info, set(edges)
            else:
                if new_st == 1: edges.remove(pairs[i][0])
                elif new_st == 2: edges.remove(pairs[i][1])
                if old_st == 1: edges.add(pairs[i][0])
                elif old_st == 2: edges.add(pairs[i][1])
        if best_score == 0:
            break
    print(f"k={k} mults={mults} (n={k*sum(mults)}): best={best_score} info(21+,hit,cd,sf,sink)={best_info}")
    if best_score == 0:
        print("  WITNESS EDGES:", sorted(best_edges))
    return best_score, best_edges

for cfg in [
    (3, [1, 1, 1, 5, 5]),
    (3, [1, 1, 1, 1, 6]),
    (3, [1, 1, 1, 4, 4, 4]),
    (3, [1, 1, 1, 1, 5, 5]),
    (4, [1, 1, 1, 5, 5]),
]:
    sa_template(cfg[0], cfg[1], restarts=6, steps=600, seed=42)
