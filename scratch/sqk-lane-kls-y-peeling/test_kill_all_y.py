#!/usr/bin/env python3
"""Test whether B1 + U_B back-arc gadget defeats ALL 8 KLS + Y-peeling candidates simultaneously."""
import sys
sys.path.insert(0, "scratch/sqk-lane-kls-y-peeling")
from test_gadgets import make_digraph, eval_all_candidates, is_qk, enum_qks

def build_kill_all_Y(s_sz=15, tA_each=8, tB_each=1, s_under_y1=False):
    # r = 0
    # Y = {1, 2} where y0 = 1 (hub), y1 = 2 (private out-neighbor of r so R0={r} is unique!)
    # Wait: make y0 -> y1 (acyclic in B!) and r -> y0, r -> y1.
    # Wait: if y0 -> y1, then {y0} is the UNIQUE QK of D[Y]!
    # U_A = {3, 4, 5} (C3: 3->4->5->3), y0 -> U_A, U_A -> r
    # U_B = {6, 7, 8} (C3: 6->7->8->6), y1 -> U_B (so U_B is at dist 2 from y0!), U_B -> r
    # S2' (size s_sz): y0 -> S2'
    # T_A (3 * tA_each): U_A[j] -> T_A[j]
    # T_B (3 * tB_each): U_B[j] -> T_B[j], AND T_B -> y0 (NOT y1, so R0={r} stays unique!)
    arcs = []
    r = 0
    y0, y1 = 1, 2
    UA = [3, 4, 5]
    UB = [6, 7, 8]
    cur = 9
    S2p = list(range(cur, cur + s_sz)); cur += s_sz
    TA = []
    for j in range(3):
        grp = list(range(cur, cur + tA_each)); cur += tA_each
        TA.append(grp)
    TB = []
    for j in range(3):
        grp = list(range(cur, cur + tB_each)); cur += tB_each
        TB.append(grp)
    n = cur

    arcs += [(r, y0), (r, y1), (y0, y1)]
    # UA = C3, y0 -> UA, UA -> r
    arcs += [(UA[0], UA[1]), (UA[1], UA[2]), (UA[2], UA[0])]
    for u in UA:
        arcs.append((y0, u))
        arcs.append((u, r))
    # UB = C3, y1 -> UB, UB -> r
    arcs += [(UB[0], UB[1]), (UB[1], UB[2]), (UB[2], UB[0])]
    for u in UB:
        arcs.append((y1, u))
        arcs.append((u, r))
    # S2'
    for s in S2p:
        arcs.append((y1 if s_under_y1 else y0, s))
    # TA
    for j in range(3):
        for t in TA[j]:
            arcs.append((UA[j], t))
    # TB and back-arcs TB -> y0
    for j in range(3):
        for t in TB[j]:
            arcs.append((UB[j], t))
            arcs.append((t, y0))

    n, out, inn = make_digraph(n, arcs)
    B = {r, y0, y1} | set(S2p) | {t for g in TA for t in g} | {t for g in TB for t in g}
    return n, out, inn, B

for s_under_y1 in (False, True):
    n, out, inn, B = build_kill_all_Y(15, 8, 1, s_under_y1=s_under_y1)
    res = eval_all_candidates(n, out, inn, B)
    print(f"\n[s=15, tA=8, s_under_y1={s_under_y1}]: {res}")
    qall = enum_qks(set(range(n)), out, inn)
    min_q = min(qall, key=len)
    print(f"  -> true min QK size = {len(min_q)}, Q = {sorted(min_q)}")
