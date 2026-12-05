#!/usr/bin/env python3
"""Test the W_cross bug in Case 1 of Theorem 1.2 and check possible repairs."""

def make_graph(n, arcs):
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v
        out_n[u].add(v)
        in_n[v].add(u)
    return n, out_n, in_n

def get_A_S_U(n, out_n, in_n, x):
    A = {x} | out_n[x]
    S = {w for w in range(n) if w not in A and in_n[w].issubset(A)}
    AS = A | S
    U = {w for w in range(n) if w not in AS and in_n[w].issubset(AS)}
    return A, S, U

def is_qk(n, out_n, Q):
    Q = set(Q)
    for u in Q:
        if out_n[u] & Q:
            return False, "not independent"
    c1 = set(Q)
    for u in Q:
        c1 |= out_n[u]
    c2 = set(c1)
    for u in c1:
        c2 |= out_n[u]
    if len(c2) != n:
        return False, f"uncovered: {sorted(set(range(n)) - c2)}"
    return True, "ok"

def nif_peel(out_n, in_n, verts):
    H = set(verts)
    I, J, W = set(), set(), set()
    while True:
        srcs = [u for u in H if not (in_n[u] & H)]
        if not srcs:
            break
        non_iso = [u for u in srcs if (out_n[u] & H)]
        if non_iso:
            u = min(non_iso)
            I.add(u)
            nbrs = out_n[u] & H
            J |= nbrs
            H -= ({u} | nbrs)
        else:
            W |= set(srcs)
            H -= set(srcs)
    return I, J, W, H

def exact_thm12_check(n, out_n, in_n, v, s1, mode="delete_Snew"):
    """Run Lift 1 (S_both-kept) and Lift 2 (S_both-dropped) under different modes."""
    Av, Sv, Uv = get_A_S_U(n, out_n, in_n, v)
    As1, Ss1, Us1 = get_A_S_U(n, out_n, in_n, s1)
    assert s1 in Sv
    S_both = Sv & Ss1
    S_only = (Sv - {s1}) - S_both
    S_new = (Ss1 - Av) - S_both
    # Lift 1 (S_both-kept): seed = Sv
    # Lift 2 (S_both-dropped): seed = Sv - S_both
    results = []
    for name, seed in [("kept", Sv), ("dropped", Sv - S_both)]:
        N_seed = set()
        for x in seed:
            N_seed |= out_n[x]
        if mode == "delete_Snew":
            B = Av | Sv | N_seed | S_new
        elif mode == "keep_Snew":
            B = Av | Sv | N_seed
        else:
            raise ValueError(mode)
        I, J, W, R = nif_peel(out_n, in_n, set(range(n)) - B)
        # Check 2-coverage of W by seed | I
        c1_part = set(seed) | set(I)
        for x in list(c1_part):
            c1_part |= out_n[x]
        c2_part = set(c1_part)
        for x in list(c1_part):
            c2_part |= out_n[x]
        W_bad_part = {w for w in W if w not in c2_part}
        # Also check W_bad if v IS included
        c1_v = c1_part | Av
        c2_v = set(c1_v)
        for x in list(c1_v):
            c2_v |= out_n[x]
        W_bad_with_v = {w for w in W if w not in c2_v}
        W_cross = W_bad_part - W_bad_with_v
        results.append((name, I, J, W, R, W_bad_part, W_bad_with_v, W_cross))
    return results

# Test D_9
arcs = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (1, 6), (4, 6), (6, 0),
    (1, 7), (4, 7), (7, 0),
    (1, 8), (4, 8), (8, 0),
]
n, out_n, in_n = make_graph(9, arcs)
print("=== D_9: mode=delete_Snew ===")
for res in exact_thm12_check(n, out_n, in_n, 0, 2, "delete_Snew"):
    name, I, J, W, R, Wbp, Wbv, Wc = res
    print(f"  {name}: I={sorted(I)} J={sorted(J)} W={sorted(W)} R={sorted(R)} | W_bad_part={sorted(Wbp)} W_bad_with_v={sorted(Wbv)} W_cross={sorted(Wc)}")

# Test D_9 with mode=keep_Snew
print("=== D_9: mode=keep_Snew ===")
for res in exact_thm12_check(n, out_n, in_n, 0, 2, "keep_Snew"):
    name, I, J, W, R, Wbp, Wbv, Wc = res
    print(f"  {name}: I={sorted(I)} J={sorted(J)} W={sorted(W)} R={sorted(R)} | W_bad_part={sorted(Wbp)} W_bad_with_v={sorted(Wbv)} W_cross={sorted(Wc)}")

# Wait: check if ANY vertex in W_bad_with_v can fail to be in U_s1!
# Let's test 500 random SF digraphs to see how often W_cross != empty occurs in delete_Snew!
import random
rng = random.Random(42)
wcross_hits = 0
case1_wcross_hits = 0
size_fails_delete = 0
qk_fails_with_v_rule = 0
total_pairs = 0
for trial in range(500):
    nn = rng.randint(5, 10)
    p = rng.uniform(0.15, 0.45)
    aa = []
    for i in range(nn):
        for j in range(nn):
            if i != j and rng.random() < p:
                aa.append((i, j))
    # ensure SF and sink-free
    _, on, inn = make_graph(nn, aa)
    for i in range(nn):
        if not inn[i]:
            j = rng.choice([x for x in range(nn) if x != i])
            on[j].add(i); inn[i].add(j)
        if not on[i]:
            j = rng.choice([x for x in range(nn) if x != i])
            on[i].add(j); inn[j].add(i)
    f = {}
    for u in range(nn):
        A, S, U = get_A_S_U(nn, on, inn, u)
        f[u] = len(S) - len(U)
    fmin = min(f.values())
    for v in range(nn):
        if f[v] != fmin:
            continue
        Av, Sv, Uv = get_A_S_U(nn, on, inn, v)
        for s1 in Sv:
            total_pairs += 1
            res_list = exact_thm12_check(nn, on, inn, v, s1, "delete_Snew")
            for name, I, J, W, R, Wbp, Wbv, Wc in res_list:
                if Wc:
                    wcross_hits += 1
                    # Check if seed | I | Wbv hits N^-(v) (Case 1!)
                    seed = Sv if name == "kept" else (Sv - (Sv & get_A_S_U(nn, on, inn, s1)[1]))
                    Qpart_v = seed | I | Wbv
                    if Qpart_v & inn[v]:
                        case1_wcross_hits += 1
                        # Check if R is empty and Qpart_v fails to be a QK!
                        if not R:
                            ok, msg = is_qk(nn, on, Qpart_v)
                            if not ok:
                                qk_fails_with_v_rule += 1
print(f"\nRandom 500 SF sink-free digraphs ({total_pairs} min (v,s1) pairs):")
print(f"  W_cross != empty: {wcross_hits}")
print(f"  Case 1 with W_cross != empty: {case1_wcross_hits}")
print(f"  Q_part (using W_bad_with_v) FAILS QK check (R=empty): {qk_fails_with_v_rule}")
