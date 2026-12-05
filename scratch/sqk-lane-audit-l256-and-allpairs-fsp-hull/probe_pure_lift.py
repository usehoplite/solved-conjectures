#!/usr/bin/env python3
"""Probe Pure Lift from v (no S_new deletion) and W_cross repair on SF digraphs."""
import random

def make_graph(n, arcs):
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out_n[u].add(v)
            in_n[v].add(u)
    return n, out_n, in_n

def get_A_S_U(n, out_n, in_n, x):
    A = {x} | out_n[x]
    S = {w for w in range(n) if w not in A and in_n[w].issubset(A)}
    AS = A | S
    U = {w for w in range(n) if w not in AS and in_n[w].issubset(AS)}
    return A, S, U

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

def check_pure_lift_bound(n, out_n, in_n, v):
    """Compute exact worst-case 2|Q| - n for Pure Lift from v (assuming 2|Q_R| <= |R|)."""
    Av, Sv, Uv = get_A_S_U(n, out_n, in_n, v)
    N_Sv = set()
    for x in Sv:
        N_Sv |= out_n[x]
    B = Av | Sv | N_Sv
    I, J, W, R = nif_peel(out_n, in_n, set(range(n)) - B)
    # Guaranteed W_bad = empty!
    # Worst case: v is added (unless (Sv | I) hits N^-(v))
    v_forced_out = bool((Sv | I) & in_n[v])
    add_v = 0 if v_forced_out else 1
    # 2|Q| - n <= 2*(add_v + |Sv| + |I|) + |R| - n
    diff = 2 * (add_v + len(Sv) + len(I)) + len(R) - n
    return diff, len(Sv) - len(Uv), len(out_n[v]), v_forced_out

# Test 2000 random sink-free SF digraphs (sparse & dense, oriented & digons)
rng = random.Random(12345)
max_min_f_minus_d = -999
pure_lift_min_fails = 0
pure_lift_all_fails = 0
for trial in range(2000):
    nn = rng.randint(4, 12)
    p = rng.uniform(0.1, 0.5)
    aa = []
    for i in range(nn):
        for j in range(nn):
            if i != j and rng.random() < p:
                aa.append((i, j))
    _, on, inn = make_graph(nn, aa)
    for i in range(nn):
        if not inn[i]:
            j = rng.choice([x for x in range(nn) if x != i])
            on[j].add(i); inn[i].add(j)
        if not on[i]:
            j = rng.choice([x for x in range(nn) if x != i])
            on[i].add(j); inn[j].add(i)
    vals = []
    for v in range(nn):
        diff, fv, dv, vfo = check_pure_lift_bound(nn, on, inn, v)
        vals.append((fv, diff, dv, vfo, v))
    fmin = min(x[0] for x in vals)
    min_diffs = [x[1] for x in vals if x[0] == fmin]
    if all(d > 0 for d in min_diffs):
        pure_lift_min_fails += 1
    if all(x[1] > 0 for x in vals):
        pure_lift_all_fails += 1
    best_fmd = min(x[0] - x[2] for x in vals)
    if best_fmd > max_min_f_minus_d:
        max_min_f_minus_d = best_fmd

print(f"2000 random sink-free SF digraphs:")
print(f"  max over graphs of min_v (f(v) - d^+(v)) = {max_min_f_minus_d}")
print(f"  graphs where ALL f-minimizers fail Pure Lift (diff > 0): {pure_lift_min_fails}")
print(f"  graphs where ALL vertices fail Pure Lift (diff > 0): {pure_lift_all_fails}")

# Also test: what is the MAXIMUM possible f(v) - d^+(v) across ALL vertices of a sink-free SF digraph?
# Wait: on a C_3 blowup with parts (k, k, k), f(v) = k, d^+(v) = k, f(v) - d^+(v) = 0.
# What about a C_3 with one part of size 1, two parts of size k?
# A={0}, B={1..k}, C={k+1..2k}: A->B->C->A.
# u in A: d^+=k, S=C (k), U=empty => f(u)=k, f-d = 0.
# u in B: d^+=k, S=A (1), U=empty => f(u)=1, f-d = 1-k.
# u in C: d^+=1, S=B (k), U=empty => f(u)=k, f-d = k-1 > 0!
# Wait: for u in C, f(u) = k > 1 = d^+(u), but u is NOT a minimizer of f(u) - d^+(u)!
print("Done.")
