#!/usr/bin/env python3
"""Diagnostic script: test D_9 and variants on Repaired Theorem 1.2 lifts."""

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

# Build D_9: 0->1->2->3->4->5->0, plus w=6,7,8 with 1->w, 4->w, w->0
arcs = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (1, 6), (4, 6), (6, 0),
    (1, 7), (4, 7), (7, 0),
    (1, 8), (4, 8), (8, 0),
]
n, out_n, in_n = make_graph(9, arcs)
assert all(len(in_n[u]) >= 1 for u in range(n)), "not SF"
assert all(len(out_n[u]) >= 1 for u in range(n)), "not sink-free"

print("=== D_9 Analysis ===")
f_vals = {}
for u in range(n):
    A, S, U = get_A_S_U(n, out_n, in_n, u)
    f_vals[u] = len(S) - len(U)
    print(f"u={u}: A={sorted(A)}, S={sorted(S)}, U={sorted(U)}, f(u)={f_vals[u]}")

print(f"min f = {min(f_vals.values())}, minimizers = {[u for u, fv in f_vals.items() if fv == min(f_vals.values())]}")

# Check ALL independent QKs of D_9 containing s1=2 and avoiding S_new={4}
qks_with_2_no_4 = []
for mask in range(1 << n):
    Q = {u for u in range(n) if (mask >> u) & 1}
    if 2 in Q and 4 not in Q:
        ok, _ = is_qk(n, out_n, Q)
        if ok:
            qks_with_2_no_4.append(sorted(Q))
print("All QKs of D_9 with 2 in Q and 4 not in Q:", qks_with_2_no_4)

A0, S0, U0 = get_A_S_U(n, out_n, in_n, 0)
A2, S2, U2 = get_A_S_U(n, out_n, in_n, 2)
B1 = A0 | A2 | S2
I1, J1, W1, R1 = nif_peel(out_n, in_n, set(range(n)) - B1)
print(f"Candidate (i) B1={sorted(B1)}: I1={sorted(I1)}, J1={sorted(J1)}, W1={sorted(W1)}, R1={sorted(R1)}")

B_no_Snew = A0 | A2
I2, J2, W2, R2 = nif_peel(out_n, in_n, set(range(n)) - B_no_Snew)
print(f"No-Snew B={sorted(B_no_Snew)}: I={sorted(I2)}, J={sorted(J2)}, W={sorted(W2)}, R={sorted(R2)}")
