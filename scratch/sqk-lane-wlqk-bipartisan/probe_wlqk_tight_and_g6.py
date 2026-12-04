from fractions import Fraction
from itertools import permutations
import random
from exact_lp import (
    solve_max_min_game, enumerate_qks, cl_lift, out_closed, out_two_closed,
    compute_val_wlqk, compute_val_fsqk, compute_bipartisan,
    build_circulant, build_paley
)

def eval_strong_cl1_exact(n, adj, w):
    full = (1 << n) - 1
    best_v = Fraction(0)
    for v in range(n):
        rem = full & ~out_closed(n, adj, 1 << v)
        w_rem = sum(w[u] for u in range(n) if (rem >> u) & 1)
        worst_qp = Fraction(2)
        for Qp in enumerate_qks(n, adj, rem):
            dom_h = out_closed(n, adj, Qp) & rem
            w_dom_h = sum(w[u] for u in range(n) if (dom_h >> u) & 1)
            if w_dom_h * 2 >= w_rem:
                Q = cl_lift(n, adj, 1 << v, Qp)
                dom_d = out_closed(n, adj, Q)
                w_dom_d = sum(w[u] for u in range(n) if (dom_d >> u) & 1)
                if w_dom_d < worst_qp:
                    worst_qp = w_dom_d
        if worst_qp > best_v:
            best_v = worst_qp
    return best_v

print("=== 1. Strong 1-Step CL-Inductive WLQK on C_3, C_5, C_5(1,2), Paley_7, and Simplified G7_StrongCL1 ===")
for name, n, adj in [
    ("C_3", 3, build_circulant(3, [1])),
    ("C_4", 4, build_circulant(4, [1])),
    ("C_5", 5, build_circulant(5, [1])),
    ("C_5(1,2)", 5, build_circulant(5, [1, 2])),
    ("Paley_7", 7, build_paley(7)),
]:
    unif = [Fraction(1, n)] * n
    val_u = eval_strong_cl1_exact(n, adj, unif)
    # Also test 200 random weights to see if any fails
    rng = random.Random(100 + n)
    min_r = val_u
    for _ in range(200):
        raw = [rng.randint(1, 20) for _ in range(n)]
        s = sum(raw)
        w = [Fraction(x, s) for x in raw]
        v = eval_strong_cl1_exact(n, adj, w)
        if v < min_r:
            min_r = v
    print(f"  {name:10s}: Strong-CL1(unif)={val_u} ({float(val_u):.5f}), min over 200 rand w = {min_r} ({float(min_r):.5f})")

# Simplify G7_StrongCL1 weights to small integers!
adj7 = [12, 1, 82, 50, 33, 70, 9]
w7_init = [129, 118, 132, 197, 133, 177, 114]
best_small = None
for denom in range(7, 50):
    cand = [max(1, round(x * denom / 1000)) for x in w7_init]
    s = sum(cand)
    w = [Fraction(x, s) for x in cand]
    v = eval_strong_cl1_exact(7, adj7, w)
    if v < Fraction(1, 2):
        best_small = (cand, s, v)
        break
if best_small:
    print(f"  G7_StrongCL1 simplified small-integer w = {best_small[0]} / {best_small[1]}: exact Strong-CL1 = {best_small[2]} ({float(best_small[2]):.6f}) < 1/2!")
else:
    w = [Fraction(x, 1000) for x in w7_init]
    print(f"  G7_StrongCL1 original w/1000: exact Strong-CL1 = {eval_strong_cl1_exact(7, adj7, w)}")

print("\n=== 2. Exact val_WLQK, mu*, w* on Tightest & High-chi / High-alpha Digraphs ===")
def report_wlqk(name, n, adj):
    val, mu, w, qks = compute_val_wlqk(n, adj)
    supp = [(bin(qks[i]).count('1'), [v for v in range(n) if (qks[i] >> v) & 1], str(mu[i]))
            for i in range(len(qks)) if mu[i] > 0]
    print(f"  {name:22s} (n={n:2d}, |Q|={len(qks):4d}): val_WLQK = {str(val):8s} ({float(val):.5f}), |supp(mu*)|={len(supp)}")
    if len(supp) <= 12:
        print(f"     mu* = {supp}")
    else:
        print(f"     mu* (first 6) = {supp[:6]}")
    print(f"     w*  = {[str(x) for x in w]}")

# Paley_7[E_2, 1^6] (n=8, alpha=2) and Paley_7[E_3, 1^6] (n=9, alpha=3)
def lex_blowup_E(n0, adj0, k_copies):
    # Replace vertex 0 by E_{k_copies}
    n = n0 - 1 + k_copies
    adj = [0] * n
    def grp(v):
        return 0 if v < k_copies else v - k_copies + 1
    for u in range(n):
        for v in range(n):
            gu, gv = grp(u), grp(v)
            if gu != gv and ((adj0[gu] >> gv) & 1):
                adj[u] |= (1 << v)
    return n, adj

p7 = build_paley(7)
n8e, adj8e = lex_blowup_E(7, p7, 2)
n9e, adj9e = lex_blowup_E(7, p7, 3)
report_wlqk("Paley_7[E_2, 1^6]", n8e, adj8e)
report_wlqk("Paley_7[E_3, 1^6]", n9e, adj9e)
report_wlqk("C_9(1,2,3,4) reg T_9", 9, build_circulant(9, [1, 2, 3, 4]))
report_wlqk("Paley_11", 11, build_paley(11))
report_wlqk("C_13(1..6) reg T_13", 13, build_circulant(13, [1, 2, 3, 4, 5, 6]))

# Grotzsch graph M_4 (11 vertices, triangle-free, chi=4):
# 0..4: 5-cycle; 5..9: shadow vertices (5+i adj to (i-1)%5 and (i+1)%5); 10: apex adj to 5..9.
edges_m4 = []
for i in range(5):
    edges_m4.append((i, (i + 1) % 5))
    edges_m4.append((5 + i, (i - 1) % 5))
    edges_m4.append((5 + i, (i + 1) % 5))
    edges_m4.append((10, 5 + i))
rng = random.Random(777)
min_m4 = Fraction(2)
best_m4 = None
for _ in range(15):
    adj_m4 = [0] * 11
    for u, v in edges_m4:
        if rng.randrange(2):
            adj_m4[u] |= (1 << v)
        else:
            adj_m4[v] |= (1 << u)
    val, _, _, _ = compute_val_wlqk(11, adj_m4)
    if val < min_m4:
        min_m4 = val
        best_m4 = adj_m4
report_wlqk("Grotzsch M_4 (best/15)", 11, best_m4)

print("\n=== 3. Exact Analysis of G6_PL1 and G6_A5 (incl. Exact 6!=720 Random-Order CL) ===")
def exact_random_cl_on_Q0(n, adj, Q0_list, w_Q0):
    """Exact Fraction E[w(Q cap Q0)] over all n! uniform permutations (random-order CL)."""
    tot = Fraction(0)
    cnt = 0
    for perm in permutations(range(n)):
        # Run CL with pivot order given by perm:
        # Take first remaining vertex v in perm, delete N^+[v], recurse, add v if unblocked.
        rem = (1 << n) - 1
        pivots = []
        for v in perm:
            if (rem >> v) & 1:
                pivots.append(v)
                rem &= ~out_closed(n, adj, 1 << v)
        Q = 0
        for v in reversed(pivots):
            # Check if any u in Q has u -> v
            blk = False
            m = Q
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                if (adj[u] >> v) & 1:
                    blk = True
                    break
                m ^= lsb
            if not blk:
                Q |= (1 << v)
        tot += sum(w_Q0[i] for i, q in enumerate(Q0_list) if (Q >> q) & 1)
        cnt += 1
    return tot / cnt

# G6_PL1: C_3 (0->1->2->0), i -> 3+i, 3+i -> (i+1)%3
adj_g6_pl1 = [0] * 6
for i in range(3):
    adj_g6_pl1[i] |= (1 << ((i + 1) % 3)) | (1 << (3 + i))
    adj_g6_pl1[3 + i] |= (1 << ((i + 1) % 3))

# G6_A5: K_3^* (all digons on 0,1,2), i -> 3+i (sinks 3,4,5)
adj_g6_a5 = [0] * 6
for i in range(3):
    for j in range(3):
        if i != j:
            adj_g6_a5[i] |= (1 << j)
    adj_g6_a5[i] |= (1 << (3 + i))

for name, adj in [("G6_PL1", adj_g6_pl1), ("G6_A5", adj_g6_a5)]:
    Q0 = [3, 4, 5]
    w_unif = [Fraction(1, 3)] * 3
    full = (1 << 6) - 1
    # A5-pruned(U), CL-Any-V, Direct-2Step-U
    a5_qks = set()
    for u in [0, 1, 2]:
        rem = full & ~out_closed(6, adj, 1 << u)
        for Qp in enumerate_qks(6, adj, rem):
            a5_qks.add(cl_lift(6, adj, 1 << u, Qp))
    cl_any_qks = set(a5_qks)
    for q in Q0:
        rem = full & ~out_closed(6, adj, 1 << q)
        for Qp in enumerate_qks(6, adj, rem):
            cl_any_qks.add(cl_lift(6, adj, 1 << q, Qp))
    d2_qks = set()
    for u in [0, 1, 2]:
        rem = full & ~out_two_closed(6, adj, 1 << u)
        for Qp in enumerate_qks(6, adj, rem):
            if not any((adj[x] >> u) & 1 for x in range(6) if (Qp >> x) & 1):
                d2_qks.add(Qp | (1 << u))

    def min_w(qk_set):
        if not qk_set:
            return "EMPTY"
        return min(sum(w_unif[i] for i, q in enumerate(Q0) if (Q >> q) & 1) for Q in qk_set)

    e_unif = exact_random_cl_on_Q0(6, adj, Q0, w_unif)
    print(f"  {name}: A5-pruned={min_w(a5_qks)}, CL-Any-V={min_w(cl_any_qks)}, Direct-2Step-U={min_w(d2_qks)}, "
          f"D2+A5={min_w(d2_qks | a5_qks)}, "
          f"Exact Uniform Random-Order CL E[w(Q cap Q0)] = {e_unif} ({float(e_unif):.5f})")
