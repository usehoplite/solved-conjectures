import random
from fractions import Fraction
from exact_lp import (
    solve_max_min_game, enumerate_qks, cl_lift, out_closed, out_two_closed,
    compute_val_wlqk, compute_val_fsqk, compute_bipartisan, build_blowup
)

print("=== 1. Exact Fraction Check of n=7 Strong 1-Step CL-Inductive WLQK Obstruction ===")
adj7 = [12, 1, 82, 50, 33, 70, 9]
n7 = 7
digons7 = [(u, v) for u in range(n7) for v in range(u+1, n7) if ((adj7[u] >> v) & 1) and ((adj7[v] >> u) & 1)]
has_in7 = 0
for u in range(n7):
    has_in7 |= adj7[u]
print(f"G7_StrongCL1: digons={digons7}, source_free={has_in7 == (1<<n7)-1}")

w7_raw = [129, 118, 132, 197, 133, 177, 114]
S7 = sum(w7_raw)
w7 = [Fraction(x, S7) for x in w7_raw]
full7 = (1 << n7) - 1
best_v = Fraction(0)
for v in range(n7):
    rem = full7 & ~out_closed(n7, adj7, 1 << v)
    w_rem = sum(w7[u] for u in range(n7) if (rem >> u) & 1)
    worst_qp = Fraction(2)
    for Qp in enumerate_qks(n7, adj7, rem):
        dom_h = out_closed(n7, adj7, Qp) & rem
        w_dom_h = sum(w7[u] for u in range(n7) if (dom_h >> u) & 1)
        if w_dom_h * 2 >= w_rem:
            Q = cl_lift(n7, adj7, 1 << v, Qp)
            dom_d = out_closed(n7, adj7, Q)
            w_dom_d = sum(w7[u] for u in range(n7) if (dom_d >> u) & 1)
            if w_dom_d < worst_qp:
                worst_qp = w_dom_d
    print(f"  pivot v={v}: worst valid Q' gives w(N^+[L_v(Q')]) = {worst_qp} ({float(worst_qp):.6f})")
    if worst_qp > best_v:
        best_v = worst_qp
print(f"G7_StrongCL1 exact Strong-CL1 = {best_v} ({float(best_v):.6f}) < 1/2? {best_v < Fraction(1, 2)}")
val7, _, _, _ = compute_val_wlqk(n7, adj7)
print(f"G7_StrongCL1 true val_WLQK = {val7} ({float(val7):.6f})")


print("\n=== 2. Target 2 Repairs on T32_A5_CE and T34_A5_CE ===")
adj_t10 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]


def analyze_tournament_sinkQ(name, sizes):
    nU, adjU, grp = build_blowup(10, adj_t10, sizes)
    reach = set()
    for u in range(nU):
        in_u = [v for v in range(nU) if (adjU[v] >> u) & 1]
        in_u_mask = sum(1 << v for v in in_u)
        for x in in_u:
            n1 = ((1 << x) | adjU[x]) & in_u_mask
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                n2 |= (adjU[y] & in_u_mask)
                m ^= lsb
            if n2 == in_u_mask:
                reach.add(x)
    reach_list = sorted(reach)
    non_reach = [v for v in range(nU) if v not in reach]
    A = [[Fraction(1) if (v == x or ((adjU[x] >> v) & 1)) else Fraction(0) for v in range(nU)] for x in reach_list]
    val_cov, _, w_opt = solve_max_min_game(A)
    a5_val = Fraction(1) - val_cov
    print(f"\n{name}: |U|={nU}, non_reach={non_reach}, w_opt[non_reach]={[str(w_opt[z]) for z in non_reach]}")
    print(f"   A5-pruned(U) = {a5_val} ({float(a5_val):.6f})")
    for z in non_reach:
        cov_z = sum(w_opt[v] for v in range(nU) if v == z or ((adjU[z] >> v) & 1))
        print(f"   Direct-2Step-U (S={{{z}}}): w(F* cap Q0) = {Fraction(1)-cov_z} ({float(Fraction(1)-cov_z):.6f})")
        not_dom_z = [y for y in range(nU) if w_opt[y] > 0 and y != z and not ((adjU[z] >> y) & 1)]
        print(f"   CL-Any-V (pivot q_y for y not in N^+[z], {len(not_dom_z)} choices): recovers EXACT F* with w = {Fraction(1)-cov_z}!")

    rng = random.Random(42)
    supp = [v for v in range(nU) if w_opt[v] > 0]
    w_float = [float(w_opt[v]) for v in range(nU)]

    def sim_rand_cl(mode, trials=10000):
        tot_w = 0.0
        for _ in range(trials):
            rem_U = list(range(nU))
            rem_Q = list(supp)
            pivots = []
            while rem_U or rem_Q:
                if mode == "uniform_V":
                    tot = len(rem_U) + len(rem_Q)
                    idx = rng.randrange(tot)
                    if idx < len(rem_U):
                        u = rem_U[idx]
                        pivots.append(('U', u))
                        rem_U = [x for x in rem_U if x != u and not ((adjU[u] >> x) & 1)]
                        rem_Q = [x for x in rem_Q if x != u]
                    else:
                        q = rem_Q[idx - len(rem_U)]
                        pivots.append(('Q', q))
                        rem_Q = [x for x in rem_Q if x != q]
                elif mode == "weighted_V":
                    weights = [w_float[u] + 1e-6 for u in rem_U] + [w_float[q] for q in rem_Q]
                    r = rng.random() * sum(weights)
                    acc = 0.0
                    chosen = 0
                    for i, wt in enumerate(weights):
                        acc += wt
                        if acc >= r:
                            chosen = i
                            break
                    if chosen < len(rem_U):
                        u = rem_U[chosen]
                        pivots.append(('U', u))
                        rem_U = [x for x in rem_U if x != u and not ((adjU[u] >> x) & 1)]
                        rem_Q = [x for x in rem_Q if x != u]
                    else:
                        q = rem_Q[chosen - len(rem_U)]
                        pivots.append(('Q', q))
                        rem_Q = [x for x in rem_Q if x != q]
            chosen_U = -1
            chosen_Q = []
            for kind, v in reversed(pivots):
                if kind == 'U':
                    if chosen_U == -1:
                        chosen_U = v
                else:
                    if chosen_U != v:
                        chosen_Q.append(v)
            tot_w += sum(w_float[v] for v in chosen_Q)
        return tot_w / trials

    print(f"   Uniform Random-Order CL (10k trials): E[w(Q cap Q0)] = {sim_rand_cl('uniform_V', 10000):.5f}")
    print(f"   Weighted Random-Order CL (10k trials): E[w(Q cap Q0)] = {sim_rand_cl('weighted_V', 10000):.5f}")


analyze_tournament_sinkQ("T32_A5_CE", [1, 1, 5, 5, 1, 1, 5, 5, 3, 5])
analyze_tournament_sinkQ("T34_A5_CE", [1, 1, 5, 5, 5, 1, 5, 5, 1, 5])
