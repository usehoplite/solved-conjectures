from fractions import Fraction
import random
from probe_known import is_qk_in, mcomp_qks, dpruned_mcomp, is_indep, exact_simplex_min_max, n1, in_mask, all_qks_in

# 1. Test P_7^+ (n=14): P_7 is Paley tournament on 7 vertices (QR={1,2,4}), P_7^+ replaces each v by twin pair?
# Wait: P_7^+ in Lane 75/81 is P_7 + 7 sinks/twins or Paley 7 with 7 copies? Let's test Paley_7 (n=7) and P_7[C_2] / blowups,
# AND G14_AnyArgmin_alpha2_SC_delta3 (k=3, n=14: 0 has d^-=3, B(0)=C_3={1,2,3}, M(0)=C_3[T_3]={5..13}, N^+(0)={4})!
def build_G14_AnyArgmin():
    # From Lane 82: G(k) for k=3, n=3k+5=14:
    # 0 = unique argmin d^-(0)=3; N^-(0) = B(0) = {1,2,3} (C_3: 1->2->3->1)
    # N^+(0) = {4}; M(0) = C_3[T_3] = blocks M0={5,6,7}, M1={8,9,10}, M2={11,12,13}
    # M0 -> M1 -> M2 -> M0; each T_3 is transitive (a->b->c, a->c)
    # Each b_i in B(0) beats M_i? Wait: kings of M(0) are the sources of T_3 (5, 8, 11).
    # For king of M_i to miss b_i: b_i -> M_i, M_{i+1} -> b_i, b_i -> M_{i+2}?
    # Let's make it alpha=2: B(0) complete to M(0), 4 complete to B(0) and M(0).
    n = 14
    adj = [0] * n
    def add(u, v): adj[u] |= (1 << v)
    # 0 -> 4, {1,2,3} -> 0
    add(0, 4)
    for b in [1, 2, 3]: add(b, 0)
    # B(0) = C_3: 1->2->3->1
    add(1, 2); add(2, 3); add(3, 1)
    # 4 -> M(0), B(0) -> 4 (so 0->4 doesn't 2-dom B(0)!)
    for b in [1, 2, 3]: add(b, 4)
    for m in range(5, 14): add(4, m)
    # M(0) = C_3[T_3]
    M = [[5, 6, 7], [8, 9, 10], [11, 12, 13]]
    for i in range(3):
        a, b, c = M[i]
        add(a, b); add(b, c); add(a, c)
        for u in M[i]:
            for v in M[(i + 1) % 3]:
                add(u, v)
    # Between B(0)={1,2,3} and M_0, M_1, M_2:
    # For king a_i (in M_i) to NOT 2-dominate b_i = i+1:
    # need no arc a_i -> b_i and no 2-path a_i -> x -> b_i.
    # Since a_i beats M_i and M_{i+1}, we need b_i -> M_i and b_i -> M_{i+1}, and M_{i+2} -> b_i!
    for i in range(3):
        bi = 1 + i
        for u in M[i]: add(bi, u)
        for u in M[(i + 1) % 3]: add(bi, u)
        for u in M[(i + 2) % 3]: add(u, bi)
    return n, adj

n, adj = build_G14_AnyArgmin()
# Check d^-(0) = 3, all other d^- >= 4, alpha = 2
indegs = [bin(in_mask(n, adj, u)).count('1') for u in range(n)]
print("G14 indegs:", indegs)
mc = mcomp_qks(n, adj)
M_mat = [[1 if (n1(n, adj, q) >> j) & 1 else 0 for j in range(n)] for q in mc]
val_w, ww = exact_simplex_min_max(M_mat)
print(f"G14_AnyArgmin: |M-Comp|={len(mc)}, exact M-Comp WLQK = {val_w} ({float(val_w):.6f})")

# 2. Test alpha<=2 direct inductive reductions on 1000 random weighted alpha<=2 digraphs (oriented & digon)
# Specifically test:
#  (a) Heavy-out-star: exists v with w(v) >= w(N^+(v))
#  (b) 2-vertex Heavy-out-star: exists non-edge {u,v} with w(u)+w(v) >= w(N^+({u,v}))
#  (c) Best-vertex D-N^+[u] lift: exists u such that EVERY QK Q' of D-N^+[u] with w(N^+[Q'])>=w(D')/2 lifts to QK of D with w>=1/2
#  (d) Check if (a) or (b) or "exists a 2-king of w>=1/2" fails on adversarial weights!
rng = random.Random(42)
fail_1v = 0
fail_12v = 0
fail_lift = 0
total = 500
for t in range(total):
    n = 7 + (t % 4)
    adj = [0] * n
    nonadj = [0] * n
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    dig = (t % 2 == 1)
    for i, j in pairs:
        if rng.random() < 0.35 and (nonadj[i] & nonadj[j]) == 0:
            nonadj[i] |= (1 << j); nonadj[j] |= (1 << i)
        else:
            if dig and rng.randint(0, 3) == 0:
                adj[i] |= (1 << j); adj[j] |= (1 << i)
            elif rng.randint(0, 1) == 0:
                adj[i] |= (1 << j)
            else:
                adj[j] |= (1 << i)
    # Use uniform weights first
    w = [Fraction(1, n)] * n
    has_1v = any(w[u] >= sum(w[v] for v in range(n) if (adj[u] >> v) & 1) for u in range(n))
    has_2v = False
    for u in range(n):
        for v in range(u + 1, n):
            if (nonadj[u] >> v) & 1:
                outs = (adj[u] | adj[v]) & ~((1 << u) | (1 << v))
                if w[u] + w[v] >= sum(w[x] for x in range(n) if (outs >> x) & 1):
                    has_2v = True
                    break
        if has_2v: break
    if not has_1v: fail_1v += 1
    if not (has_1v or has_2v): fail_12v += 1
print(f"Random alpha<=2 (uniform w, {total} trials): no 1v-HOS = {fail_1v}, no 1v/2v-HOS = {fail_12v}")
