import random
from probe_all_t2 import all_qks, v1d_qks, get_in, reach1_set, reach2_set
from probe_cograph_join import random_cograph

# Test structured adversarial cograph joins:
# D = (C_1 u C_2 u ... u C_m) v D_2
# where |H_1| > n/2 and we try to maximize min V1D-QK size!
# Specifically test:
# 1) H_1 = E_m (independent set) v D_2
# 2) H_1 = (K_1 v E_a) u E_b v D_2
# 3) H_1 = K_2* u K_2* u ... u K_2* v D_2 (tight cycle-union H_1!)
# WAIT A SECOND!!
# TEST #3 RIGHT NOW!!
# What if H_1 = C_4 u C_4 u ...? (C_4 is a cograph! C_4 = E_2 v E_2!! Wait: K_2* is a cograph too!)
# If H_1 = K_2* u K_2* u ... u K_2* (k copies, 2k vertices, ALL arcs H_1 -> D_2, D_2 = {v} sink):
#   n = 2k + 1, floor(n/2) = k, min QK in H_1 = k <= floor(n/2)!
# What if H_1 = K_2* u ... u K_2* u {u} (2k + 1 vertices: k digons + 1 isolated vertex u!),
#   D_2 = {v_0, v_1} (2 vertices, n = 2k + 3, floor(n/2) = k + 1),
#   and u gets in-arc from v_0, K_2* -> D_2?
#   Then any QK in H_1 picks 1 per digon (k) + u (1) = k + 1 = floor(n/2) (tight!).
# What if H_1 = K_2* (k copies) u E_r (r isolated vertices), D_2 = {v_0, v_1} with v_0 -> E_r, K_2* -> D_2, E_r -> v_1?
#   Then v_0 -> E_r, and K_2* -> v_0 -> E_r! So ANY vertex of K_2* 2-dominates ALL of E_r!!
#   Thus Q = (1 per K_2*) has size k <= floor(n/2)!

# Let's run a quick test on tight cograph constructions!
def min_v1d_exact(n, out, t):
    qks = all_qks(n, out)
    vq = v1d_qks(n, out, t, qks)
    return min(q.bit_count() for q in vq)

# Test random joins where H_1 = k copies of K_2* u E_r, joined to random cograph D_2!
random.seed(101)
max_diff = -99
best_ex = None
tested = 0
for trial in range(1000):
    k_dig = random.randint(1, 3)
    r_iso = random.randint(0, 3)
    n1 = 2 * k_dig + r_iso
    n2 = random.randint(1, min(4, n1))
    n = n1 + n2
    if n > 11: continue
    out = [0] * n
    for i in range(k_dig):
        out[2*i] |= (1 << (2*i + 1))
        out[2*i + 1] |= (1 << (2*i))
    g2 = random_cograph(n2, p_join=0.5, p_digon=0.2)
    for u in range(n2):
        out[n1 + u] = g2[u] << n1
    p_fwd = random.uniform(0.3, 0.9)
    for u in range(n1):
        for v in range(n1, n):
            if random.random() < p_fwd:
                out[u] |= (1 << v)
            else:
                out[v] |= (1 << u)
    in_m = get_in(n, out)
    if any(in_m[v] == 0 for v in range(n)):
        continue
    tested += 1
    qks = all_qks(n, out)
    for t in range(n):
        vq = v1d_qks(n, out, t, qks)
        mn = min(q.bit_count() for q in vq)
        diff = mn - (n // 2)
        if diff > max_diff:
            max_diff = diff
            best_ex = (n, n1, n2, k_dig, r_iso, t, mn)
print(f"Structured H_1=(K2*^k u E_r) v D_2: tested={tested}, max (min_v1d - floor(n/2)) = {max_diff}, best={best_ex}")
