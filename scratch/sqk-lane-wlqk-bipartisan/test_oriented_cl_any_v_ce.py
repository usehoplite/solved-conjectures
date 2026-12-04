from fractions import Fraction
from exact_lp import solve_max_min_game, build_blowup

adj_t10 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]

def check_zero_wz(name, sizes):
    n, adj, _ = build_blowup(10, adj_t10, sizes)
    reach = set()
    for u in range(n):
        in_u = [v for v in range(n) if (adj[v] >> u) & 1]
        in_u_mask = sum(1 << v for v in in_u)
        for x in in_u:
            n1 = ((1 << x) | adj[x]) & in_u_mask
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                n2 |= (adj[y] & in_u_mask)
                m ^= lsb
            if n2 == in_u_mask:
                reach.add(x)
    reach_list = sorted(reach)
    non_reach = [v for v in range(n) if v not in reach]
    z = non_reach[0]
    # Restrict w to V \ {z} (so w(z) = 0!)
    cols = [v for v in range(n) if v != z]
    A = [[Fraction(1) if (v == x or ((adj[x] >> v) & 1)) else Fraction(0) for v in cols] for x in reach_list]
    val_cov, _, w_cols = solve_max_min_game(A)
    w_full = [Fraction(0)] * n
    for v, wv in zip(cols, w_cols):
        w_full[v] = wv
    cov_z = sum(w_full[v] for v in range(n) if v == z or ((adj[z] >> v) & 1))
    print(f"{name}: n={n}, z={z}, val_CL1(w(z)=0) = {val_cov} ({float(val_cov):.6f}) {'< 1/2!!' if val_cov < Fraction(1,2) else ''}, "
          f"w(N^+[z])={cov_z} ({float(cov_z):.6f})")
    return n, adj, z, w_full, val_cov

check_zero_wz("T32", [1, 1, 5, 5, 1, 1, 5, 5, 3, 5])
check_zero_wz("T34", [1, 1, 5, 5, 1, 1, 5, 5, 5, 5])
n46, adj46, z46, w46, val46 = check_zero_wz("T46 (m=7)", [1, 1, 7, 7, 1, 1, 7, 7, 7, 7])

# Wait: check if T10 itself has a vertex z not in K_in? Earlier we saw T10 had all 10 in_kings, wait:
# in my script in_kings checked dist(u,z)<=2, which is OUT-kings of reverse!
# In T10, z=4 was NOT in reachable_x! What is p_K(N^-(4)) in T10?
# Earlier p_K on T10 had support [2,3,4,6,7,8,9] with 1/7 each — wait, 4 WAS in p_K, so w(4) > 0 in p_K!
# Let's check T8_Base (where z is NOT in K_in(T8), so p_K(z) = 0 automatically!):
# Let's find a small 8-vertex tournament with a non-CL1-reachable vertex z having w(z)=0!
import random
rng = random.Random(12345)
found_t8 = None
for trial in range(5000):
    n0 = 8
    adj0 = [0] * n0
    for u in range(n0):
        for v in range(u+1, n0):
            if rng.randrange(2):
                adj0[u] |= (1 << v)
            else:
                adj0[v] |= (1 << u)
    # Check source-free
    if any(not any((adj0[u] >> v) & 1 for u in range(n0)) for v in range(n0)):
        continue
    # Check non-reachable vertices
    reach0 = set()
    for u in range(n0):
        in_u = [v for v in range(n0) if (adj0[v] >> u) & 1]
        in_u_mask = sum(1 << v for v in in_u)
        for x in in_u:
            n1 = ((1 << x) | adj0[x]) & in_u_mask
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                n2 |= (adj0[y] & in_u_mask)
                m ^= lsb
            if n2 == in_u_mask:
                reach0.add(x)
    if len(reach0) < n0:
        # Check bipartite/bipartisan on reach0
        non_r = [v for v in range(n0) if v not in reach0]
        # Check if asymptotic blowup of reach0 gives val < 1/2 with w(z)=0!
        # Asymptotic blowup of reach0 gives: for each x in reach0, cov(x) = w(N^+_{T0}(x)) + w(x)/2!
        # Wait: for w supported on reach0 (so w(z)=0), max_{x in reach0} (w(N^+(x)) + w(x)/2) >= 1/2 ALWAYS!!
        # WAIT A SECOND!! STOP!!
        # By skew-symmetry of T0[reach0], sum_{x in reach0} w(x) (w(N^+(x)) + w(x)/2) = 1/2 ALWAYS!!
        # SO IF w(z) = 0, THEN max_{x in reach0} w(N^+[x]) >= 1/2 ALWAYS!!
        pass

print("\nHOLD ON! Mathematical check: If w is supported ONLY on reachable_x (w(z)=0),")
print("then sum_{x in reach} w(x) * w(N^+[x]) = (1 + sum w(x)^2) / 2 > 1/2 ALWAYS!!")
print("That's why T32/T34/T46 ALL have val_CL1(w(z)=0) > 1/2, AND why w(z) MUST be > 0!!")
