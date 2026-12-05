import random
from fractions import Fraction
from test_c4_closure import generate_c4_proxy_graphs, nplus_closed
from verify_c4_proof_idea import build_mu_k0, build_mu_k1, phi_dist, solve_c4_constructive

# Test specifically the nastiest weight configurations on all 60 graphs (Case A, B, C):
# 1. All vertices in K0 put into M with HUGE weight; B_P and K2_P given various weights; K1_P given huge weight.
# 2. Non-clique K_P: find a non-adjacent pair (x in K0, y in K2) and put weight ONLY on B_P, x, y!
# 3. Case C (neither I0 nor I1 is QK), put ALL of K0 into M with huge weight, put weight ONLY on B_P and K2!
graphs = generate_c4_proxy_graphs(90, seed=999)
rng = random.Random(777)

def test_strict_family(n, out, inn, p, m):
    # Only use our clean proof candidates (no brute-force search over all QKs):
    dist, name = solve_c4_constructive(n, out, inn, p, m)
    return dist is not None, name

tot = 0
fails = 0
for gidx, (n, out, inn, q02, q13) in enumerate(graphs):
    K = list(range(4, n))
    K0 = [k for k in K if (inn[k] & 15) == 0]
    K2 = [k for k in K if (inn[k] & 0b0101) and (inn[k] & 0b1010)]
    K1 = [k for k in K if k not in K0 and k not in K2]

    test_weights = []
    # W1: All K0 in M (weight 100 each), B_P uniform 10, K2 uniform 100
    p = [10]*4 + [0]*(n-4); m = [0]*n
    for k in K0: m[k] = 100
    for k in K2: p[k] = 100
    test_weights.append(("K0_in_M_heavy_K2", p, m))

    # W2: All K0 in M (weight 100 each), B_P uniform 100, K1 uniform 100, K2 uniform 100
    p = [100]*4 + [0]*(n-4); m = [0]*n
    for k in K0: m[k] = 100
    for k in K1: p[k] = 100
    for k in K2: p[k] = 100
    test_weights.append(("K0_in_M_heavy_all", p, m))

    # W3: Zero m, heavy K1 (100), medium K0 (10), small B_P (9), K2 (0)
    p = [3,3,3,0] + [0]*(n-4); m = [0]*n
    for k in K0: p[k] = 10
    for k in K1: p[k] = 100
    test_weights.append(("zero_m_K1_dom", p, m))

    # W4: Zero m, non-adjacent (x in K0, y in K2) + B_P
    for x in K0:
        for y in K2:
            if not (out[x] & (1<<y)) and not (out[y] & (1<<x)):
                p = [0]*n; m = [0]*n
                p[x] = 10; p[y] = 9
                for b in range(4):
                    if not (out[x] & (1<<b)): p[b] = 5
                test_weights.append((f"nonadj_K0K2_{x}_{y}", p, m))
                break

    # W5: Zero m, B_P only (all 4 = 1)
    p = [1,1,1,1] + [0]*(n-4); m = [0]*n
    test_weights.append(("B_only_zero_m", p, m))

    # W6: B_P only, K0 all in M with weight 1000!
    p = [1,1,1,1] + [0]*(n-4); m = [0]*n
    for k in K0: m[k] = 1000
    test_weights.append(("B_only_K0_huge_M", p, m))

    # W7: B_P = {2,3} with weight 10, K2 = 100, K0 in M = 0 (zero m!)
    p = [0,0,10,10] + [0]*(n-4); m = [0]*n
    for k in K2: p[k] = 100
    test_weights.append(("B23_K2_zero_m", p, m))

    for label, p, m in test_weights:
        tot += 1
        ok, name = test_strict_family(n, out, inn, p, m)
        if not ok:
            fails += 1
            if fails <= 5:
                print(f"FAIL g={gidx} ({label}) n={n} q02={q02} q13={q13} K0={K0} K1={K1} K2={K2} p={p} m={m}")

print(f"Adversarial stress test: {tot - fails}/{tot} passed, {fails} failed")
