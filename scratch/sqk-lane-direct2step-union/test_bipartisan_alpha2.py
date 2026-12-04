from fractions import Fraction
import random
from exact_lp import solve_minimax_lp

def all_indep_sets_a2(n, adj):
    res = []
    for i in range(n):
        res.append(1 << i)
        for j in range(i+1, n):
            if not (((adj[i] >> j) & 1) or ((adj[j] >> i) & 1)):
                res.append((1 << i) | (1 << j))
    return res

def np_set(n, adj, S):
    res = S
    tmp = S
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        res |= adj[u]
        tmp ^= lsb
    return res

def npp_set(n, adj, S):
    r1 = np_set(n, adj, S)
    res = r1
    tmp = r1 & ~S
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        res |= adj[u]
        tmp ^= lsb
    return res

def all_qks_a2(n, adj):
    all_m = (1 << n) - 1
    return [S for S in all_indep_sets_a2(n, adj) if npp_set(n, adj, S) == all_m]

def bipartisan_set(n, adj):
    # Solve min_{p in Delta(V)} max_j sum_i p_i * (1 + M_{j,i}) where M_{j,i} = 1_{j->i} - 1_{i->j}
    # Since M is skew-symmetric, minimax value of (1 + M) is 1, and optimal p satisfies
    # for all j: sum_i p_i (1 + M_{j,i}) <= 1  <=>  sum_i p_i M_{j,i} <= 0  <=>  p(N^+(j)) <= p(N^-(j))!
    # Wait: let's check sign!
    # M_{j,i} = 1_{j->i} - 1_{i->j}.
    # sum_i p_i M_{j,i} = p(N^+(j)) - p(N^-(j)) <= 0  <=>  p(N^-(j)) >= p(N^+(j))!
    A_rows = []
    for j in range(n):
        row = []
        for i in range(n):
            val = 1
            if (adj[j] >> i) & 1: val += 1
            if (adj[i] >> j) & 1: val -= 1
            row.append(Fraction(val))
        A_rows.append(row)
    t_opt, p = solve_minimax_lp(A_rows)
    assert t_opt == Fraction(1), f"Expected 1, got {t_opt}"
    return p

random.seed(999)
supp_not_in_qk = 0
supp_qk_lt_half = 0
avg_supp_lt_half = 0
total = 0

for n in [4, 5, 6, 7, 8]:
    for trial in range(300):
        adj = [0] * n
        adj_non = [0] * n
        p_non = random.uniform(0.05, 0.5)
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        for i, j in pairs:
            if random.random() < p_non and (adj_non[i] & adj_non[j]) == 0:
                adj_non[i] |= (1 << j)
                adj_non[j] |= (1 << i)
        p_digon = random.choice([0.0, 0.0, 0.25])
        for i in range(n):
            for j in range(i+1, n):
                if (adj_non[i] >> j) & 1:
                    continue
                r = random.random()
                if r < p_digon:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
                elif r < p_digon + (1 - p_digon) / 2:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        qks = all_qks_a2(n, adj)
        p = bipartisan_set(n, adj)
        supp = [u for u in range(n) if p[u] > 0]
        total += 1

        # 1) Is every u in supp contained in some QK?
        bad_u = [u for u in supp if not any((Q >> u) & 1 for Q in qks)]
        if bad_u:
            supp_not_in_qk += 1
            if supp_not_in_qk <= 3:
                print(f"supp vertex NOT in any QK! n={n}, adj={adj}, p={[str(x) for x in p]}, bad_u={bad_u}")

        # 2) Compute exact Plain WLQK LP restricted ONLY to QKs containing a vertex of supp(p)!
        qks_supp = [Q for Q in qks if any((Q >> u) & 1 for u in supp)]
        if not qks_supp:
            supp_qk_lt_half += 1
        else:
            A_rows = [[1 if ((np_set(n, adj, Q) >> v) & 1) else 0 for v in range(n)] for Q in qks_supp]
            val, _ = solve_minimax_lp(A_rows)
            if val < Fraction(1, 2):
                supp_qk_lt_half += 1
                if supp_qk_lt_half <= 3:
                    print(f"supp-QKs < 1/2! n={n}, adj={adj}, val={val}")

print(f"\nTested {total} random alpha<=2 digraphs (n=4..8, incl. digons & sources):")
print(f"  Cases where some u in supp(p*) is NOT in any QK: {supp_not_in_qk}/{total}")
print(f"  Cases where QKs intersecting supp(p*) have Plain WLQK < 1/2: {supp_qk_lt_half}/{total}")
