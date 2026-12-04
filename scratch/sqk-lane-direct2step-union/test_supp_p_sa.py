from fractions import Fraction
import random
from exact_lp import solve_minimax_lp
from test_bipartisan_alpha2 import all_indep_sets_a2, np_set, npp_set, all_qks_a2, bipartisan_set

# Test if there is ANY alpha<=2 digraph where QKs intersecting supp(p*) have Plain WLQK < 1/2!
# Use random + targeted hill-climbing (minimizing val_supp_p) on n=6,7,8,9!
random.seed(2026)

def eval_supp_p(n, adj):
    qks = all_qks_a2(n, adj)
    p = bipartisan_set(n, adj)
    supp = [u for u in range(n) if p[u] > 0]
    qks_supp = [Q for Q in qks if any((Q >> u) & 1 for u in supp)]
    if not qks_supp:
        return Fraction(0), supp, qks_supp
    A_rows = [[1 if ((np_set(n, adj, Q) >> v) & 1) else 0 for v in range(n)] for Q in qks_supp]
    val, w = solve_minimax_lp(A_rows)
    return val, supp, qks_supp

def is_alpha_le_2(n, adj):
    all_m = (1 << n) - 1
    non = [0] * n
    for i in range(n):
        in_i = sum((1 << j) for j in range(n) if (adj[j] >> i) & 1)
        non[i] = all_m & ~((1 << i) | adj[i] | in_i)
    for i in range(n):
        for j in range(i+1, n):
            if ((non[i] >> j) & 1) and (non[i] & non[j]):
                return False
    return True

best_val = Fraction(1)
best_case = None
evals = 0

for n in [6, 7, 8]:
    for restart in range(15):
        adj = [0] * n
        non = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        p_non = random.uniform(0.1, 0.45)
        for i, j in pairs:
            if random.random() < p_non and (non[i] & non[j]) == 0:
                non[i] |= (1 << j); non[j] |= (1 << i)
            else:
                if random.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        cur_val, _, _ = eval_supp_p(n, adj)
        evals += 1
        if cur_val < best_val:
            best_val = cur_val
            best_case = (n, adj[:])
        for step in range(40):
            u, v = random.sample(range(n), 2)
            ou, ov = adj[u], adj[v]
            mode = random.randint(0, 2)
            adj[u] &= ~(1 << v); adj[v] &= ~(1 << u)
            if mode == 0: adj[u] |= (1 << v)
            elif mode == 1: adj[v] |= (1 << u)
            if mode == 2 and not is_alpha_le_2(n, adj):
                adj[u], adj[v] = ou, ov
                continue
            nxt_val, _, _ = eval_supp_p(n, adj)
            evals += 1
            if nxt_val <= cur_val:
                cur_val = nxt_val
                if cur_val < best_val:
                    best_val = cur_val
                    best_case = (n, adj[:])
                    if best_val < Fraction(1, 2):
                        print(f"FOUND CE for supp(p*)-QKs!! n={n}, val={best_val}, adj={adj}")
            else:
                adj[u], adj[v] = ou, ov

print(f"Done: {evals} exact LP evals, min val_supp_p = {best_val} ({float(best_val):.6f})")
if best_case:
    print(f"Tightest: n={best_case[0]}, adj={best_case[1]}")
