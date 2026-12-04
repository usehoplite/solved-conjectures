from fractions import Fraction
import random
from exact_lp import solve_minimax_lp

def alpha_le_2(n, adj):
    # Check if any triple is independent
    for i in range(n):
        for j in range(i+1, n):
            if ((adj[i] >> j) & 1) or ((adj[j] >> i) & 1):
                continue
            for k in range(j+1, n):
                if ((adj[i] >> k) & 1) or ((adj[k] >> i) & 1):
                    continue
                if ((adj[j] >> k) & 1) or ((adj[k] >> j) & 1):
                    continue
                return False
    return True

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

# Test 1: Does max_{S in I(D)} (w(N^+[S]), |N^+[S]|) ALWAYS give a QK for alpha <= 2?
# Test 2: What is the min Plain WLQK value over alpha <= 2 digraphs (exact LP)?
# Test 3: Look at the Bipartisan / symmetric game on V or on Q(D)!
# Wait: on V, consider the game where player 1 chooses a QK Q in Q(D) and player 2 chooses v in V,
# payoff = 1 if v in N^+[Q], 0 otherwise. By minimax, Plain WLQK >= 1/2 iff there exists mu in Delta(Q(D))
# such that for every v in V, Pr_{Q ~ mu}[v in N^+[Q]] >= 1/2!
# Let's inspect what mu* looks like on tight alpha=2 digraphs!

random.seed(42)
min_wlqk = Fraction(1)
min_graph = None
max_is_not_qk = 0
total_tested = 0

for n in [4, 5, 6, 7, 8]:
    for trial in range(400):
        # Generate random alpha <= 2 digraph (with digons and sources allowed!)
        # Method: start from complete graph, delete edges from a triangle-free graph (e.g., bipartite or C5)
        adj = [0] * n
        # Pick a random bipartition (or random triangle-free non-edge set)
        non_edges = []
        p_non = random.uniform(0.1, 0.5)
        adj_non = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        for i, j in pairs:
            if random.random() < p_non:
                # Can add non-edge (i, j) iff no common non-neighbor
                if (adj_non[i] & adj_non[j]) == 0:
                    adj_non[i] |= (1 << j)
                    adj_non[j] |= (1 << i)
        p_digon = random.choice([0.0, 0.0, 0.2])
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
        assert alpha_le_2(n, adj)
        total_tested += 1
        qks = all_qks_a2(n, adj)
        # Solve exact Plain WLQK LP: min_{w} max_{Q in Q(D)} w(N^+[Q])
        A_rows = []
        for Q in qks:
            cov = np_set(n, adj, Q)
            A_rows.append([1 if ((cov >> v) & 1) else 0 for v in range(n)])
        val, w_opt = solve_minimax_lp(A_rows)
        if val < min_wlqk:
            min_wlqk = val
            min_graph = (n, adj[:], w_opt, qks)
        # Check if max_{S in I(D)} (w(N^+[S]), |N^+[S]|) is a QK under uniform w
        best_s = None
        best_key = (-1, -1)
        for S in all_indep_sets_a2(n, adj):
            cov = np_set(n, adj, S)
            key = (cov.bit_count(), S.bit_count())
            if key > best_key:
                best_key = key
                best_s = S
        if best_s not in qks:
            max_is_not_qk += 1

print(f"Tested {total_tested} random alpha<=2 digraphs (n=4..8, incl. digons & sources)")
print(f"Min exact Plain WLQK value = {min_wlqk} ({float(min_wlqk):.6f})")
print(f"max_IS not a QK count = {max_is_not_qk}/{total_tested}")
if min_graph:
    n, adj, w_opt, qks = min_graph
    print(f"Tightest graph: n={n}, adj={adj}, #QKs={len(qks)}")
    print(f"w_opt = {[str(x) for x in w_opt]}")
