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

# Check Candidate F:
# Define the skew-symmetric game on V(D):
#   Wait: for x, y in V:
#   Suppose we compare two vertices by M_{xy} = 1_{x->y} - 1_{y->x}.
#   What if we instead check: for EVERY alpha<=2 digraph D and ANY w,
#   does there exist a QK Q in Q(D) with w(N^+[Q]) >= 1/2 that is ALSO a MAXIMAL independent set?
#   Wait: if Q is a 1-vertex QK {u}, it might not be maximal IS, so adding a non-neighbor only increases N^+[Q]!
#   Wait: EVERY QK of an alpha<=2 digraph can be extended to a maximal IS? No, a 1-vertex QK {u} might have a non-neighbor v,
#   and {u, v} is STILL a QK! Wait: IS {u, v} ALWAYS a QK if {u} is a QK and v in M(u)?!
#   YES!! Because {u, v} is independent and N^{++}[{u, v}] >= N^{++}[u] = V!!
#   HOLD EVERYTHING!! STOP!!
#   IF alpha(D) <= 2, THEN EVERY QK Q IS CONTAINED IN A MAXIMAL INDEPENDENT SET Q' THAT IS STILL A QK!!
#   Proof: if |Q| = 2, Q is already a maximal IS (since alpha <= 2!). If |Q| = 1, Q = {u}: if M(u) = empty, {u} is maximal IS;
#   if v in M(u), then {u, v} is independent (size 2, hence maximal IS!) and N^{++}[{u,v}] >= N^{++}[u] = V, so {u, v} is a QK!!

# Now let's check: on ALL alpha<=2 digraphs, what happens if we test:
# 1) Bipartisan set of Q(D) under B_sub? (Wait: Lane 69 refuted B_sub at n=9 alpha=2!)
# 2) What about: EVERY vertex u in V is in at least one QK? NO (non-king in tournament).
# 3) What about: pick Q in Q(D) maximizing |N^+[Q]| or w(N^+[Q]) — what is the SMALLEST possible max_{Q in Q(D)} w(N^+[Q])?
# 4) What about: Does EVERY alpha<=2 digraph D have a vertex y such that
#    a) {y} is a QK and w(N^+[y]) >= 1/2, OR
#    b) there is x in M(y) with {y, x} in Q(D) and w(N^+[{y,x}]) >= 1/2?
#    Wait: that's literally the theorem itself since every QK has size 1 or 2!
# 5) What about: For EVERY alpha<=2 digraph D, does the set of vertices U = {u : u belongs to some QK of D}
#    induce a subdigraph D[U] with Plain WLQK >= 1/2? Or even stronger:
#    Is EVERY vertex u with MAXIMAL (w(N^+[u]) + 1/2 w(M(u))) contained in some QK?! Let's test!

random.seed(123)
phi_max_in_qk_fail = 0
phi_max_good_qk_fail = 0
max_w_u_in_qk_fail = 0
max_is_not_qk_examples = []

for n in [4, 5, 6, 7, 8]:
    for trial in range(500):
        adj = [0] * n
        adj_non = [0] * n
        p_non = random.uniform(0.05, 0.5)
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        for i, j in pairs:
            if random.random() < p_non:
                if (adj_non[i] & adj_non[j]) == 0:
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
        # Random weights (some uniform, some sparse)
        if trial % 2 == 0:
            w = [Fraction(1, n)] * n
        else:
            raw = [random.randint(0, 5) for _ in range(n)]
            if sum(raw) == 0:
                raw[0] = 1
            s = sum(raw)
            w = [Fraction(x, s) for x in raw]

        # Check Phi(u) = w(N^+[u]) + 1/2 w(M(u))
        def M_mask(u):
            in_u = 0
            for v in range(n):
                if (adj[v] >> u) & 1:
                    in_u |= (1 << v)
            return ((1 << n) - 1) & ~((1 << u) | adj[u] | in_u)

        def w_mask(m):
            return sum(w[v] for v in range(n) if (m >> v) & 1)

        phis = [(w_mask((1 << u) | adj[u]) + Fraction(1, 2) * w_mask(M_mask(u)), u) for u in range(n)]
        max_phi = max(p for p, _ in phis)
        best_us = [u for p, u in phis if p == max_phi]
        # Is at least one best_u in some QK?
        if not any(any((Q >> u) & 1 for Q in qks) for u in best_us):
            phi_max_in_qk_fail += 1
        # Is there a QK containing one of best_us with w(N^+[Q]) >= 1/2?
        if not any(any(((Q >> u) & 1) and w_mask(np_set(n, adj, Q)) >= Fraction(1, 2) for Q in qks) for u in best_us):
            phi_max_good_qk_fail += 1

        # Check max w(N^+[u])
        np_ws = [(w_mask((1 << u) | adj[u]), u) for u in range(n)]
        max_np = max(p for p, _ in np_ws)
        best_np_us = [u for p, u in np_ws if p == max_np]
        if not any(any(((Q >> u) & 1) and w_mask(np_set(n, adj, Q)) >= Fraction(1, 2) for Q in qks) for u in best_np_us):
            max_w_u_in_qk_fail += 1

print(f"Across 2500 random (D, w) with alpha<=2:")
print(f"  max-Phi vertex NOT in any QK: {phi_max_in_qk_fail}")
print(f"  max-Phi vertex NOT in any good QK (w>=1/2): {phi_max_good_qk_fail}")
print(f"  max-w(N^+[u]) vertex NOT in any good QK (w>=1/2): {max_w_u_in_qk_fail}")
