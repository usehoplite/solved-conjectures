from fractions import Fraction
import random
from probe_both import all_qks, induced_qks, all_nonempty_is, exact_lp_game_value
from test_pruned_lemma1 import n2_set, out_set

def local_in_kings(n, adj):
    """Return bitmask of local-in-kings: u such that N^-(u) subseteq N^{++}[u]."""
    in_adj = [0] * n
    for u in range(n):
        out = adj[u]
        while out:
            lsb = out & -out
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            out ^= lsb
    K = 0
    for u in range(n):
        n2u = n2_set(n, adj, 1 << u)
        if (in_adj[u] & ~n2u) == 0:
            K |= (1 << u)
    return K, in_adj

# 1. Verify Theorem B3 (Blocker-Avoidance Lift) on 200 random BLOCKED digraphs where
#    B(S) != 0 yet B(S) is 1-dominated by an IS T subseteq V(H2) \ B(S)!
rng = random.Random(202612)
b3_tested = 0
b3_passed = 0
for trial in range(500):
    n = rng.randint(6, 10)
    q_sz = rng.randint(3, min(5, n - 3))
    u_sz = n - q_sz
    adj = [0] * n
    for i in range(u_sz):
        for j in range(i + 1, u_sz):
            if rng.random() < 0.4: adj[i] |= (1 << j)
            if rng.random() < 0.4: adj[j] |= (1 << i)
    for q in range(u_sz, n):
        u0 = rng.randrange(u_sz)
        adj[u0] |= (1 << q)
        for u in range(u_sz):
            if u != u0:
                if rng.random() < 0.2: adj[u] |= (1 << q)
                if rng.random() < 0.3: adj[q] |= (1 << u)
    ok = True
    for u in range(u_sz):
        if not any((adj[x] >> u) & 1 for x in range(n)):
            adj[rng.choice([x for x in range(n) if x != u])] |= (1 << u)
    Q_mask = sum(1 << q for q in range(u_sz, n))
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    # Construct pushback w' on U = {0..u_sz-1}
    w_map = {q: Fraction(1, q_sz) for q in range(u_sz, n)}
    u_map = {}
    w_prime = {}
    U_mask = 0
    for q in range(u_sz, n):
        ins = [u for u in range(u_sz) if (adj[u] >> q) & 1]
        u = ins[0]
        u_map[q] = u
        U_mask |= (1 << u)
        w_prime[u] = w_prime.get(u, Fraction(0)) + w_map[q]
    # Run Lemma 1 greedy on U_mask
    S = 0
    rem = U_mask
    while rem:
        verts = [v for v in range(n) if (rem >> v) & 1]
        best_v = None
        for v in verts:
            n_plus = ((1 << v) | adj[v]) & rem
            n_minus = (in_adj[v] & rem) & ~n_plus
            if sum(w_prime.get(x, Fraction(0)) for x in verts if (n_plus >> x) & 1) > sum(w_prime.get(x, Fraction(0)) for x in verts if (n_minus >> x) & 1):
                best_v = v
                break
        assert best_v is not None
        S |= (1 << best_v)
        rem &= ~(((1 << best_v) | adj[best_v] | in_adj[best_v]))
    # Check B(S)
    N2S = n2_set(n, adj, S)
    in_S = 0
    for u in range(n):
        if (S >> u) & 1:
            in_S |= in_adj[u]
    B_S = in_S & ~N2S
    if B_S == 0:
        continue
    H2 = full ^ N2S
    cand_T_mask = H2 & ~B_S
    if cand_T_mask == 0:
        continue
    # Check if there exists IS T subseteq cand_T_mask with B_S subseteq N^+(T)
    T_found = None
    for T in all_nonempty_is(n, adj, cand_T_mask):
        if (B_S & ~out_set(n, adj, T)) == 0:
            T_found = T
            break
    if T_found is None:
        continue
    b3_tested += 1
    # Construct Q' = L_T(Q'') inside H2
    H2_sub = H2 & ~(T_found | (out_set(n, adj, T_found) & H2))
    q2s = induced_qks(n, adj, H2_sub)
    Qpp = q2s[0]
    Qp = Qpp | (T_found & ~out_set(n, adj, Qpp))
    F = S | Qp
    # Verify F is a valid QK of D and w(F cap Q) < 1/2!
    # Check independence
    assert (F & out_set(n, adj, F)) == 0
    # Check 2-domination
    assert n2_set(n, adj, F) == full
    # Check weight < 1/2
    wF = sum(w_map[q] for q in range(u_sz, n) if (F >> q) & 1)
    assert wF < Fraction(1, 2)
    b3_passed += 1

print(f"Theorem B3 (Blocker-Avoidance Lift): {b3_passed}/{b3_tested} blocked instances verified exact < 1/2!")

# 2. Test |X| = 1 (at most 1 vertex without a local-in-king in-neighbor):
#    Can we find a digraph with |X| = 1, x in Q, w(x) < 1/2, where NO IS S subseteq K(D) has w(N^{++}[S] cap Q) >= 1/2?
#    Let's test! Suppose K(D) = C_5(1,2) (5 local-in-kings? Wait: in C_5(1,2), every vertex is a 2-king of C_5(1,2),
#    so if no back-arcs from Q to K, every vertex of K is a local-in-king!).
#    Now add Q_good = {q_0..q_4} (weight 1/5 - eps each) with i -> q_i, AND x (weight 1/5 + 5*eps) with NO in-neighbor in K!
#    Say u_x -> x, and 0 -> u_x (so 0 2-dominates x, u_x has local-in-king in-neighbor 0, ONLY x is in X!!).
#    Let's check max_{S IS in K} w(N^{++}[S] cap Q) on that exact graph!!
print("\n=== Testing |X| = 1 construction ===")
# K = {0,1,2,3,4} = C5(1,2), u_x = 5 with 0 -> 5, Q = {6,7,8,9,10,11} where i -> 6+i (i=0..4), 5 -> 11 (=x)
# Wait: is 0 a local-in-king? N^-(0) = {3,4} subseteq N^{++}[0] = {0,1,2,3,4,5,6,7,8,11}! YES!
# Are 1,2,3,4 local-in-kings? YES!
# Is 5 in N^+(K)? YES (0 -> 5)!
# Are 6..10 in N^+(K)? YES!
# Is 11 (=x) in N^+(K)? NO! Its only in-neighbor is 5, and 5 is NOT a local-in-king (N^-(5)={0} not in N^{++}[5]={5,11})!
# So X = {11}, |X| = 1!!
n = 12
adj = [0] * 12
for i in range(5):
    adj[i] |= (1 << ((i + 1) % 5)) | (1 << ((i + 2) % 5)) | (1 << (6 + i))
adj[0] |= (1 << 5)
adj[5] |= (1 << 11)
K, _ = local_in_kings(n, adj)
covK = out_set(n, adj, K)
X = [v for v in range(n) if not ((covK >> v) & 1)]
print(f"K = {[v for v in range(n) if (K>>v)&1]}, X = {X}")
# Wait: on this graph, for S={0}, N^{++}[0] cap Q = {6, 7, 8, 11} (4 out of 6 vertices!).
# What if w(6)=w(7)=w(8)=0? No, w(9)+w(10) could be large -> then S={3} covers {9,10,6}!
# Check exact LP over S subseteq K (using F = S U Q', avoiding N^{++}[S] cap Q):
Q_verts = [6, 7, 8, 9, 10, 11]
IS_K = all_nonempty_is(n, adj, K)
# For each S in IS_K, worst-case remaining Q is Q \ N^{++}[S]
payoffs = []
for q in Q_verts:
    row = []
    for S in IS_K:
        n2s = n2_set(n, adj, S)
        row.append(0 if ((n2s >> q) & 1) else 1)
    payoffs.append(row)
val, w = exact_lp_game_value(payoffs)
print(f"C5 + u_x -> x (|X|=1): worst-case K-only 2-step avoidance val = {val}, w = {w}")

# What if we also add 1-step CL L_{5} (which avoids x=11, leaving {6,7,8,9,10})?
for i, q in enumerate(Q_verts):
    payoffs[i].append(0 if q == 11 else 1)
val2, w2 = exact_lp_game_value(payoffs)
print(f"  + L_{{u_x}}: val = {val2}, w = {w2}")

# What if K = C3 (0->1->2->0), u_x = 3 with 0 -> 3, Q = {4,5,6,7} (0->4,1->5,2->6,3->7)?
n = 8
adj = [0] * 8
for i in range(3):
    adj[i] |= (1 << ((i + 1) % 3)) | (1 << (4 + i))
adj[0] |= (1 << 3)
adj[3] |= (1 << 7)
K, _ = local_in_kings(n, adj)
covK = out_set(n, adj, K)
X = [v for v in range(n) if not ((covK >> v) & 1)]
Q_verts = [4, 5, 6, 7]
IS_K = all_nonempty_is(n, adj, K)
payoffs = [[0 if ((n2_set(n, adj, S) >> q) & 1) else 1 for S in IS_K] for q in Q_verts]
val, w = exact_lp_game_value(payoffs)
print(f"C3 + u_x -> x (|X|=1, X={X}): K-only val = {val}, w = {w}")
for i, q in enumerate(Q_verts):
    payoffs[i].append(0 if q == 7 else 1)
val2, w2 = exact_lp_game_value(payoffs)
print(f"  + L_{{u_x}}: val = {val2}, w = {w2}")
