from fractions import Fraction
import random

random.seed(2026199)

def worst_z_cov(n, adj, w_vec, X):
    # Worst-case over all cliques N0 subseteq X (alpha <= 2) of max_{Q in {{z}} U {{z,x}: x in N0}} w(N^+_P[Q])
    X_list = sorted(X)
    W = sum(w_vec)
    best_min = W + 1
    best_N0 = None
    def dfs(idx, clique):
        nonlocal best_min, best_N0
        cov0 = X - set(clique)
        val = sum(w_vec[v] for v in cov0)
        for x in clique:
            c = cov0 | {x} | adj[x]
            vx = sum(w_vec[v] for v in c)
            if vx > val: val = vx
        if val < best_min:
            best_min = val
            best_N0 = list(clique)
        if 2 * best_min < W:
            return
        for i in range(idx, len(X_list)):
            u = X_list[i]
            if all((u in adj[c] or c in adj[u]) for c in clique):
                dfs(i + 1, clique + [u])
    dfs(0, [])
    return best_min, best_N0

# 1. Search specifically for abstract K_2+K_1 Farkas witnesses (where all singletons & allowed pairs < W/2)
# Use SA on (adj, w) to find many abstract K_2+K_1 Farkas witnesses, then check m1 and m2!
print("=== Searching for abstract K_2+K_1 Farkas witnesses (n=6..9) and checking m1, m2 ===")
abs_witnesses = 0
both_fail = 0
one_fail = 0
min_max_ratio = 1.0

for n in range(6, 10):
    for trial in range(1500):
        adj = [set() for _ in range(n)]
        adj[1].add(2)
        for i in range(n):
            for j in range(i+1, n):
                if i == 0 and j in (1, 2): continue
                if i == 1 and j == 2: continue
                if random.random() < 0.5: adj[i].add(j)
                else: adj[j].add(i)
        # MWU over singletons
        w = [1.0]*n
        w[0] = 3.0; w[1] = 2.0; w[2] = 2.0
        found = False
        for step in range(80):
            tot = sum(w)
            best_u = max(range(n), key=lambda u: w[u] + sum(w[v] for v in adj[u]))
            cov = {best_u} | adj[best_u]
            if sum(w[v] for v in cov) < 0.498 * tot:
                found = True
                break
            for v in range(n):
                if v not in cov:
                    w[v] *= 1.25
        if not found: continue
        wi = [max(1, int(round(x * 200 / max(w)))) for x in w]
        W = sum(wi)
        if any(2 * (wi[u] + sum(wi[v] for v in adj[u])) >= W for u in range(n)):
            continue
        abs_witnesses += 1
        X1 = {0, 1} | adj[0] | adj[1]
        X2 = {0, 2} | adj[0] | adj[2]
        m1, N01 = worst_z_cov(n, adj, wi, X1)
        m2, N02 = worst_z_cov(n, adj, wi, X2)
        r = max(m1, m2) / W
        if r < min_max_ratio:
            min_max_ratio = r
        if 2 * m1 < W or 2 * m2 < W:
            one_fail += 1
        if 2 * m1 < W and 2 * m2 < W:
            both_fail += 1
            if both_fail <= 3:
                print(f"  [BOTH FAIL] n={n}: m1={m1}/{W} (N01={N01}), m2={m2}/{W} (N02={N02}), wi={wi}")
print(f"Total abstract K_2+K_1 Farkas witnesses found: {abs_witnesses}")
print(f"  one_fail={one_fail}, both_fail={both_fail}, min max(m1,m2)/W = {min_max_ratio:.4f}")

# 2. Test Full Semicomplete-B with S_2 != empty!
# Suppose D[B] is semicomplete, S = S_1 U S_2, where every b in S has V\N[b] = {v*},
# and for b in S_2, v* not in U(b), so U(b) subseteq N^+(v*) is nonempty!
# Recall: for ANY b in S_2 and z in U(b) subseteq N^+(v*), z beats ALL of N^+_S[b],
# and NO vertex of N^+_P[b] beats z!
# Wait: if z in K(D) (or z has a v*-avoiding QK), what is the worst-case over cliques N0 subseteq N^+_P(b)
# of max_{x in N0 U {None}} w((N^+_P[b] \ N0) U N^+_P[x])?!
# CHECK THIS!!
# Suppose b in S_2 has w(N^+_P[b]) >= W/2 - delta (actually in the excess case, w(N^+_P[b]) can be UP TO W/2 + delta!).
# Wait: if w(N^+_P[b]) = W/2 + delta - eps, and N0 is a clique in N^+_P(b) (remember b NOT in N0 because z -> b!!):
# Then z beats b (so b in cov0!), AND z beats N^+_P[b] \ N0!
# Could max_{x in N0 U {None}} w((N^+_P[b] \ N0) U N^+_P[x]) be < W/2 - delta?!
# YES, if w(N^+_P[b]) is close to W/2 - delta and w(N0) is large!
# WAIT A SECOND! Look at the 12/25 obstruction of Lane 193/196!
# Let's reconstruct the exact 12/25 obstruction (|B_P|=4, nP=9, w_P=[5,4,2,4,2,1,0,0,0], w(v*)=7)
# and check what happens when EVERY b in B_P is Type 2 (v* not in U(b), i.e., U(b) subseteq N^+(v*))!
print("\n=== Testing Semicomplete-B with S = S_2 (v* NOT in U(b) for ANY b in S!) ===")
# Construct a real source-free alpha<=2 digraph D with D[B] semicomplete where EVERY b in S has v* NOT in U(b)!
# For b in S to 2-reach v* (so v* not in U(b)), b must beat some y in N^-(v*)!
# And for b to be in B (not a king), b must fail to 2-reach some z_b in N^+(v*)!
# Let's test 200 random real source-free alpha<=2 semicomplete-B digraphs where S = S_2 (|S| >= 3 or 4)
# and check if ANY fail JointStrongSim OR if we can see why S_2 != empty always passes!
s2_graphs = 0
for trial in range(500):
    # Build n=10: S={0,1,2,3} (tournament), v*=4, y=5 (y->v*, S->y), Z={6,7} (v*->Z, Z->S, y not-> Z), K={8,9}
    n = 10
    adj = [set() for _ in range(n)]
    S = [0, 1, 2, 3]
    vstar = 4
    y = 5
    Z = [6, 7]
    Krest = [8, 9]
    # S is random tournament
    for i in range(4):
        for j in range(i+1, 4):
            if random.random() < 0.5: adj[i].add(j)
            else: adj[j].add(i)
    # y -> v*, S -> y (so EVERY b in S 2-reaches v*!)
    adj[y].add(vstar)
    for b in S: adj[b].add(y)
    # v* -> Z, Z -> S, Z -> y (so S->y->v* doesn't reach Z, and S doesn't beat Z!)
    for z in Z:
        adj[vstar].add(z)
        adj[z].add(y)
        for b in S: adj[z].add(b)
    # Z tournament
    adj[6].add(7)
    # Krest: v* -> Krest (or random), Krest adjacent to S, y, Z
    for k in Krest:
        adj[vstar].add(k)
        adj[k].add(y)
        for z in Z: adj[z].add(k) # Z -> Krest so b -> k doesn't reach Z!
        for b in S:
            if random.random() < 0.5: adj[b].add(k)
            else: adj[k].add(b)
    adj[8].add(9)
    # Check source-free, alpha <= 2, B semicomplete, and v* not in U(b) for all b in S!
    indeg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
    if any(d == 0 for d in indeg): continue
    U = {}
    for u in range(n):
        r1 = {u} | adj[u]
        r2 = set(r1)
        for w in r1: r2 |= adj[w]
        U[u] = set(range(n)) - r2
    B = [u for u in range(n) if U[u]]
    # check D[B] semicomplete
    okB = all((b in adj[a] or a in adj[b]) for i, a in enumerate(B) for b in B[i+1:])
    if not okB: continue
    if all(vstar not in U[b] and len(U[b]) > 0 for b in S):
        s2_graphs += 1
        if s2_graphs == 1:
            print(f"  Sample S=S_2 semicomplete-B digraph: B={B}")
            for b in S:
                print(f"    b={b}: U(b)={U[b]}")
            for z in Z:
                print(f"    z={z}: in K(D)? {not U[z]}, U(z)={U[z]}, covers S? {set(S).issubset({z}|adj[z])}")
print(f"Built {s2_graphs} real source-free alpha<=2 semicomplete-B digraphs with S=S_2 (v* NOT in U(b) for any b in S)!")
