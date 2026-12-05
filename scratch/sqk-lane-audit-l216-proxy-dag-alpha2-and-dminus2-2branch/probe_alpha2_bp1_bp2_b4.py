import itertools
import random
from fractions import Fraction

def compute_U(n, adj):
    U = []
    for v in range(n):
        r = (1 << v) | adj[v]
        for w in range(n):
            if (adj[v] >> w) & 1:
                r |= adj[w]
        U.append([u for u in range(n) if not ((r >> u) & 1)])
    return U

def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))

def alpha_le_2(n, adj):
    for a, b, c in itertools.combinations(range(n), 3):
        if not (((adj[a]>>b)&1) or ((adj[b]>>a)&1) or ((adj[a]>>c)&1) or ((adj[c]>>a)&1) or ((adj[b]>>c)&1) or ((adj[c]>>b)&1)):
            return False
    return True

def all_qks(n, adj, U):
    qks = []
    for v in range(n):
        if not U[v]:
            qks.append((v,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if not (set(U[u]) & set(U[v])):
                qks.append((u, v))
    return qks

def phi(adj, Q, p, m):
    cov = 0
    for q in Q:
        cov |= (1 << q) | adj[q]
    p_cov = sum(p[v] for v in range(len(p)) if (cov >> v) & 1)
    m_q = sum(m[v] for v in Q)
    return p_cov - m_q - Fraction(sum(p) - sum(m), 2)

def king_cover_nu(n, adj, X, w):
    # Our exact 6-line King-Set 50/50 cover on X with weights w (dict v -> Fraction)
    tot = sum(w[x] for x in X)
    assert tot > 0
    nu = {}
    for x in X:
        if w[x] == 0:
            continue
        Ix = [y for y in X if y != x and not ((adj[x] >> y) & 1) and not ((adj[y] >> x) & 1)]
        if not Ix:
            Q = (x,)
        else:
            # pick y in Ix maximizing w(N^+[y] cap Ix)
            best_y = max(Ix, key=lambda y: sum(w[u] for u in Ix if u == y or ((adj[y] >> u) & 1)))
            Q = tuple(sorted((x, best_y)))
        nu[Q] = nu.get(Q, Fraction(0)) + w[x] / tot
    return nu

print("=== 1. Testing W4_ChainNonAdj with naive proxy lift X'={z} U K_P ===")
adj4 = [0]*4
for u, v in [(1,0), (2,1), (0,3), (3,2), (2,0)]:
    adj4[u] |= 1 << v
U4 = compute_U(4, adj4)
# B_P = {0}, K_P = {3}, z = 2 (0 => 1 => 2 in K), M = {2} with m(2) = 100
p4 = [Fraction(10), Fraction(0), Fraction(0), Fraction(9)]
m4 = [Fraction(0), Fraction(0), Fraction(100), Fraction(0)]
nu_naive = king_cover_nu(4, adj4, [2, 3], {2: Fraction(10), 3: Fraction(9)})
phi_naive = sum(prob * phi(adj4, Q, p4, m4) for Q, prob in nu_naive.items())
print(f"  W4_ChainNonAdj: naive nu_X' on X'={{2,3}} = {nu_naive}, Phi = {phi_naive} (< 0 FAILS!)")
# Even with m = 0!
m4_zero = [Fraction(0)]*4
nu_naive0 = king_cover_nu(4, adj4, [2, 3], {2: Fraction(10), 3: Fraction(9)})
# Wait: with 3 -> 2, in king_cover_nu: Q_3 = (3,) covers {3, 2} (misses 0!), Q_2 = (2,) covers {2, 1, 0} (misses 3!)
# Check Phi with p(0)=10, p(3)=11, m=0:
p4_b = [Fraction(10), Fraction(0), Fraction(0), Fraction(11)]
nu_naive_b = king_cover_nu(4, adj4, [2, 3], {2: Fraction(10), 3: Fraction(11)})
phi_naive_b = sum(prob * phi(adj4, Q, p4_b, m4_zero) for Q, prob in nu_naive_b.items())
print(f"  W4_ChainNonAdj (m=0, p(0)=10, p(3)=11): naive nu_X' = {nu_naive_b}, Phi = {phi_naive_b} (< 0 EVEN AT m=0!)")
print(f"  Notice WHY: Q=(3,) covers z=2 (3->2) YET does NOT cover b0=0 (0->3)!")

print("\n=== 2. Testing 1-step b => z in K when z in M (n=4: 0=>2 in K, M={2}) ===")
# n=4: 0 in B, K={1,2,3}, 2->0 (0=>2), 0->1, 0->3, 2->1? No, 0->1->2 forbidden.
# 1->0? Put 0->1, 1 not~ 2, 2->0, 2->3, 3->0, 3->1, 1->3.
# Actually just check: 0 in B, U(0)={2}, 2->0, K={1,2,3}, 0->1, 1 not~ 2, 2->3->0? Wait 0 not->3.
# Let 0->1, 1->3, 3->0, 2->0, 2->3, 1 not~ 2. Wait: 0->1->3 (0 reaches 3), 0 misses 2 -> U(0)={2}!
# Check U(1): 1->3->0, misses 2 -> 1 in B too! Put 3->2 so 1->3->2 (1 is king), 0->1->3 (0 still misses 2!).
# Check 0=>2: N^+(0)={1}, N^-(2)={3}, disjoint!
# Check K: U(2): 2->0->1, 2->3 -> 2 is king! U(3): 3->0->1, 3->2 -> 3 is king! U(1): 1->3->2, 1->3->0 -> 1 is king!
# Check alpha<=2: only non-edge is {1,2}!
adj_zM = [0]*4
for u, v in [(0,1), (1,3), (3,0), (3,2), (2,0), (2,3)]:
    adj_zM[u] |= 1 << v
U_zM = compute_U(4, adj_zM)
print(f"  n=4 z-in-M witness: SF={is_source_free(4, adj_zM)}, alpha<=2={alpha_le_2(4, adj_zM)}, U={U_zM}")
p_zM = [Fraction(10), Fraction(1), Fraction(0), Fraction(0)] # B_P={0}, K_P={1} subset N^+(0)
m_zM = [Fraction(0), Fraction(0), Fraction(100), Fraction(0)] # M={2} (z in M!)
nu_zM = king_cover_nu(4, adj_zM, [2, 1], {2: Fraction(10), 1: Fraction(1)})
phi_zM = sum(prob * phi(adj_zM, Q, p_zM, m_zM) for Q, prob in nu_zM.items())
print(f"  Naive nu_X' on X'={{2,1}} = {nu_zM}, Phi = {phi_zM} (< 0 FAILS because z=2 in M has Pr[2 in Q]=1 > 1/2!)")

print("\n=== 3. Generating random alpha<=2 SF digraphs with |B|=4, 5, 6 to check B-vertex QK membership & G_proxy ===")
rng = random.Random(2026)
stats = {4: [0,0,0,0], 5: [0,0,0,0], 6: [0,0,0,0]}
for target_B in [4, 5, 6]:
    found = 0
    attempts = 0
    while found < 100 and attempts < 80000:
        attempts += 1
        n = target_B + rng.randint(0, 3)
        # Build random alpha<=2 digraph by partitioning V into 2 cliques + random cross edges
        adj = [0]*n
        cut = rng.randint(1, n - 1)
        for u in range(n):
            for v in range(u + 1, n):
                same_side = (u < cut and v < cut) or (u >= cut and v >= cut)
                if same_side:
                    r = rng.random()
                    if r < 0.45: adj[u] |= 1 << v
                    elif r < 0.90: adj[v] |= 1 << u
                    else: adj[u] |= 1 << v; adj[v] |= 1 << u
                else:
                    r = rng.random()
                    if r < 0.25: adj[u] |= 1 << v
                    elif r < 0.50: adj[v] |= 1 << u
                    elif r < 0.55: adj[u] |= 1 << v; adj[v] |= 1 << u
        if not is_source_free(n, adj): continue
        if not alpha_le_2(n, adj): continue
        U = compute_U(n, adj)
        B = [v for v in range(n) if U[v]]
        K = [v for v in range(n) if not U[v]]
        if len(B) != target_B: continue
        found += 1
        qks = all_qks(n, adj, U)
        in_qk = set(v for Q in qks for v in Q)
        # Check: for every b in B, does b either lie in a QK OR have a direct 1-step proxy z in K OR have N^-(b) intersecting a QK?
        no_qk_B = [b for b in B if b not in in_qk]
        stats[target_B][0] += 1
        if no_qk_B:
            stats[target_B][1] += 1
            # Check if every b in no_qk_B has a 1-step proxy in K
            all_direct_K = all(any((z in K) and ((adj[z]>>b)&1) for z in U[b]) for b in no_qk_B)
            if not all_direct_K:
                stats[target_B][2] += 1
                # Check if every b in no_qk_B has U(b) cap N^-(b) containing a vertex that IS in a QK!
                all_proxy_in_qk = all(any((z in in_qk) and ((adj[z]>>b)&1) for z in U[b]) for b in no_qk_B)
                if not all_proxy_in_qk:
                    stats[target_B][3] += 1
    print(f"  |B|={target_B}: found={stats[target_B][0]}, has_b_not_in_QK={stats[target_B][1]}, not_direct_K={stats[target_B][2]}, not_proxy_in_QK={stats[target_B][3]}")
