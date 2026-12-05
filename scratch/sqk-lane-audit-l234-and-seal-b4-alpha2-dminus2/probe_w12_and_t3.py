import random
from itertools import combinations

def n_plus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return res

def n_plus2_closed(adj, S):
    n1 = n_plus_closed(adj, S)
    res = set(n1)
    for u in n1:
        res |= adj[u]
    return res

def all_qks_general(n, adj):
    V = set(range(n))
    # Backtracking over independent sets
    qks = []
    # Precompute undirected neighbors
    undir = {u: set(adj[u]) for u in range(n)}
    for u in range(n):
        for v in adj[u]:
            undir[v].add(u)
    def bt(idx, cur, forbid):
        if idx == n:
            if cur and n_plus2_closed(adj, cur) == V:
                qks.append(frozenset(cur))
            return
        bt(idx + 1, cur, forbid)
        if idx not in forbid:
            bt(idx + 1, cur | {idx}, forbid | undir[idx])
    bt(0, set(), set())
    return qks

def analyze_sp(n, adj, K):
    V = set(range(n))
    qks = all_qks_general(n, adj)
    covs = [n_plus_closed(adj, Q) for Q in qks]
    sp_all = []
    sp_kpart = []
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]) and (covs[i] | covs[j]) == V:
                sp_all.append((qks[i], qks[j]))
                if K <= (qks[i] | qks[j]):
                    sp_kpart.append((qks[i], qks[j]))
    return qks, sp_all, sp_kpart

# Construct W12:
# H = C1 U C2, C1 = (0->1->2->0), C2 = (3->4->5->3)
# K = {6, 7, 8, 9, 10, 11}
# Make every K-partition fail!
# Idea: 6,7,8 have N^-(6)={0}, N^-(7)={1}, N^-(8)={2} and 6->1, 7->2, 8->0 (W6_KSwap on C1!)
# AND 9,10,11 have N^-(9)={3}, N^-(10)={4}, N^-(11)={5} and 9->4, 10->5, 11->3 (W6_KSwap on C2!)
# WAIT: if C1 and C2 are disconnected, K-partition works independently on each!
# To KILL K-partition, couple K between C1 and C2!
# Let's test coupling: 6,7,8 have d^- = 1 from C1, and out-arcs to C2 (or mixed), OR digons!
# Let's search quickly for a 12-vertex sink-free kernel-admitting Delta^- <= 2 digraph with 0 K-partition SP pairs!
def find_w12():
    rng = random.Random(234)
    K = {6, 7, 8, 9, 10, 11}
    for attempt in range(5000):
        adj = {i: set() for i in range(12)}
        # C1: 0->1->2->0, C2: 3->4->5->3
        adj[0].add(1); adj[1].add(2); adj[2].add(0)
        adj[3].add(4); adj[4].add(5); adj[5].add(3)
        # Assign each v in H=0..5 a unique in-neighbor in K=6..11 (bijection! so sink-free!)
        perm = list(range(6, 12))
        rng.shuffle(perm)
        for v, q in enumerate(perm):
            adj[q].add(v)
        # Assign each q in K 1 or 2 in-neighbors in H (bias toward d^- = 1 to kill K-partition!)
        for q in range(6, 12):
            d = 1 if rng.random() < 0.85 else 2
            for u in rng.sample(range(6), d):
                adj[u].add(q)
        # Quick check: any fixed-K mate?
        # Every u = (u1, u2) in C1 x C2 must either have B(u) hitting I(H, u) or failing 2-cov
        qks, sp_all, sp_kpart = analyze_sp(12, adj, K)
        if len(sp_kpart) == 0:
            print(f"FOUND W12 at attempt {attempt}! |QKs|={len(qks)}, |SP|={len(sp_all)}, |SP_Kpart|={len(sp_kpart)}")
            print("adj:", {u: sorted(adj[u]) for u in range(12)})
            print("Example SP pair:", sp_all[0] if sp_all else None)
            return adj
    return None

w12 = find_w12()

# Also check: can we build a SMALLER than 12v sink-free kernel-admitting Delta^-<=2 digraph with 0 K-partition SP pairs?
# Test n = 6, 8, 9, 10!
for n, cycles in [(6, [[0,1,2]]), (8, [[0,1,2,3,4]]), (9, [[0,1,2],[3,4,5]]), (10, [[0,1,2],[3,4,5]])]:
    H = [v for c in cycles for v in c]
    K = set(range(len(H), n))
    rng = random.Random(100 + n)
    found = False
    for attempt in range(2000):
        adj = {i: set() for i in range(n)}
        for c in cycles:
            for i in range(len(c)):
                adj[c[i]].add(c[(i+1)%len(c)])
        # Every q in K gets >= 1 out-arc to H, and every v in H gets 1 in-arc from K
        if len(K) > len(H): continue
        # partition H into |K| non-empty parts
        ks = list(K)
        for idx, v in enumerate(H):
            q = ks[idx] if idx < len(ks) else rng.choice(ks)
            adj[q].add(v)
        for q in K:
            d = 1 if rng.random() < 0.85 else 2
            for u in rng.sample(H, d):
                adj[u].add(q)
        qks, sp_all, sp_kpart = analyze_sp(n, adj, K)
        if len(sp_kpart) == 0:
            print(f"FOUND n={n} 0-Kpart witness! |SP|={len(sp_all)}, adj={ {u:sorted(adj[u]) for u in range(n)} }")
            found = True
            break
    if not found:
        print(f"n={n}: no 0-Kpart witness in 2000 trials")
