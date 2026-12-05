import random
from fractions import Fraction
from probe_seal_t2 import all_qks, n_plus_closed, n_plus2_closed, has_alpha_le_2

# Part 1: Find the TIGHTEST B4-C4 alpha<=2 graph for max(M_av, 0.5*(M_av+M_hit))
# Try graphs where R0 cap R_z1 is empty or large, S0 is large, etc., including z0=z1 and z0!=z1.
def eval_graph_tightness(n, adj, z0=4, iters=200):
    V = set(range(n))
    qks = all_qks(n, adj)
    qks_av = [Q for Q in qks if z0 not in Q]
    qks_hit = [Q for Q in qks if z0 in Q]
    av_covs = [n_plus_closed(adj, Q) for Q in qks_av]
    hit_covs = [n_plus_closed(adj, Q) for Q in qks_hit]
    P = sorted(V - {z0})
    w = {v: 1.0 for v in P}
    min_mix = 1.0
    min_av = 1.0
    best_w = None
    for _ in range(iters):
        tot = sum(w.values())
        bi_av = max(range(len(qks_av)), key=lambda i: sum(w[v] for v in av_covs[i] if v in w))
        bi_hit = max(range(len(qks_hit)), key=lambda i: sum(w[v] for v in hit_covs[i] if v in w))
        va = sum(w[v] for v in av_covs[bi_av] if v in w) / tot
        vh = sum(w[v] for v in hit_covs[bi_hit] if v in w) / tot
        vm = max(va, 0.5 * (va + vh))
        if va < min_av: min_av = va
        if vm < min_mix:
            min_mix = vm
            best_w = {v: round(w[v]/tot, 4) for v in P}
        c1, c2 = av_covs[bi_av], hit_covs[bi_hit]
        for v in P:
            c = (1.0 if v in c1 else 0.0) if va >= 0.5*(va+vh) else 0.5*((1.0 if v in c1 else 0.0) + (1.0 if v in c2 else 0.0))
            w[v] *= (0.85 ** c)
    return min_av, min_mix, best_w

# Build a family of tight graphs:
# 1. Lane 234 9v witness (R_z1 = {6,7,8} in A_K or S0, 0 -> R_z1)
def make_9v_l234(in_S0=False):
    adj = {i: set() for i in range(9)}
    adj[0].add(1); adj[1].add(2); adj[2].add(3); adj[3].add(0)
    # z0 = 4 blocks I0={0,2}; z1 = 5 blocks I1={1,3}
    adj[4] |= {0, 1, 2, 3, 5}
    adj[5] |= {0, 1, 2, 3, 4} # digon 4<->5 so both are kings
    # R_z1 = {6,7,8}: C3 6->7->8->6, all -> 5, all -> {1,3}, 0,2 -> {6,7,8}
    for u, v in [(6,7),(7,8),(8,6)]:
        adj[u] |= {v, 5, 1, 3}
        adj[0].add(u); adj[2].add(u)
        if not in_S0:
            adj[4].add(u) # in A_K
    V = set(range(9))
    assert has_alpha_le_2(9, adj)
    kings = {u for u in range(9) if n_plus2_closed(adj, {u}) == V}
    assert kings == {4, 5, 6, 7, 8}, f"kings={kings}"
    assert 4 not in n_plus2_closed(adj, {0, 2})
    assert 5 not in n_plus2_closed(adj, {1, 3})
    return adj

for in_S0 in [False, True]:
    adj = make_9v_l234(in_S0)
    ma, mm, bw = eval_graph_tightness(9, adj)
    print(f"9v L234 (in_S0={in_S0}): min_av={ma:.4f}, min_mix={mm:.4f}, w={bw}")

# 2. Try 9v with Paley T7 in S0 (n = 12: B={0,1,2,3}, z0=4, S0=T7 {5..11})!
def make_paley_S0(z0_eq_z1=True):
    # n = 13: B={0,1,2,3}, z0=4, r=5 (->4, ->B, ->S0? No, S0->5!), S0={6..12} Paley T7
    adj = {i: set() for i in range(13)}
    adj[0].add(1); adj[1].add(2); adj[2].add(3); adj[3].add(0)
    adj[4] |= {0, 1, 2, 3}
    adj[4].add(6) # so 4 -> 6 -> 5 makes 4 a king!
    adj[5] |= {4, 0, 1, 2, 3}
    QR = {1, 2, 4}
    for i in range(7):
        u = 6 + i
        for j in range(7):
            if (j - i) % 7 in QR:
                adj[u].add(6 + j)
        # B -> u
        for b in [0, 1, 2, 3]:
            adj[b].add(u)
        # u -> 5 (so 5 doesn't cover S0, and 5 needs to 2-reach S0 via B!)
        adj[u].add(5)
    V = set(range(13))
    assert has_alpha_le_2(13, adj)
    kings = {u for u in range(13) if n_plus2_closed(adj, {u}) == V}
    assert kings == set(range(4, 13)), f"kings={kings}"
    assert 4 not in n_plus2_closed(adj, {0, 2})
    assert 4 not in n_plus2_closed(adj, {1, 3})
    return adj

adj_p = make_paley_S0()
ma, mm, bw = eval_graph_tightness(13, adj_p)
print(f"13v Paley-S0 (z0=z1): min_av={ma:.4f}, min_mix={mm:.4f}")

# Part 2: Question 3A — Is K3_bidir the ONLY obstruction to 2-dicoloring in Delta^- <= 2 SF digraphs?
# Let's test 5000 random kernel-admitting Delta^- <= 2 SF digraphs (with digons, n=4..12) for 2-dicoloring!
def is_acyclic(verts, adj):
    indeg = {u: 0 for u in verts}
    for u in verts:
        for v in adj[u]:
            if v in indeg:
                indeg[v] += 1
    q = [u for u, d in indeg.items() if d == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        for v in adj[u]:
            if v in indeg:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(verts)

def is_2_dicolorable(n, adj):
    for mask in range(1 << (n - 1)):
        c0 = {i for i in range(n) if not (mask & (1 << i))}
        c1 = set(range(n)) - c0
        if is_acyclic(c0, adj) and is_acyclic(c1, adj):
            return True
    return False

def has_k3_bidir(n, adj):
    for u in range(n):
        for v in range(u+1, n):
            if v in adj[u] and u in adj[v]:
                for w in range(v+1, n):
                    if w in adj[u] and u in adj[w] and w in adj[v] and v in adj[w]:
                        return True
    return False

rng = random.Random(31415)
tested_3a = 0
non_2dicol_no_k3 = 0
non_2dicol_with_k3 = 0
for _ in range(3000):
    n = rng.randint(4, 11)
    k_sz = rng.randint(1, n - 2)
    K = list(range(k_sz))
    H = list(range(k_sz, n))
    adj = {i: set() for i in range(n)}
    # Every v in H gets 1 in-neighbor from K, and 0 or 1 in-neighbor from H (or another from K)
    for v in H:
        u1 = rng.choice(K)
        adj[u1].add(v)
        if rng.random() < 0.8:
            u2 = rng.choice([x for x in range(n) if x != v and x != u1])
            adj[u2].add(v)
    # Every q in K gets 1 or 2 in-neighbors from H
    for q in K:
        d = rng.choice([1, 2])
        for u in rng.sample(H, min(d, len(H))):
            adj[u].add(q)
    # Check SF and Delta^- <= 2 and K is kernel
    tested_3a += 1
    if not is_2_dicolorable(n, adj):
        if has_k3_bidir(n, adj):
            non_2dicol_with_k3 += 1
        else:
            non_2dicol_no_k3 += 1
            print("FOUND non-2-dicolorable without K3_bidir!", n, adj)
            break

print(f"Question 3A: tested {tested_3a} kernel-admitting Delta^-<=2 SF digraphs: non_2dicol_with_k3={non_2dicol_with_k3}, non_2dicol_no_k3={non_2dicol_no_k3}")
