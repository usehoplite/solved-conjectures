import random

def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        if u != v:
            out[u] |= (1 << v)
            inn[v] |= (1 << u)
    return n, out, inn

def all_qks(n, out, inn):
    reach1 = [(1 << i) | out[i] for i in range(n)]
    reach2 = [0] * n
    adj = [0] * n
    for i in range(n):
        r = reach1[i]
        o = out[i]
        while o:
            j = (o & -o).bit_length() - 1
            o &= o - 1
            r |= out[j]
        reach2[i] = r
        adj[i] = (1 << i) | out[i] | inn[i]
    all_mask = (1 << n) - 1
    res = []
    def dfs(v, cur, cov, avail):
        if cov == all_mask:
            res.append(cur)
        if v >= n:
            return
        rem = avail & (~((1 << v) - 1))
        if cov != all_mask:
            mc = cov
            t = rem
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                mc |= reach2[u]
            if mc != all_mask:
                return
        if not rem:
            return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur | (1 << u), cov | reach2[u], avail & ~adj[u])
        dfs(u + 1, cur, cov, avail & ~(1 << u))
    dfs(0, 0, 0, all_mask)
    return res, reach1, reach2

def max_match(n, q_mask, nb):
    mr = [-1] * n
    vmq = ((1 << n) - 1) & ~q_mask
    def aug(u, vis):
        cand = nb[u] & vmq & ~vis[0]
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            vis[0] |= (1 << v)
            if mr[v] == -1 or aug(mr[v], vis):
                mr[v] = u
                return True
        return False
    m = 0
    qm = q_mask
    while qm:
        u = (qm & -qm).bit_length() - 1
        qm &= qm - 1
        if aug(u, [0]):
            m += 1
    return m

# 1. Test explicit candidate to break "out-kernel min QK => H1":
# Idea: q1, q2, q3 -> u -> a1, a2, with a1 -> w1, a2 -> w2, and q1 -> x1, q2 -> x2, q3 -> x3,
# and each x_i, w_j points into q's to be source-free!
# Wait: even simpler, take T_1 (0->1->2->0, 0->3, 1->4, 2->5): Q={0,5} wasn't an out-kernel because 2,4 weren't 1-dominated.
# What if we try our 10-vertex construction:
# Q = {q0, q1, q2, a0, a1} (size 5)
# u: q0,q1,q2 -> u, u -> a0,a1
# a0 -> w0, a1 -> w1, and w0 -> q0, w1 -> q1
# q0 -> x0 -> q1, q1 -> x1 -> q2, q2 -> x2 -> q0
# Wait: then N^+(Q) = {u, w0, w1, x0, x1, x2} = V\Q! So Q IS an out-kernel!
arcs = [
    (0, 5), (1, 5), (2, 5), # q0,q1,q2 -> u(5)
    (5, 3), (5, 4),         # u(5) -> a0(3), a1(4)
    (3, 6), (4, 7),         # a0 -> w0(6), a1 -> w1(7)
    (6, 0), (7, 1),         # w0 -> q0, w1 -> q1
    (0, 8), (8, 1),         # q0 -> x0(8) -> q1
    (1, 9), (9, 2),         # q1 -> x1(9) -> q2
    (2, 10), (10, 0),       # q2 -> x2(10) -> q0
]
n, out, inn = make_digraph(11, arcs)
qks, r1, r2 = all_qks(n, out, inn)
min_sz = min(bin(q).count('1') for q in qks)
Q_cand = (1<<0)|(1<<1)|(1<<2)|(1<<3)|(1<<4)
print(f"OutKernel test 1 (n=11): min_qk={min_sz}, cand_sz=5, cand_is_qk={Q_cand in qks}")
# Wait: check what smaller QK exists!
for q in qks:
    if bin(q).count('1') == min_sz:
        verts = [i for i in range(n) if (q >> i) & 1]
        print("  min QK:", verts)
        break

# Try another out-kernel min QK candidate:
# Make q0, q1, q2 a directed cycle? No, Q must be independent!
# Make x0, x1, x2 NOT able to cover each other!
# Actually, let's test with a quick random/SA search specifically on digraphs where Q = {0..k-1} IS an out-kernel!
# Construction: fix independent set Q = {0..k-1}, V\Q = {k..n-1},
# force a0=0, a1=1 to have N^-(0) = N^-(1) = {k} (so Q FAILS H1!),
# and force every v in V\Q to have at least one in-neighbor in Q (so Q is an out-kernel!).
# Then optimize remaining arcs to maximize min_qk up to k!
rng = random.Random(999)
for k, n in [(3, 7), (4, 9), (5, 11), (4, 10), (5, 12)]:
    found = False
    for restart in range(200):
        out = [0] * n
        inn = [0] * n
        def add(u, v):
            out[u] |= (1 << v); inn[v] |= (1 << u)
        # k -> 0, k -> 1 (only in-neighbor of 0 and 1!)
        add(k, 0); add(k, 1)
        # Every v in k..n-1 needs an in-neighbor in 0..k-1
        for v in range(k, n):
            u = rng.randrange(k)
            if v == k and u < 2: u = 2 # oriented: avoid digon with 0,1
            add(u, v)
        # Every q in 2..k-1 needs an in-neighbor in k..n-1
        for q in range(2, k):
            v = rng.randrange(k, n)
            if not ((out[q] >> v) & 1):
                add(v, q)
            else:
                v2 = k + ((v - k + 1) % (n - k))
                add(v2, q)
        # Random extra arcs inside V\Q and from V\Q to 2..k-1 and from 0..k-1 to V\Q
        for u in range(k, n):
            for v in range(k, n):
                if u != v and rng.random() < 0.25 and not ((out[v] >> u) & 1):
                    add(u, v)
        if not all(inn[i] != 0 for i in range(n)):
            continue
        qks, r1, r2 = all_qks(n, out, inn)
        min_sz = min(bin(q).count('1') for q in qks)
        if min_sz == k:
            print(f"FOUND OUT-KERNEL MIN QK FAILING H1! k={k}, n={n}, out={out}")
            found = True
            break
    if not found:
        print(f"Out-kernel min QK H1-fail search (k={k}, n={n}): 0 hits in 200 random builds")

# 2. Check T_4 (n=15) for Hd2 (undirected dist <= 2) vs Hd3 (undirected dist <= 3)
def check_hd2_hd3(name, n, arcs):
    _, out, inn = make_digraph(n, arcs)
    qks, _, _ = all_qks(n, out, inn)
    undir = [out[i] | inn[i] for i in range(n)]
    nb_d2 = [0] * n
    nb_d3 = [0] * n
    for i in range(n):
        d1 = undir[i]
        d2 = d1
        t = d1
        while t:
            j = (t & -t).bit_length() - 1; t &= t - 1
            d2 |= undir[j]
        d3 = d2
        t = d2
        while t:
            j = (t & -t).bit_length() - 1; t &= t - 1
            d3 |= undir[j]
        nb_d2[i] = d2 & ~(1 << i)
        nb_d3[i] = d3 & ~(1 << i)
    d2_any = any(max_match(n, q, nb_d2) == bin(q).count('1') for q in qks)
    d3_any = any(max_match(n, q, nb_d3) == bin(q).count('1') for q in qks)
    print(f"{name} (n={n}, min_qk={min(bin(q).count('1') for q in qks)}): Hd2_any={d2_any}, Hd3_any={d3_any}")

for k in [3, 4]:
    n = 3 + 3*k
    arcs = [(0,1),(1,2),(2,0)]
    for i in range(3):
        for j in range(k):
            arcs.append((i, 3 + i*k + j))
    check_hd2_hd3(f"T_{k}", n, arcs)
