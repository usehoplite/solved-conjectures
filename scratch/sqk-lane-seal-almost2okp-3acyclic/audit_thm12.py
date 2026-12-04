import random

def ok_acyclic(n, adj, S):
    # Compute out-kernel of induced subdigraph on S (assuming acyclic or OKP via simple greedy/backtrack)
    # For acyclic S, topological order from sources
    S = set(S)
    indeg = {u: 0 for u in S}
    for u in S:
        for v in adj[u]:
            if v in S:
                indeg[v] += 1
    rem = set(S)
    K = set()
    while rem:
        srcs = [u for u in rem if indeg[u] == 0]
        if not srcs:
            return None # not acyclic
        u = srcs[0]
        K.add(u)
        to_del = {u} | (adj[u] & rem)
        for w in to_del:
            rem.remove(w)
            for z in adj[w]:
                if z in rem:
                    indeg[z] -= 1
    return K

def two_set_2okp(n, adj, V, A1, A2):
    V = set(V)
    A1 = set(A1) & V
    A2 = set(A2) & V
    def Np(S):
        res = set()
        for u in S:
            res |= (adj[u] & V)
        return res
    X = A2 - Np(A1)
    tA1 = A1 | X
    tA2 = A2 - X
    U = tA1 - Np(tA2)
    KU = ok_acyclic(n, adj, U)
    Wp = tA2 - Np(KU)
    KWp = ok_acyclic(n, adj, Wp)
    Q1 = KU | KWp
    B1 = tA1 - KU
    Y = tA2 - KWp
    Y0 = Y - Np(B1)
    KY0 = ok_acyclic(n, adj, Y0)
    B1p = B1 - Np(KY0)
    KB1p = ok_acyclic(n, adj, B1p)
    Q2 = KY0 | KB1p
    return Q1, Q2

def is_qk(n, adj, Q):
    for u in Q:
        for v in Q:
            if v in adj[u]:
                return False
    r1 = set(Q)
    for u in Q:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    return len(r2) == n

def peel_sf(n, adj, V):
    rem = set(V)
    I = set()
    S_iso = set()
    while True:
        # find sources of rem
        has_in = set()
        for u in rem:
            for v in adj[u]:
                if v in rem:
                    has_in.add(v)
        srcs = [u for u in rem if u not in has_in]
        if not srcs:
            break
        # active first? or isolated first?
        act = [u for u in srcs if (adj[u] & rem)]
        if act:
            u = act[0]
            I.add(u)
            rem -= ({u} | (adj[u] & rem))
        else:
            for u in srcs:
                S_iso.add(u)
                rem.remove(u)
    return I, S_iso, rem

# Test random Almost-2-Acyclic digraphs where peel_Rx fails AND Y <= S_H!
# Specifically, test if in peel_H, B1_H or B2_H can fail to 2-reach x while the other has size > n//2!
# Let's first test our 4-cycle + k-vertices gadget for R_sf(H):
# R_sf(H): c0 -> c1 -> c2 -> c3 -> c0, c1 -> v_i -> c0 (or similar)
# Actually let's just search over small 2-acyclic source-free R_sf for (Q1, Q2) where:
# Q1 misses N^-[x] (i.e. some v not in N^+[Q1]) and |Q2| > |R_sf|/2!
found = 0
for trial in range(5000):
    k = random.randint(5, 10)
    # 2-acyclic on 0..k-1: A1 = 0..a-1, A2 = a..k-1
    a = random.randint(2, k-2)
    adj = [set() for _ in range(k)]
    for i in range(a):
        for j in range(i+1, a):
            if random.random() < 0.3: adj[i].add(j)
    for i in range(a, k):
        for j in range(i+1, k):
            if random.random() < 0.3: adj[i].add(j)
    for i in range(a):
        for j in range(a, k):
            if random.random() < 0.25: adj[i].add(j)
            if random.random() < 0.25: adj[j].add(i)
    # check source-free
    has_in = set()
    for u in range(k): has_in |= adj[u]
    if len(has_in) < k: continue
    Q1, Q2 = two_set_2okp(k, adj, range(k), range(a), range(a, k))
    r1_1 = set(Q1)
    for u in Q1: r1_1 |= adj[u]
    r1_2 = set(Q2)
    for u in Q2: r1_2 |= adj[u]
    # Check if |Q1| > k//2 and there is v not in r1_2 (so if N^-(x)={v}, Q2 doesn't 2-reach x!)
    if len(Q1) > k // 2 and len(r1_2) < k:
        print(f"FOUND R_sf k={k}: |Q1|={len(Q1)} > {k//2}, |Q2|={len(Q2)}, |V\\N+[Q2]|={k-len(r1_2)}")
        found += 1
        if found >= 3: break
    if len(Q2) > k // 2 and len(r1_1) < k:
        print(f"FOUND R_sf k={k}: |Q2|={len(Q2)} > {k//2}, |Q1|={len(Q1)}, |V\\N+[Q1]|={k-len(r1_1)}")
        found += 1
        if found >= 3: break
print("Total found:", found)
