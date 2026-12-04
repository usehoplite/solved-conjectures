import random
from probe_strongsim_d2_d3 import is_qk, reach1_set, two_acyclic_qk

# 1. Test if naive 2-acyclic |Q1|+|Q2| <= n holds WITH sinks!
rng = random.Random(123)
fails_with_sinks = 0
for t in range(200):
    m = rng.randint(4, 10)
    # random 2-acyclic SF core D_0
    k = rng.randint(2, m - 2)
    A = list(range(k))
    B = list(range(k, m))
    adj0 = [set() for _ in range(m)]
    for i in range(k):
        for j in range(i + 1, k):
            if rng.random() < 0.4: adj0[i].add(j)
    for i in range(k, m):
        for j in range(i + 1, m):
            if rng.random() < 0.4: adj0[i].add(j)
    for a in A:
        for b in B:
            r = rng.random()
            if r < 0.25: adj0[a].add(b)
            elif r < 0.50: adj0[b].add(a)
    in_deg = [0] * m
    for u in range(m):
        for v in adj0[u]: in_deg[v] += 1
    for v in range(m):
        if in_deg[v] == 0:
            u = rng.choice(B if v in A else A)
            adj0[v].discard(u); adj0[u].add(v)
    # attach 3 private sinks per vertex
    L = 3
    n = m * (1 + L)
    adj = [set(s) for s in adj0] + [set() for _ in range(m * L)]
    A_full = list(A)
    B_full = list(B)
    for v in range(m):
        for r in range(L):
            z = m + v * L + r
            adj[v].add(z)
            # put sinks of A in B and sinks of B in A!
            if v in A: B_full.append(z)
            else: A_full.append(z)
    Q1 = two_acyclic_qk(adj, A_full, B_full)
    Q2 = two_acyclic_qk(adj, B_full, A_full)
    if min(len(Q1), len(Q2)) * 2 > n:
        fails_with_sinks += 1
print(f"2-acyclic WITH 3 private sinks per vertex (put Z(A) in B, Z(B) in A): min(|Q1|,|Q2|)*2 > n in {fails_with_sinks}/200 trials")

# 2. WAIT A SECOND! Test putting ALL sinks in A vs B, OR putting sinks of A in A!
# Even better: test if EVERY oriented SF Delta^- <= 2 digraph has StrongSim (specifically 2-Disjoint-QK N^+-Cover)!
no_cover = 0
for t in range(200):
    m = rng.randint(5, 13)
    adj = [set() for _ in range(m)]
    # build random oriented Delta^- <= 2 SF digraph
    for v in range(m):
        d = rng.choice([1, 2, 2])
        cands = [u for u in range(m) if u != v and v not in adj[u] and u not in adj[v]]
        rng.shuffle(cands)
        for u in cands[:d]:
            adj[u].add(v)
    # ensure source-free
    in_deg = [0] * m
    for u in range(m):
        for v in adj[u]: in_deg[v] += 1
    if any(d == 0 for d in in_deg): continue
    # find QKs by random CL
    qks = set()
    for _ in range(150):
        order = list(range(m))
        rng.shuffle(order)
        rem = set(range(m))
        picked = []
        for v in order:
            if v in rem:
                picked.append(v); rem.remove(v); rem -= adj[v]
        Q = []
        for v in reversed(picked):
            if all(v not in adj[q] and q not in adj[v] for q in Q):
                Q.append(v)
        if is_qk(adj, Q):
            qks.add(frozenset(Q))
    qks = list(qks)
    found = False
    for i in range(len(qks)):
        r1 = reach1_set(adj, qks[i])
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]) and len(r1 | reach1_set(adj, qks[j])) == m:
                found = True; break
        if found: break
    if not found:
        no_cover += 1
        print(f"  NO 2-Disjoint-QK N^+-Cover found on trial {t}, m={m}")
print(f"Random oriented Delta^-<=2 SF digraphs missing 2-Disjoint-QK N^+-Cover: {no_cover}/200")
