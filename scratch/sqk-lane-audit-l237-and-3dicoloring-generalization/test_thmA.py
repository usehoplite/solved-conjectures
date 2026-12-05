def is_dag(verts, adj):
    indeg = {u: 0 for u in verts}
    for u in verts:
        for v in adj[u]:
            if v in indeg:
                indeg[v] += 1
    q = [u for u in verts if indeg[u] == 0]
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

def out_kernel(verts, adj, in_adj):
    rem = set(verts)
    K = set()
    while rem:
        srcs = [u for u in rem if not any(w in rem for w in in_adj[u])]
        assert srcs, "Not a DAG!"
        for s in srcs:
            K.add(s)
        to_del = set(srcs)
        for s in srcs:
            for v in adj[s]:
                if v in rem:
                    to_del.add(v)
        rem -= to_del
    return K

def analyze(V1, V2, adj, in_adj):
    assert is_dag(V1, adj), f"V1 not DAG: {V1}"
    assert is_dag(V2, adj), f"V2 not DAG: {V2}"
    for v in V1:
        assert any(u in V2 for u in in_adj[v]), f"{v} in V1 not cross-in-covered"
    K2 = out_kernel(V2, adj, in_adj)
    X = {v for v in V2 if not any(u in V1 for u in in_adj[v])}
    srcX = {v for v in X if not any(u in X for u in in_adj[v])}
    return K2, X, srcX

def step(V1, V2, P, adj, in_adj):
    K2, X, srcX = analyze(V1, V2, adj, in_adj)
    assert P and P <= (K2 & srcX), f"Invalid P={P}, K2={K2}, srcX={srcX}, K2&srcX={K2&srcX}"
    S = {v for v in V1 if (in_adj[v] & V2) <= P}
    V1_new = (V1 - S) | P
    V2_new = (V2 - P) | S
    return V1_new, V2_new, S

V = ['r', 'v', 'y', 'u', 'a', 'p', 'w', 'z', 'q', 'd1', 'd2']
edges = [
    ('d2', 'r'), ('r', 'd2'), ('r', 'd1'), ('d2', 'd1'),
    ('d1', 'q'),
    ('p', 'v'),
    ('p', 'y'),
    ('r', 'y'),
    ('p', 'u'),
    ('y', 'u'),
    ('y', 'q'),
    ('u', 'w'), ('u', 'z'),
    ('q', 'w'), ('q', 'z'),
    ('w', 'p'), ('z', 'p'),
    ('w', 'a'), ('a', 'q'), ('p', 'a'), ('r', 'a'),
]
adj = {u: set() for u in V}
in_adj = {u: set() for u in V}
for a, b in edges:
    adj[a].add(b)
    in_adj[b].add(a)

for u in V:
    assert in_adj[u], f"{u} is a source!"

V1 = {'r', 'v', 'y', 'u', 'a'}
V2 = {'p', 'w', 'z', 'q', 'd1', 'd2'}

for t, P in enumerate([{'p'}, {'w', 'z'}, {'q'}, {'v'}]):
    K2, X, srcX = analyze(V1, V2, adj, in_adj)
    print(f"t={t}: V1={sorted(V1)}, V2={sorted(V2)}")
    print(f"     K2={sorted(K2)}, X={sorted(X)}, K2&srcX={sorted(K2 & srcX)}")
    if not (P <= (K2 & srcX)):
        print(f"  FAILED at t={t}: wanted P={P}, available={sorted(K2 & srcX)}")
        break
    V1, V2, S = step(V1, V2, P, adj, in_adj)
    print(f"     P={sorted(P)} -> S={sorted(S)}")
