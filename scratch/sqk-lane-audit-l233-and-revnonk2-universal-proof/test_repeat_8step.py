def dag_sources(n, in_adj, mask):
    return sum((1 << v) for v in range(n) if ((mask >> v) & 1) and (in_adj[v] & mask) == 0)

def nplus(n, out_adj, mask):
    res = 0
    for v in range(n):
        if (mask >> v) & 1:
            res |= out_adj[v]
    return res

def dag_kernel(n, out_adj, in_adj, mask):
    rem, ker = mask, 0
    while rem:
        s = dag_sources(n, in_adj, rem)
        ker |= s
        rem &= ~(s | nplus(n, out_adj, s))
    return ker

def is_acyclic(n, in_adj, mask):
    rem = mask
    while rem:
        s = dag_sources(n, in_adj, rem)
        if s == 0: return False
        rem &= ~s
    return True

def bad_set(n, out_adj, in_adj, V1):
    V2 = ((1 << n) - 1) ^ V1
    return dag_kernel(n, out_adj, in_adj, V2) & dag_sources(n, in_adj, V2 & ~nplus(n, out_adj, V1))

def block_swap(n, in_adj, V1, s):
    V2 = ((1 << n) - 1) ^ V1
    S = sum((1 << u) for u in range(n) if ((V1 >> u) & 1) and (in_adj[u] & V2) == (1 << s))
    return (V1 ^ S) | (1 << s), S

def bits_to_names(mask, names):
    return [names[i] for i in range(len(names)) if (mask >> i) & 1]

names = ['a', 'k', 'b', 's', 'p1', 'p2', 'q1', 'u0', 'u1', 'z', 'q2', 'w0', 'q3', 'w1', 'd', 'q4', 'w2', 'q5', 'w3', 'x', 'v5', 'y5', 'y6', 'y5a', 'q6', 'y7', 'q7', 'w0b', 'y6b']
idx = {nm: i for i, nm in enumerate(names)}
n = len(names)

arcs_named = [
    ('k', 'a'), ('a', 'k'),
    ('k', 'b'), ('a', 'b'),
    ('q7', 'q2'), ('b', 'q4'), ('b', 'q7'), ('d', 'q7'), ('w3', 'q7'),
    ('p1', 's'),
    ('q1', 'u0'), ('q1', 'u1'), ('u0', 'u1'), ('u0', 'z'),
    ('u1', 'p1'), ('z', 'p1'), ('p2', 'p1'),
    ('b', 'z'),
    ('u0', 'p2'), ('b', 'p2'),
    ('q2', 'w0'), ('w0', 'u0'),
    ('q3', 'w1'), ('w1', 'p1'), ('z', 'q3'),
    ('a', 'u0'),
    ('q2', 'd'), ('w0', 'd'), ('a', 'd'), ('d', 'z'), ('d', 'p2'),
    ('q4', 'q1'), ('a', 'w3'), ('w3', 'q4'), ('w0', 'w3'), ('d', 'q4'),
    ('q1', 'q3'), ('q5', 'w2'), ('w2', 'q1'), ('b', 'q3'), ('d', 'q3'),
    ('q2', 'w0b'), ('q2', 'x'), ('w0b', 'x'), ('x', 'w1'),
    ('a', 'v5'), ('v5', 'q5'), ('q4', 'y5a'), ('q4', 'y5'), ('y5a', 'y5'), ('y5a', 'v5'), ('y5', 'q5'),
    ('v5', 'q6'), ('y5', 'q6'), ('q6', 'y6'), ('y6', 'q2'), ('z', 'y6'), ('q6', 'y6b'), ('y6b', 'w0b'),
    ('b', 'y7'), ('y5', 'y7'), ('w0b', 'y7'), ('y7', 'w2'), ('x', 'w2'),
]

out_adj = [0]*n; in_adj = [0]*n
for u, v in arcs_named:
    ui, vi = idx[u], idx[v]
    out_adj[ui] |= 1 << vi
    in_adj[vi] |= 1 << ui

V1 = sum(1 << idx[nm] for nm in ['a', 'u0', 'u1', 'w0', 'w0b', 'd', 'x', 'y5', 'y5a', 'y6b'])
all_m = (1 << n) - 1
V2 = all_m ^ V1
print("SF:", all(in_adj[i] != 0 for i in range(n)))
print("V1 acyclic:", is_acyclic(n, in_adj, V1), "V2 acyclic:", is_acyclic(n, in_adj, V2))
print("CIC:", (V1 & ~nplus(n, out_adj, V2)) == 0)

seq = ['s', 'q1', 'p1', 'q2', 'w1', 'y6', 'z', 'w2', 'q4', 'q7', 'q6', 'y7', 'x', 'q5', 'u1', 'p2', 'q3', 's']
for step, pname in enumerate(seq):
    B = bad_set(n, out_adj, in_adj, V1)
    print(f"t={step}: bad={bits_to_names(B, names)} | want={pname}")
    if not ((B >> idx[pname]) & 1):
        V2 = all_m ^ V1
        K2 = dag_kernel(n, out_adj, in_adj, V2)
        X = V2 & ~nplus(n, out_adj, V1)
        print(f"  FAILED! {pname} in V2={(V2>>idx[pname])&1}, in K2={(K2>>idx[pname])&1}, in X={(X>>idx[pname])&1}, in srcX={(dag_sources(n,in_adj,X)>>idx[pname])&1}")
        break
    V1, S = block_swap(n, in_adj, V1, idx[pname])
    print(f"  swapped {pname} -> kicked S={bits_to_names(S, names)}")
