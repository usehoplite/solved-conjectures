from fractions import Fraction
import subprocess

def build_d17():
    names = ['v'] + [f'u{i}' for i in range(4)] + [f'a{i}' for i in range(5)] + [f'b{i}' for i in range(5)] + ['x', 'w']
    idx = {nm: i for i, nm in enumerate(names)}
    n = len(names)
    arcs = set()
    def add(x, y):
        arcs.add((idx[x], idx[y]))

    for i in range(5):
        add('v', f'a{i}')
    for i in range(4):
        add(f'u{i}', 'v')
        for k in range(5):
            add(f'u{i}', f'b{k}')
    for p, q in [('u0','u1'), ('u0','u2'), ('u1','u2'), ('u1','u3'), ('u2','u3'), ('u3','u0')]:
        add(p, q)
    u_beats = {0: {0, 1}, 1: {2, 3}, 2: {4, 0, 1}, 3: {2, 3, 4}}
    for i in range(4):
        for k in range(5):
            if k in u_beats[i]:
                add(f'u{i}', f'a{k}')
            else:
                add(f'a{k}', f'u{i}')
    for k in range(5):
        for step in (1, 2):
            l = (k + step) % 5
            add(f'a{k}', f'a{l}')
            add(f'b{k}', f'b{l}')
            add(f'a{k}', f'b{l}')
            add(f'b{k}', f'a{l}')

    # x and w:
    for i in range(4):
        add(f'u{i}', 'x')
        add(f'u{i}', 'w')
    for k in range(5):
        add(f'a{k}', 'x')
        add('x', f'b{k}')
        add('w', f'a{k}')
        add('w', f'b{k}')
    add('x', 'w')
    add('x', 'v')
    add('w', 'v')
    return names, n, arcs

names, n, arcs = build_d17()
for u, v in arcs:
    assert u != v and (v, u) not in arcs
out = [set() for _ in range(n)]
adj = [0] * n
for u, v in arcs:
    out[u].add(v)
    adj[u] |= (1 << v)
    adj[v] |= (1 << u)

def closed_out(S):
    r = set(S)
    for u in S: r |= out[u]
    return r
def two_out(S):
    return closed_out(closed_out(S))

indep = []
def dfs(i, cur, forb):
    if cur: indep.append(frozenset(cur))
    for v in range(i, n):
        if not ((forb >> v) & 1):
            dfs(v + 1, cur + [v], forb | adj[v] | (1 << v))
dfs(0, [], 0)
qks = [S for S in indep if len(two_out(S)) == n]
ext = [S for S in indep if any(S <= Q for Q in qks)]
print(f"D17: n={n}, |A|={len(arcs)}, |I*|={len(indep)}, |Q|={len(qks)}, |Ext|={len(ext)}")
print("Is {v} extendable to a QK?", frozenset({0}) in ext)
print("QKs containing v:", [sorted(S) for S in qks if 0 in S])

with open("scratch/sqk-lane-indep-games/D17.txt", "w") as f:
    f.write(f"{n} {len(arcs)}\n")
    for u, v in sorted(arcs):
        f.write(f"{u} {v}\n")
