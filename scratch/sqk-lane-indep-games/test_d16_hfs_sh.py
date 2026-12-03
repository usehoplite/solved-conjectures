from fractions import Fraction

# Exact rational simplex / or call our C++ solver? Let's write a small exact check + C++ LP call!
# Actually let's generate D_15 and D_16 and evaluate them using a tiny standalone C++ checker for exactness,
# AND verify the resulting NE with exact Fraction arithmetic in Python!

def build_d16(add_w=True):
    names = ['v'] + [f'u{i}' for i in range(4)] + [f'a{i}' for i in range(5)] + [f'b{i}' for i in range(5)]
    if add_w:
        names.append('w')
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
    for x, y in [('u0','u1'), ('u0','u2'), ('u1','u2'), ('u1','u3'), ('u2','u3'), ('u3','u0')]:
        add(x, y)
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

    if add_w:
        # w -> v and w -> a_0..a_4 (so {v} does NOT 2-cover w!)
        add('w', 'v')
        for k in range(5):
            add('w', f'a{k}')
        # u_0..u_3 -> w and b_0..b_4 -> w (so all Q_supp 1-cover w!)
        for i in range(4):
            add(f'u{i}', 'w')
        for k in range(5):
            add(f'b{k}', 'w')
    return names, n, arcs

for tag, add_w in [("D15", False), ("D16", True)]:
    names, n, arcs = build_d16(add_w)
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
    print(f"{tag}: n={n}, |A|={len(arcs)}, |I*|={len(indep)}, |Q|={len(qks)}, {{v}} is QK: {frozenset({0}) in qks}")

    # Write graph to file for C++ LP solver
    with open(f"scratch/sqk-lane-indep-games/{tag}.txt", "w") as f:
        f.write(f"{n} {len(arcs)}\n")
        for u, v in sorted(arcs):
            f.write(f"{u} {v}\n")
