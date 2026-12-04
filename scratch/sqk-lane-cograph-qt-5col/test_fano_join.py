import random

# Fano lines on {0..6}
LINES = [
    {0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}
]

def out_cl(out, S):
    res = S
    m = S
    while m:
        b = m & -m
        u = b.bit_length() - 1
        m ^= b
        res |= out[u]
    return res

def has_v1_qk(n, n1, out):
    full = (1 << n) - 1
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_adj[v] |= (1 << u)
    reach2 = [(1 << u) | out[u] | out_cl(out, out[u]) for u in range(n1)]
    found = False
    def dfs(cand, n2m):
        nonlocal found
        if found: return
        if n2m == full: found = True; return
        c = cand
        while c:
            b = c & -c
            u = b.bit_length() - 1
            c ^= b
            dfs(c & ~(out[u] | in_adj[u]), n2m | reach2[u])
            if found: return
    dfs((1 << n1) - 1, 0)
    return found

rng = random.Random(42)
valid = 0
no_disj = 0
for _ in range(5000):
    n1, n2 = 7, 7
    n = 14
    out = [0]*n
    # Random D1 on V1
    p = rng.uniform(0.3, 1.0)
    for i in range(n1):
        for j in range(i+1, n1):
            if rng.random() < p:
                if rng.random() < 0.5: out[i] |= 1<<j
                else: out[j] |= 1<<i
    # Fano join: e_j -> L_j, (V1 \ L_j) -> e_j
    for j in range(n2):
        for i in range(n1):
            if i in LINES[j]: out[n1+j] |= 1<<i
            else: out[i] |= 1<<(n1+j)
    if has_v1_qk(n, n1, out): continue
    valid += 1
    full = (1 << n) - 1
    qks = [m for m in range(1, 1<<n2) if out_cl(out, out_cl(out, m<<n1)) == full]
    disj = any((q1 & q2) == 0 for i, q1 in enumerate(qks) for q2 in qks[i+1:])
    if not disj:
        no_disj += 1
        print(f"FOUND FANO D1 v E_7 WITH NO V1-QK AND NO DISJOINT PAIR! #qks={len(qks)}")
        break
print(f"Fano D1 v E_7: valid (no V1-QK) = {valid}, no_disj = {no_disj}")
