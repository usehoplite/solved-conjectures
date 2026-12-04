import random
from itertools import combinations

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
    reach2 = [0]*n1
    for u in range(n1):
        reach2[u] = (1 << u) | out[u] | out_cl(out, out[u])
    found = False
    def dfs(cand, n2m):
        nonlocal found
        if found: return
        if n2m == full:
            found = True; return
        c = cand
        while c:
            b = c & -c
            u = b.bit_length() - 1
            c ^= b
            dfs(c & ~(out[u] | in_adj[u]), n2m | reach2[u])
            if found: return
    dfs((1 << n1) - 1, 0)
    return found

# Test 1: Can we construct D = D1 v E_m (source-free, NO V1-QK) with NO singleton QK in E_m
# by making EVERY vertex in E_m have a twin (so E_m = 2*k vertices in k twin pairs)?
rng = random.Random(101)
twin_ok = 0
for trial in range(20000):
    n1 = rng.randint(4, 7)
    k = rng.randint(2, 4) # k twin pairs => n2 = 2k
    n2 = 2 * k
    n = n1 + n2
    out = [0]*n
    for i in range(n1):
        for j in range(i+1, n1):
            if rng.random() < 0.7:
                if rng.random() < 0.5: out[i] |= 1<<j
                else: out[j] |= 1<<i
    for p in range(k):
        u1, u2 = n1 + 2*p, n1 + 2*p + 1
        for i in range(n1):
            if rng.random() < 0.35:
                out[i] |= (1<<u1) | (1<<u2)
            else:
                out[u1] |= (1<<i); out[u2] |= (1<<i)
    # check sf
    indeg = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: indeg[v] += 1
    if any(d == 0 for d in indeg): continue
    if has_v1_qk(n, n1, out): continue
    twin_ok += 1
    # Check QKs in V2!
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n2):
        S = mask << n1
        if out_cl(out, out_cl(out, S)) == full:
            qks.append(mask)
    min_sz = min(bin(q).count("1") for q in qks)
    disj = any((q1 & q2) == 0 for i, q1 in enumerate(qks) for q2 in qks[i+1:])
    if twin_ok <= 3:
        print(f"Twin example #{twin_ok}: n1={n1}, n2={n2} ({k} twin pairs), #qks={len(qks)}, min_sz={min_sz}, has_disj={disj}")
    if not disj:
        print("WHOA! NO DISJOINT PAIR IN TWIN EXAMPLE!")
        break

print(f"Total valid twin-pair D1 v E_{{2k}} (no V1-QK): {twin_ok}")

# Test 2: Check whether in a TWIN-FREE D1 v E_m (no V1-QK), a vertex u* with MAX |N^+(u*)|
# is ALWAYS a singleton QK of D!
# Wait: earlier we proved u* reaches ALL of E_m in <=2 steps if u* has no twin!
# Could u* fail to reach some w in V1 in <=2 steps?! Let's check!
max_deg_fails = 0
valid_tf = 0
for trial in range(40000):
    n1 = rng.randint(4, 7)
    n2 = rng.randint(2, 5)
    n = n1 + n2
    out = [0]*n
    for i in range(n1):
        for j in range(i+1, n1):
            if rng.random() < 0.65:
                r = rng.random()
                if r < 0.45: out[i] |= 1<<j
                elif r < 0.9: out[j] |= 1<<i
                else: out[i] |= 1<<j; out[j] |= 1<<i
    for i in range(n1):
        for j in range(n1, n):
            r = rng.random()
            if r < 0.3: out[i] |= 1<<j
            elif r < 0.9: out[j] |= 1<<i
            else: out[i] |= 1<<j; out[j] |= 1<<i
    indeg = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: indeg[v] += 1
    if any(d == 0 for d in indeg): continue
    if has_v1_qk(n, n1, out): continue
    valid_tf += 1
    # Check max out-degree vertex u* in V2
    full = (1 << n) - 1
    degs = [(bin(out[n1+j]).count("1"), n1+j) for j in range(n2)]
    maxd = max(d for d, _ in degs)
    # Check if there is a unique max-deg vertex (no twins at top)
    top = [u for d, u in degs if d == maxd]
    # Check if EVERY u in top with no twin is a QK of D!
    for u in top:
        # check if u has a twin in V2
        has_twin = any(v != u and out[v] == out[u] for _, v in degs)
        if not has_twin:
            if out_cl(out, out_cl(out, 1 << u)) != full:
                max_deg_fails += 1
                if max_deg_fails <= 3:
                    print(f"Max-deg twin-free u={u} NOT a QK! n1={n1}, n2={n2}")
print(f"Valid D1 v E_m (no V1-QK): {valid_tf}, max-deg twin-free NOT a QK: {max_deg_fails}")
