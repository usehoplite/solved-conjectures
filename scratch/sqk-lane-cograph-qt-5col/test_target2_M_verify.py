import random

def out_cl(out, S):
    res = S
    m = S
    while m:
        b = m & -m
        u = b.bit_length() - 1
        m ^= b
        res |= out[u]
    return res

def all_qks_in_mask(n, out, mask, full_target):
    in_adj = [0]*n
    for u in range(n):
        if not ((mask >> u) & 1): continue
        for v in range(n):
            if ((mask >> v) & 1) and ((out[u] >> v) & 1):
                in_adj[v] |= (1 << u)
    reach2 = [0]*n
    for u in range(n):
        if not ((mask >> u) & 1): continue
        reach2[u] = ((1 << u) | out[u] | out_cl(out, out[u])) & full_target
    qks = []
    def dfs(S, cand, n2m):
        if n2m == full_target:
            qks.append(S)
        c = cand
        while c:
            b = c & -c
            u = b.bit_length() - 1
            c ^= b
            dfs(S | (1 << u), c & ~(out[u] | in_adj[u]), n2m | reach2[u])
    dfs(0, mask, 0)
    return qks

def random_cograph_undir(n, rng):
    if n == 1: return [0]
    k = rng.randint(1, n-1)
    g1 = random_cograph_undir(k, rng)
    g2 = random_cograph_undir(n-k, rng)
    join = rng.choice([True, False])
    adj = [0]*n
    for i in range(k): adj[i] = g1[i]
    for j in range(n-k): adj[k+j] = g2[j] << k
    if join:
        m1 = (1 << k) - 1
        m2 = ((1 << (n-k)) - 1) << k
        for i in range(k): adj[i] |= m2
        for j in range(k, n): adj[j] |= m1
    return adj

# Test on random source-free cograph joins D = D1 v D2 (no V1-QK, D2 has sources):
# Compute V1-twin classes and maximal classes M.
# Check:
#   - When |M| >= 2: is there ALWAYS a B* in M with Q(D2[B*]) <= Q(D) AND a QK of D inside V2 \ B*?
#   - When |M| == 1: is N^-_1(B*) == empty ALWAYS true?
rng = random.Random(2026)
valid = 0
m1_cnt = 0
m1_nonempty_in1 = 0
m2_cnt = 0
m2_no_disj_from_Bstar = 0
for _ in range(30000):
    n1 = rng.randint(3, 6)
    n2 = rng.randint(3, 6)
    n = n1 + n2
    u1 = random_cograph_undir(n1, rng)
    u2 = random_cograph_undir(n2, rng)
    out = [0]*n
    for i in range(n1):
        for j in range(i+1, n1):
            if (u1[i] >> j) & 1:
                r = rng.random()
                if r < 0.45: out[i] |= 1<<j
                elif r < 0.9: out[j] |= 1<<i
                else: out[i] |= 1<<j; out[j] |= 1<<i
    for i in range(n2):
        for j in range(i+1, n2):
            if (u2[i] >> j) & 1:
                r = rng.random()
                if r < 0.45: out[n1+i] |= 1<<(n1+j)
                elif r < 0.9: out[n1+j] |= 1<<(n1+i)
                else: out[n1+i] |= 1<<(n1+j); out[n1+j] |= 1<<(n1+i)
    for i in range(n1):
        for j in range(n1, n):
            r = rng.random()
            if r < 0.25: out[i] |= 1<<j
            elif r < 0.92: out[j] |= 1<<i
            else: out[i] |= 1<<j; out[j] |= 1<<i
    indeg = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: indeg[v] += 1
    if any(d == 0 for d in indeg): continue
    # check D2 has sources
    indeg2 = [0]*n2
    for i in range(n2):
        for j in range(n2):
            if (out[n1+i] >> (n1+j)) & 1: indeg2[j] += 1
    if all(d > 0 for d in indeg2): continue
    full = (1 << n) - 1
    m1 = (1 << n1) - 1
    if all_qks_in_mask(n, out, m1, full): continue
    valid += 1
    # Compute G_2 on V2
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_adj[v] |= (1 << u)
    g2 = [[(i != j) and ((out[n1+i] & in_adj[n1+j] & m1) != 0) for j in range(n2)] for i in range(n2)]
    cls = [-1]*n2
    classes = []
    for i in range(n2):
        if cls[i] != -1: continue
        c = len(classes)
        members = [i]
        cls[i] = c
        for j in range(i+1, n2):
            if not g2[i][j] and not g2[j][i]:
                cls[j] = c; members.append(j)
        classes.append(members)
    max_classes = []
    for c, mem in enumerate(classes):
        rep = mem[0]
        if all(g2[rep][classes[d][0]] for d in range(len(classes)) if d != c):
            max_classes.append(mem)
    if len(max_classes) == 1:
        m1_cnt += 1
        B = max_classes[0]
        if any((in_adj[n1+u] & m1) != 0 for u in B):
            m1_nonempty_in1 += 1
    else:
        m2_cnt += 1
        # Find B* in max_classes whose Q(D2[B*]) <= Q(D)
        m2 = ((1 << n2) - 1) << n1
        ok_any = False
        for B in max_classes:
            Bmask = sum(1 << (n1 + u) for u in B)
            qB = all_qks_in_mask(n, out, Bmask, Bmask)
            if all(out_cl(out, out_cl(out, q)) == full for q in qB):
                # Check if V2 \ B has a QK of D
                Rmask = m2 & ~Bmask
                qR = all_qks_in_mask(n, out, Rmask, full)
                if qR:
                    ok_any = True
                    break
        if not ok_any:
            m2_no_disj_from_Bstar += 1
            print("M>=2 FAIL: no QK in V2 \\ B*!")

print(f"Valid cograph joins (no V1-QK, D2 has sources): {valid}")
print(f"  |M|==1: {m1_cnt} (nonempty N^-_1(B*): {m1_nonempty_in1})")
print(f"  |M|>=2: {m2_cnt} (no QK in V2 \\ B*: {m2_no_disj_from_Bstar})")
