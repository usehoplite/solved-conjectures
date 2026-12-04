import random

def out_cl(out, S):
    res = S; m = S
    while m:
        b = m & -m; u = b.bit_length() - 1; m ^= b; res |= out[u]
    return res

def all_qks_in_mask(n, out, mask, full_target):
    in_adj = [0]*n
    for u in range(n):
        if not ((mask >> u) & 1): continue
        for v in range(n):
            if ((mask >> v) & 1) and ((out[u] >> v) & 1): in_adj[v] |= (1 << u)
    reach2 = [0]*n
    for u in range(n):
        if not ((mask >> u) & 1): continue
        reach2[u] = ((1 << u) | out[u] | out_cl(out, out[u])) & full_target
    qks = []
    def dfs(S, cand, n2m):
        if n2m == full_target: qks.append(S)
        c = cand
        while c:
            b = c & -c; u = b.bit_length() - 1; c ^= b
            dfs(S | (1 << u), c & ~(out[u] | in_adj[u]), n2m | reach2[u])
    dfs(0, mask, 0)
    return qks

# Test D = D1 v (P2 U P2) and D1 v (P3 U P3) when |M| >= 2:
# Check:
#   (a) Does some SECOND B2 in M have Q(D2[B2]) <= Q(D)?
#   (b) Does some Q_R in Q(D2[V2 \ B*]) lie in Q(D)?
#   (c) Does D2[V2 \ B*] ALWAYS contain a QK of D?
rng = random.Random(999)
m2_cnt = 0
second_B2_works = 0
q_in_QR_works = 0
any_in_R_works = 0
for _ in range(40000):
    n1 = rng.randint(4, 6)
    n2 = 4
    n = n1 + n2
    out = [0]*n
    # P2 U P2: 0->1, 2->3
    out[n1+0] |= 1<<(n1+1)
    out[n1+2] |= 1<<(n1+3)
    for i in range(n1):
        for j in range(i+1, n1):
            if rng.random() < 0.7:
                if rng.random() < 0.5: out[i] |= 1<<j
                else: out[j] |= 1<<i
    for i in range(n1):
        for j in range(n1, n):
            if rng.random() < 0.35: out[i] |= 1<<j
            else: out[j] |= 1<<i
    indeg = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: indeg[v] += 1
    if any(d == 0 for d in indeg): continue
    full = (1 << n) - 1
    m1 = (1 << n1) - 1
    if all_qks_in_mask(n, out, m1, full): continue
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_adj[v] |= (1 << u)
    g2 = [[(i != j) and ((out[n1+i] & in_adj[n1+j] & m1) != 0) for j in range(n2)] for i in range(n2)]
    cls = [-1]*n2; classes = []
    for i in range(n2):
        if cls[i] != -1: continue
        c = len(classes); mem = [i]; cls[i] = c
        for j in range(i+1, n2):
            if not g2[i][j] and not g2[j][i]: cls[j] = c; mem.append(j)
        classes.append(mem)
    max_classes = [mem for c, mem in enumerate(classes) if all(g2[mem[0]][classes[d][0]] for d in range(len(classes)) if d != c)]
    if len(max_classes) < 2: continue
    m2_cnt += 1
    # Count how many B in max_classes have Q(D2[B]) <= Q(D)
    good_B = []
    for B in max_classes:
        Bmask = sum(1 << (n1 + u) for u in B)
        qB = all_qks_in_mask(n, out, Bmask, Bmask)
        if all(out_cl(out, out_cl(out, q)) == full for q in qB):
            good_B.append(Bmask)
    if len(good_B) >= 2: second_B2_works += 1
    Bstar = good_B[0]
    m2 = ((1 << n2) - 1) << n1
    Rmask = m2 & ~Bstar
    qR_induced = all_qks_in_mask(n, out, Rmask, Rmask)
    if any(out_cl(out, out_cl(out, q)) == full for q in qR_induced):
        q_in_QR_works += 1
    if all_qks_in_mask(n, out, Rmask, full):
        any_in_R_works += 1
print(f"P2 U P2 with |M|>=2: total={m2_cnt}, >=2 good max classes={second_B2_works}, some Q in Q(D2[R]) works={q_in_QR_works}, any QK in R works={any_in_R_works}")
