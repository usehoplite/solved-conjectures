n = 17
out = [0] * n
inn = [0] * n

def add(u, v):
    out[u] |= (1 << v)
    inn[v] |= (1 << u)

QR = [1, 2, 4]
for i in range(7):
    for d in QR:
        add(i, (i + d) % 7)
    add(i, 7 + i)

# K_Q = {1, 2, 4}
add(7 + 6, 1)
add(7 + 5, 2)
add(7 + 3, 4)

# r0 in B_3**, r1 in B_5**, r2 in B_6**
ks = [3, 5, 6]
for t, a in enumerate(ks):
    r = 14 + t
    add(r, a)
    add(r, 0) # KILL u_0 + r_t!
    for d in QR:
        add(7 + (a + d) % 7, r)

def n2(S):
    n1 = S
    for u in range(n):
        if (S >> u) & 1:
            n1 |= out[u]
    r = n1
    for u in range(n):
        if (n1 >> u) & 1:
            r |= out[u]
    return r

def E_mask(i):
    return sum(1 << (7 + (i + d) % 7) for d in [0, 1, 2, 4])

all_mask = (1 << n) - 1
Q_mask = ((1 << 7) - 1) << 7

for i in range(7):
    Xi = all_mask & ~n2(1 << i)
    QmEi = Q_mask & ~E_mask(i)
    Bi = (Xi & inn[i]) & ~n2(QmEi)
    inKQ = (inn[i] & QmEi) != 0
    print(f"u_{i}: inKQ={inKQ} |B_i**|={Bi.bit_count()}")

adj = [out[u] | inn[u] | (1 << u) for u in range(n)]
out2 = [n2(1 << v) for v in range(n)]
in2 = [0] * n
for v in range(n):
    r = (1 << v) | inn[v]
    r2 = r
    for u in range(n):
        if (r >> u) & 1:
            r2 |= inn[u]
    in2[v] = r2

qks = []
def dfs_qk(S, C, cov):
    uncov = all_mask & ~cov
    if uncov == 0:
        qks.append(S)
        return
    best_v, best_cnt = -1, 100
    m = uncov
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        m ^= lsb
        cnt = (C & in2[v]).bit_count()
        if cnt == 0:
            return
        if cnt < best_cnt:
            best_cnt = cnt
            best_v = v
            if cnt == 1:
                break
    opts = C & in2[best_v]
    curC = C
    m = opts
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        m ^= lsb
        dfs_qk(S | (1 << u), curC & ~adj[u], cov | out2[u])
        curC &= ~(1 << u)

dfs_qk(0, all_mask, 0)
def fmt(S):
    res = []
    for v in range(n):
        if (S >> v) & 1:
            res.append(f"u{v}" if v < 7 else (f"q{v-7}" if v < 14 else f"r{v-14}"))
    return "{" + ",".join(res) + "}"

max_av = max(7 - (S & Q_mask).bit_count() for S in qks)
print(f"Total QKs = {len(qks)}, max_avoid_Q = {max_av}")
for S in qks:
    av = 7 - (S & Q_mask).bit_count()
    if av >= 4:
        print(f"  av={av}: {fmt(S)}")
