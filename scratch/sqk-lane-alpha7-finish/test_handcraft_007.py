from itertools import combinations

# 0..6: u0..u6, 7..13: q0..q6, 14..20: r0(B3), r0'(B0), r1(B1), r2(B2), r4(B4), r5(B5), r6(B6)
# Actually let's index r_i = 14 + i for i in 0..6, where r_i in B_i**!
# So r3 is the "hub" (was r0 above)!
n = 21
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

# r_i = 14 + i in B_i**
for i in range(7):
    add(14 + i, i)

# r3: q0 -> r3, r3 -> u0, r3 -> r0, r5, r6
add(7 + 0, 14 + 3)
add(14 + 3, 0)
for b in [0, 5, 6]:
    add(14 + 3, 14 + b)

# r5: q2 -> r5, r5 -> u2, r5 -> r1, r2
add(7 + 2, 14 + 5)
add(14 + 5, 2)
for b in [1, 2]:
    add(14 + 5, 14 + b)

# r6: q1 -> r6, r6 -> u1, r6 -> r4
add(7 + 1, 14 + 6)
add(14 + 6, 1)
add(14 + 6, 14 + 4)

# r0: q1, q2, q4 -> r0
for q in [1, 2, 4]:
    add(7 + q, 14 + 0)

# r1: q3, q5 -> r1, r1 -> r3
for q in [3, 5]:
    add(7 + q, 14 + 1)
add(14 + 1, 14 + 3)

# r2: q3, q4 -> r2, r2 -> r3
for q in [3, 4]:
    add(7 + q, 14 + 2)
add(14 + 2, 14 + 3)

# r4: q5 -> r4, r4 -> u5, r4 -> r3
add(7 + 5, 14 + 4)
add(14 + 4, 5)
add(14 + 4, 14 + 3)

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

print("Checking B_i**:")
for i in range(7):
    Xi = all_mask & ~n2(1 << i)
    QmEi = Q_mask & ~E_mask(i)
    Bi = (Xi & inn[i]) & ~n2(QmEi)
    members = [v - 14 for v in range(14, 21) if (Bi >> v) & 1]
    print(f"  u_{i}: B_{i}** = {['r'+str(m) for m in members]}")

# Check alpha
adj = [out[u] | inn[u] | (1 << u) for u in range(n)]
def fmt(S):
    res = []
    for v in range(n):
        if (S >> v) & 1:
            res.append(f"u{v}" if v < 7 else (f"q{v-7}" if v < 14 else f"r{v-14}"))
    return "{" + ",".join(res) + "}"

best_alpha = 0
best_set = 0
def dfs_alpha(cand, sz, cur):
    global best_alpha, best_set
    if sz + cand.bit_count() <= best_alpha:
        return
    if cand == 0:
        if sz > best_alpha:
            best_alpha = sz
            best_set = cur
        return
    v = (cand & -cand).bit_length() - 1
    dfs_alpha(cand & ~adj[v], sz + 1, cur | (1 << v))
    dfs_alpha(cand & ~(1 << v), sz, cur)
dfs_alpha(all_mask, 0, 0)
print(f"alpha(D) = {best_alpha}, witness = {fmt(best_set)}")

# Enumerate all QKs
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
max_av = max(7 - (S & Q_mask).bit_count() for S in qks)
pure_R_av = [7 - (S & Q_mask).bit_count() for S in qks if (S & ((1<<7)-1)) == 0]
print(f"Pure-R QKs: count={len(pure_R_av)}, max_av={max(pure_R_av) if pure_R_av else -1}")
print(f"Total QKs = {len(qks)}, max_avoid_Q = {max_av}")
for S in qks:
    av = 7 - (S & Q_mask).bit_count()
    if av >= 5:
        print(f"  av={av}: {fmt(S)}")
