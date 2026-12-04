from itertools import product

QR = {1, 2, 4}
E = [frozenset((i + d) % 7 for d in (0, 1, 2, 4)) for i in range(7)]
QmE = [frozenset(range(7)) - E[i] for i in range(7)]

# Check Lane 39's Q-Block Pigeonhole:
# For each i, a back-arc q_w -> u_i with w in Q\E_i blocks u_i UNLESS q_w is 2-dominated by Q\E_i.
# Wait: in Lane 39, "Q\E_i is source-locked in D[X_i]", meaning in D[X_i], Q\E_i has no in-arcs from X_i!
# Wait: q_w -> u_j -> q_j is a 2-path THROUGH u_j (which is NOT in X_i, it's in N++[u_i])!
# So q_w -> u_j -> q_j DOES 2-dominate q_j in D!
# Let's check for all 2^21 possible Q\E_i -> U back-arc subsets what max |K_Q| is
# when no QK of D[U U Q] avoids >= 5 vertices of Q and |K_succ| <= 1 (assuming R can block the rest).

# Wait: first verify our 20-vertex (0,1,6) witness!
n = 20
out = [0] * n
inn = [0] * n
def add(u, v):
    out[u] |= (1 << v)
    inn[v] |= (1 << u)

for i in range(7):
    for d in QR:
        add(i, (i + d) % 7)
    add(i, 7 + i)

# q6 -> u1 (so u1 in K_Q)
add(7 + 6, 1)
# r_t in B_i** for i in [0, 2, 3, 4, 5, 6]
kr_list = [0, 2, 3, 4, 5, 6]
for t, i in enumerate(kr_list):
    r = 14 + t
    add(r, i)
    for d in QR:
        add(7 + (i + d) % 7, r)

def n2(S):
    n1 = S
    for u in range(n):
        if (S >> u) & 1: n1 |= out[u]
    r = n1
    for u in range(n):
        if (n1 >> u) & 1: r |= out[u]
    return r

all_mask = (1 << n) - 1
Q_mask = ((1 << 7) - 1) << 7
adj = [out[u] | inn[u] | (1 << u) for u in range(n)]

best_alpha = 0
def dfs_alpha(cand, sz):
    global best_alpha
    if sz + cand.bit_count() <= best_alpha: return
    if cand == 0: best_alpha = max(best_alpha, sz); return
    v = (cand & -cand).bit_length() - 1
    dfs_alpha(cand & ~adj[v], sz + 1)
    dfs_alpha(cand & ~(1 << v), sz)
dfs_alpha(all_mask, 0)

print(f"20v (0,1,6) witness: alpha={best_alpha}, source_free={all(inn[v]!=0 for v in range(n))}")
for i in range(7):
    Xi = all_mask & ~n2(1 << i)
    Em = sum(1 << (7 + q) for q in E[i])
    QmEi = Q_mask & ~Em
    Bi = (Xi & inn[i]) & ~n2(QmEi)
    inKQ = (inn[i] & QmEi) != 0
    print(f"  u_{i}: inKQ={inKQ}, |B_i**|={Bi.bit_count()}")

# Check if any QK contains u_i and avoids E_i
out2 = [n2(1 << v) for v in range(n)]
in2 = [0] * n
for v in range(n):
    r = (1 << v) | inn[v]
    r2 = r
    for u in range(n):
        if (r >> u) & 1: r2 |= inn[u]
    in2[v] = r2

qks = []
def dfs_qk(S, C, cov):
    uncov = all_mask & ~cov
    if uncov == 0: qks.append(S); return
    best_v, best_cnt = -1, 100
    m = uncov
    while m:
        lsb = m & -m; v = lsb.bit_length() - 1; m ^= lsb
        cnt = (C & in2[v]).bit_count()
        if cnt == 0: return
        if cnt < best_cnt:
            best_cnt, best_v = cnt, v
            if cnt == 1: break
    opts = C & in2[best_v]
    curC = C
    m = opts
    while m:
        lsb = m & -m; u = lsb.bit_length() - 1; m ^= lsb
        dfs_qk(S | (1 << u), curC & ~adj[u], cov | out2[u])
        curC &= ~(1 << u)

dfs_qk(0, all_mask, 0)
ui_succ = []
for i in range(7):
    Em = sum(1 << (7 + q) for q in E[i])
    ok = any(((S >> i) & 1) and ((S & Em) == 0) for S in qks)
    if ok: ui_succ.append(i)
max_av = max(7 - (S & Q_mask).bit_count() for S in qks)
print(f"Total QKs={len(qks)}, u_i-avoiding-E_i kings={ui_succ}, max_avoid_Q={max_av}")
for S in qks:
    if 7 - (S & Q_mask).bit_count() >= 6:
        res = [f"u{v}" if v<7 else (f"q{v-7}" if v<14 else f"r{v-14}") for v in range(n) if (S>>v)&1]
        print(f"  av={7-(S&Q_mask).bit_count()}: {res}")
