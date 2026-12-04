from fractions import Fraction

def build_21v():
    # Q = 0..6, U = 7..13 (Paley_7), R = 14..20 (Paley_7)
    n = 21
    out = [0] * n
    inn = [0] * n
    def add(u, v):
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    qr = {1, 2, 4}
    for i in range(7):
        add(7 + i, i)          # u_i -> q_i
        add(14 + i, 7 + i)     # r_i -> u_i
        for d in qr:
            j = (i + d) % 7
            add(7 + i, 7 + j)  # u_i -> u_j (Paley_7)
            add(14 + i, 14 + j)# r_i -> r_j (Paley_7)
            # u_k -> r_i for k in N-_U(i), i.e. i = (k + d) % 7 -> u_i -> r_j!
            add(7 + i, 14 + j) # u_i -> r_j whenever u_i -> u_j!
        # Also r_i -> q_k for k in Q \ E_{u_i} so r_i dominates Q \ E_{u_i}
        for d in {3, 5, 6}:
            add(14 + i, (i + d) % 7)
    return n, out, inn

def nplus_closed(out, S):
    res = S
    tmp = S
    while tmp:
        lb = tmp & -tmp
        u = lb.bit_length() - 1
        res |= out[u]
        tmp ^= lb
    return res

def npp_closed(out, S):
    return nplus_closed(out, nplus_closed(out, S))

def get_all_qks(n, out, inn):
    all_m = (1 << n) - 1
    adj = [(out[i] | inn[i]) for i in range(n)]
    qks = []
    def dfs(cur, avail):
        if npp_closed(out, cur) == all_m:
            qks.append(cur)
        if npp_closed(out, cur | avail) != all_m:
            return
        while avail:
            lb = avail & -avail
            v = lb.bit_length() - 1
            avail ^= lb
            dfs(cur | lb, avail & ~adj[v])
    dfs(0, all_m)
    return qks

n, out, inn = build_21v()
print("21v source-free:", all(inn[i] != 0 for i in range(n)))
qks = get_all_qks(n, out, inn)
print("Total QKs of 21v:", len(qks))
q_mask = (1 << 7) - 1
min_fq = min((F & q_mask).bit_count() for F in qks)
print("min |F & Q| =", min_fq, "-> max |Q \\ F| =", 7 - min_fq, "/ 7")

# Check if any QK avoids E_{u_0} = {0,1,2,4}
E0 = (1<<0)|(1<<1)|(1<<2)|(1<<4)
avoids_E0 = [F for F in qks if (F & E0) == 0]
print("QKs avoiding E_{u_0}:", len(avoids_E0))

# Print sample QKs with smallest |F & Q|
for F in qks[:500]:
    if (F & q_mask).bit_count() == min_fq:
        qs = [i for i in range(7) if (F >> i) & 1]
        us = [i for i in range(7) if (F >> (7+i)) & 1]
        rs = [i for i in range(7) if (F >> (14+i)) & 1]
        print(f"  sample QK: Q={qs} U={us} R={rs}")
        break

# Check if uniform over all QKs with min |F & Q| (or symmetry) achieves <= 1/2 on Q
best_qks = [F for F in qks if (F & q_mask).bit_count() == min_fq]
print("Number of QKs with min |F & Q|:", len(best_qks))
for i in range(7):
    cnt = sum(1 for F in best_qks if (F >> i) & 1)
    print(f"  q_{i}: {cnt}/{len(best_qks)} = {Fraction(cnt, len(best_qks))}")

# Check alpha(D)
adj = [(out[i] | inn[i]) for i in range(n)]
max_is = 0
def dfs_is(cur_sz, avail):
    global max_is
    if cur_sz + avail.bit_count() <= max_is:
        return
    if cur_sz > max_is:
        max_is = cur_sz
    while avail:
        lb = avail & -avail
        v = lb.bit_length() - 1
        avail ^= lb
        dfs_is(cur_sz + 1, avail & ~adj[v])
dfs_is(0, (1 << n) - 1)
print("alpha(21v) =", max_is)
