n = 21
out = [0] * n
inn = [0] * n
def add(u, v):
    out[u] |= (1 << v)
    inn[v] |= (1 << u)

qr = {1, 2, 4}
for i in range(7):
    add(7 + i, i)               # u_i -> q_i
    add(14 + i, 7 + i)          # r_i -> u_i
    add((i + 1) % 7, 14 + i)    # q_{i+1} -> r_i
    add((i + 2) % 7, 14 + i)    # q_{i+2} -> r_i
    add((i + 4) % 7, 14 + i)    # q_{i+4} -> r_i
    for d in qr:
        j = (i + d) % 7
        add(7 + i, 7 + j)       # U = Paley_7
        add(14 + i, 14 + j)     # R = Paley_7
        add(7 + i, 14 + j)      # u_i -> r_j for u_i -> u_j

def nplus_closed(S):
    res = S
    tmp = S
    while tmp:
        lb = tmp & -tmp
        res |= out[lb.bit_length() - 1]
        tmp ^= lb
    return res

def npp_closed(S):
    return nplus_closed(nplus_closed(S))

all_m = (1 << n) - 1
adj = [out[i] | inn[i] for i in range(n)]

# Check alpha(D)
max_is = 0
def dfs_is(sz, avail):
    global max_is
    if sz + avail.bit_count() <= max_is: return
    if sz > max_is: max_is = sz
    while avail:
        lb = avail & -avail
        v = lb.bit_length() - 1
        avail ^= lb
        dfs_is(sz + 1, avail & ~adj[v])
dfs_is(0, all_m)
print("alpha(D) =", max_is, "source_free =", all(inn[i] != 0 for i in range(n)))

# Check Z_0 = V \ N++[u_0] and R_0 = V \ N+[W_0]
W0 = (1<<7)|(1<<8)|(1<<9)|(1<<11)
R0 = all_m & ~nplus_closed(W0)
Z0 = all_m & ~npp_closed(1 << 7)
print("R_0:", [v for v in range(n) if (R0 >> v) & 1])
print("Z_0:", [v for v in range(n) if (Z0 >> v) & 1])

# Check all QKs avoiding E_0 = {0,1,2,4}
E0 = (1<<0)|(1<<1)|(1<<2)|(1<<4)
avE0 = []
def dfs_qk(cur, avail):
    if npp_closed(cur) == all_m:
        avE0.append(cur)
    if npp_closed(cur | avail) != all_m:
        return
    while avail:
        lb = avail & -avail
        v = lb.bit_length() - 1
        avail ^= lb
        dfs_qk(cur | lb, avail & ~adj[v])
dfs_qk(0, all_m & ~E0)
print("QKs avoiding E_0:", len(avE0))
for F in avE0[:5]:
    print("  F:", [i for i in range(7) if (F>>i)&1], [i for i in range(7) if (F>>(7+i))&1], [i for i in range(7) if (F>>(14+i))&1])
