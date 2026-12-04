from fractions import Fraction

n = 21
out = [0] * n
inn = [0] * n
def add(u, v):
    out[u] |= (1 << v)
    inn[v] |= (1 << u)

qr = {1, 2, 4}
for i in range(7):
    add(7 + i, i)          # u_i -> q_i (sole in-neighbor of q_i!)
    add(14 + i, 7 + i)     # r_i -> u_i
    add(i, 14 + i)         # q_i -> r_i (so alpha(D) = 7, and N+(R) cap Q = empty!)
    for d in qr:
        j = (i + d) % 7
        add(7 + i, 7 + j)  # U = Paley_7
        add(14 + i, 14 + j)# R = Paley_7
        add(7 + i, 14 + j) # u_i -> r_j whenever u_i -> u_j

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
qks = []
def dfs(cur, avail):
    if npp_closed(cur) == all_m:
        qks.append(cur)
    if npp_closed(cur | avail) != all_m:
        return
    while avail:
        lb = avail & -avail
        v = lb.bit_length() - 1
        avail ^= lb
        dfs(cur | lb, avail & ~adj[v])
dfs(0, all_m)

q_mask = (1 << 7) - 1
E0 = (1<<0)|(1<<1)|(1<<2)|(1<<4)
print("source_free:", all(inn[i] != 0 for i in range(n)))
print("Total QKs:", len(qks))
print("QKs avoiding E0:", sum(1 for F in qks if (F & E0) == 0))
min_fq = min((F & q_mask).bit_count() for F in qks)
print("min |F & Q|:", min_fq)
for F in qks:
    if (F & q_mask).bit_count() == min_fq:
        qs = [i for i in range(7) if (F >> i) & 1]
        us = [i for i in range(7) if (F >> (7+i)) & 1]
        rs = [i for i in range(7) if (F >> (14+i)) & 1]
        print(f"  sample min-|F&Q| QK: Q={qs} U={us} R={rs}")
        break

# Also verify all 7 kings fail King RL!
for i in range(7):
    W = (1 << (7+i)) | (1 << (7+(i+1)%7)) | (1 << (7+(i+2)%7)) | (1 << (7+(i+4)%7))
    R_i = all_m & ~nplus_closed(W)
    # Print R_i
    if i == 0:
        print("R_0:", [v for v in range(n) if (R_i >> v) & 1])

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
print("alpha(D) =", max_is)
