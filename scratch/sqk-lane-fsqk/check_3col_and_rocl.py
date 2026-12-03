from fractions import Fraction
from itertools import permutations
import random

# 1. Inspect the 12-vertex 3-colorable digraph where K(D - C_i) had val = 2/3
arcs_12 = [
    (0,1),(0,7),(1,3),(1,5),(1,8),(2,0),(2,1),(3,2),(3,5),(3,11),
    (4,2),(4,5),(4,9),(5,7),(6,1),(6,4),(6,11),(8,3),(8,6),(8,10),
    (9,2),(9,5),(9,7),(10,6),(11,1)
]
n = 12
out = [0]*n
inn = [0]*n
for u, v in arcs_12:
    out[u] |= 1 << v
    inn[v] |= 1 << u

reach2 = [0]*n
adj = [0]*n
for u in range(n):
    r2 = (1 << u) | out[u]
    for w in range(n):
        if (out[u] >> w) & 1:
            r2 |= out[w]
    reach2[u] = r2
    adj[u] = (1 << u) | out[u] | inn[u]

all_mask = (1 << n) - 1
qks = []
def dfs(cur, cov, avail):
    if cov == all_mask:
        qks.append(cur)
        return
    uncov = all_mask ^ cov
    v = (uncov & -uncov).bit_length() - 1
    cands = avail
    best_c = None
    # pick most constrained
    tmp = uncov
    best_cnt = 100
    while tmp:
        b = tmp & -tmp
        vv = b.bit_length() - 1
        tmp ^= b
        cc = 0
        for u in range(n):
            if ((avail >> u) & 1) and ((reach2[u] >> vv) & 1):
                cc |= 1 << u
        cnt = cc.bit_count()
        if cnt == 0:
            return
        if cnt < best_cnt:
            best_cnt = cnt
            best_c = cc
            if cnt == 1:
                break
    cur_avail = avail
    c = best_c
    while c:
        b = c & -c
        u = b.bit_length() - 1
        c ^= b
        cur_avail &= ~b
        dfs(cur | b, cov | reach2[u], cur_avail & ~adj[u])

dfs(0, 0, all_mask)
qks.sort(key=lambda x: (x.bit_count(), x))
min_qks = []
for q in qks:
    if not any((m & q) == m for m in min_qks):
        min_qks.append(q)

disj = [(a, b) for i, a in enumerate(min_qks) for b in min_qks[i+1:] if (a & b) == 0]
print(f"12-vertex 3-col digraph: |minQ|={len(min_qks)}, disjoint_pairs={len(disj)}")
if disj:
    a, b = disj[0]
    qa = [i for i in range(n) if (a >> i) & 1]
    qb = [i for i in range(n) if (b >> i) & 1]
    print(f"  Example disjoint QKs: Q1={qa} (cols {[i%3 for i in qa]}), Q2={qb} (cols {[i%3 for i in qb]})")

# 2. Test Minimalized ROCL on exhaustive n=4 source-free digraphs
# Variant A: run CL, then iteratively drop any u in Q if Q\{u} is still a QK
def is_qk(n, reach2, q):
    cov = 0
    for u in range(n):
        if (q >> u) & 1:
            cov |= reach2[u]
    return cov == (1 << n) - 1

def cl_min(n, out, inn, reach2, perm):
    def rec(alive):
        if alive == 0:
            return 0
        for v in perm:
            if (alive >> v) & 1:
                u = v
                break
        q_sub = rec(alive & ~((1 << u) | out[u]))
        if (q_sub & inn[u]) == 0:
            return q_sub | (1 << u)
        return q_sub
    q = rec((1 << n) - 1)
    # drop redundant vertices in reverse perm order
    for v in reversed(perm):
        if ((q >> v) & 1) and is_qk(n, reach2, q ^ (1 << v)):
            q ^= (1 << v)
    return q

# Test on 0<->1, 0->2, 1->2, 2->3 and on all n=4 source-free digraphs
worst_rocl_min = Fraction(0)
worst_D = None
viol_min = 0
perms4 = list(permutations(range(4)))
for a in range(1, 8):
    for b in range(1, 8):
        for c in range(1, 8):
            for d in range(1, 8):
                in_bits = [a, b, c, d]
                out4 = [0]*4
                in4 = [0]*4
                for v in range(4):
                    bit = 0
                    for u in range(4):
                        if u == v: continue
                        if (in_bits[v] >> bit) & 1:
                            in4[v] |= 1 << u
                            out4[u] |= 1 << v
                        bit += 1
                r2 = [0]*4
                for u in range(4):
                    rr = (1 << u) | out4[u]
                    for w in range(4):
                        if (out4[u] >> w) & 1:
                            rr |= out4[w]
                    r2[u] = rr
                cnt = [0]*4
                for p in perms4:
                    q = cl_min(4, out4, in4, r2, p)
                    for v in range(4):
                        if (q >> v) & 1:
                            cnt[v] += 1
                mx = Fraction(max(cnt), 24)
                if mx > Fraction(1, 2):
                    viol_min += 1
                if mx > worst_rocl_min:
                    worst_rocl_min = mx
                    worst_D = (out4[:], cnt[:])
print(f"Exhaustive n=4 Minimalized ROCL: worst={worst_rocl_min} ({float(worst_rocl_min):.6f}), viol(>1/2)={viol_min}")
if worst_D and worst_rocl_min > Fraction(1, 2):
    out4, cnt = worst_D
    arcs = [(u, v) for u in range(4) for v in range(4) if (out4[u] >> v) & 1]
    print(f"  worst n=4 arcs: {arcs}, counts/24: {cnt}")
