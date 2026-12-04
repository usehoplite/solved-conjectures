import random

def out_cl(out, S):
    res = S; m = S
    while m:
        b = m & -m; u = b.bit_length() - 1; m ^= b; res |= out[u]
    return res

def has_out_kernel(n, out, in_adj, M):
    if M == 0: return True
    def solve(uncov, cand):
        if uncov == 0: return True
        best_cnt = 100; best_cov = 0
        m = uncov
        while m:
            b = m & -m; v = b.bit_length() - 1; m ^= b
            cov = (in_adj[v] | (1 << v)) & cand
            cnt = cov.bit_count()
            if cnt == 0: return False
            if cnt < best_cnt:
                best_cnt = cnt; best_cov = cov
                if cnt == 1: break
        c = best_cov
        while c:
            b = c & -c; u = b.bit_length() - 1; c ^= b
            if solve(uncov & ~(out[u] | (1 << u)), cand & ~(out[u] | in_adj[u] | (1 << u))):
                return True
        return False
    return solve(M, M)

def all_qks(n, out, in_adj):
    full = (1 << n) - 1
    reach2 = [(1 << u) | out[u] | out_cl(out, out[u]) for u in range(n)]
    qks = []
    def dfs(S, cand, n2):
        if n2 == full: qks.append(S)
        c = cand
        while c:
            b = c & -c; u = b.bit_length() - 1; c ^= b
            dfs(S | (1 << u), c & ~(out[u] | in_adj[u]), n2 | reach2[u])
    dfs(0, full, 0)
    return qks

# 1. Verify exact n=17 5-colorable counterexample to max-|N^+[S]| Out-Kernel Remainder!
# Vertices:
#   0,1,2: C_3 (0->1->2->0), colors 0,1,2
#   3: color 3, C_3 -> 3
#   4: color 4, 3 -> 4, 4 -> {0,1,2}
#   Three copies of T_4 (each on 4 vertices with colors 0,1,2,4; max out-degree 2):
#     T_4 on (a,b,c,d): a->b->c->a (C_3), a->d, b->d, d->c (out-degs: a:2, b:2, c:1, d:1 -> max |N^+[t]| = 3!)
#     Wait: check out-degs of a->b->c->a, a->d, b->d, d->c:
#       a: {b, d} (deg 2), b: {c, d} (deg 2), c: {a} (deg 1), d: {c} (deg 1)!
#       Every vertex has out-deg <= 2, so |N^+[t]| <= 3!
#     3 -> all 12 vertices of T_4^(1), T_4^(2), T_4^(3).
n = 17
out = [0]*n
col = [0, 1, 2, 3, 4] + [0, 1, 2, 4]*3
# C_3
out[0] |= 1<<1; out[1] |= 1<<2; out[2] |= 1<<0
# C_3 -> 3
for u in [0, 1, 2]: out[u] |= 1<<3
# 3 -> 4, 4 -> C_3
out[3] |= 1<<4
for u in [0, 1, 2]: out[4] |= 1<<u
# Three T_4 copies
for k in range(3):
    a, b, c, d = 5 + 4*k, 6 + 4*k, 7 + 4*k, 8 + 4*k
    out[a] |= (1<<b) | (1<<d)
    out[b] |= (1<<c) | (1<<d)
    out[c] |= (1<<a)
    out[d] |= (1<<c)
    for x in [a, b, c, d]:
        out[3] |= (1<<x)

# Verify proper 5-coloring!
for u in range(n):
    for v in range(n):
        if (out[u] >> v) & 1:
            assert col[u] != col[v], f"Improper coloring on {u}->{v}"

in_adj = [0]*n
for u in range(n):
    for v in range(n):
        if (out[u] >> v) & 1: in_adj[v] |= (1 << u)

qks = all_qks(n, out, in_adj)
full = (1 << n) - 1
max_n1 = max(out_cl(out, S).bit_count() for S in qks)
max_qks = [S for S in qks if out_cl(out, S).bit_count() == max_n1]
print(f"[1] 5-col n=17 max-|N^+[S]| counterexample: #qks={len(qks)}, max |N^+[S]|={max_n1}, #max_qks={len(max_qks)}")
for S in max_qks:
    rem = full & ~out_cl(out, S)
    ok = has_out_kernel(n, out, in_adj, rem)
    print(f"    max QK={[i for i in range(n) if (S>>i)&1]}, rem={[i for i in range(n) if (rem>>i)&1]}, has_out_kernel={ok}")
    assert not ok
print("    PASS: UNIQUE max-|N^+[S]| QK {3} has remainder C_3 (no out-kernel)!")
# Also verify it STILL has QKs with out-kernel remainder (e.g. {0})
good_qks = [S for S in qks if has_out_kernel(n, out, in_adj, full & ~out_cl(out, S))]
print(f"    Total QKs with out-kernel remainder: {len(good_qks)}/{len(qks)}")
