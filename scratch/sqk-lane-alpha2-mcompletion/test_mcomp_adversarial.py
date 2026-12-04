# Check if M-Completion(G) is strictly smaller than Q(G) on small digraphs,
# and check if a digraph can have M-Completion(G) miss ALL high-coverage QKs!
# Specifically, test:
# 1. C_4[C_3] or Paley_7[v <- G] or bipartite/3-partite digraphs
# 2. Check for n=5 (all 59,049 oriented digraphs): how many have M-Completion(G) == empty?
#    How many have M-Completion(G) strictly smaller than max-IS Q(G)?
import random

def check_all_n5_oriented():
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    empty_cnt = 0
    miss_maxis_qk = 0
    for code in range(59049):
        out = [0] * 5
        adj = [0] * 5
        tmp = code
        for u, v in pairs:
            s = tmp % 3
            tmp //= 3
            if s == 1:
                out[u] |= (1 << v)
                adj[u] |= (1 << v); adj[v] |= (1 << u)
            elif s == 2:
                out[v] |= (1 << u)
                adj[u] |= (1 << v); adj[v] |= (1 << u)
        npp = [0] * 5
        for u in range(5):
            r = out[u] | (1 << u)
            o = out[u]
            for v in range(5):
                if (o >> v) & 1:
                    r |= out[v]
            npp[u] = r
        # Find all QKs and all M-Completion QKs
        # Actually just check if M-Completion is empty!
        has_mc = False
        for u in range(5):
            mu = 31 & ~adj[u] & ~(1 << u)
            if mu == 0:
                if npp[u] == 31:
                    has_mc = True; break
            else:
                # Find QKs of D[mu]
                verts = [v for v in range(5) if (mu >> v) & 1]
                k = len(verts)
                for mask in range(1, 1 << k):
                    qm = 0
                    for idx in range(k):
                        if (mask >> idx) & 1: qm |= (1 << verts[idx])
                    # check IS
                    ok = True
                    cov_mu = 0
                    for idx in range(k):
                        v = verts[idx]
                        if (qm >> v) & 1:
                            if adj[v] & qm: ok = False; break
                            ov = out[v] & mu
                            cov_mu |= (1 << v) | ov
                            for w in verts:
                                if (ov >> w) & 1: cov_mu |= (out[w] & mu)
                    if ok and cov_mu == mu:
                        # check {u} U qm is QK of D
                        gcov = npp[u]
                        for idx in range(k):
                            v = verts[idx]
                            if (qm >> v) & 1: gcov |= npp[v]
                        if gcov == 31:
                            has_mc = True; break
                if has_mc: break
        if not has_mc:
            empty_cnt += 1
    print(f"Exhaustive n=5 oriented (59,049 digraphs): empty M-Completion = {empty_cnt}")

check_all_n5_oriented()
