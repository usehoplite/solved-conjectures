from fractions import Fraction
import itertools

# 21-vertex Z_3-symmetric digraph:
# H = {0, 1, 2} (0->1->2->0)
# W_k = {3+3k, 4+3k, 5+3k} (C_3) for k=0,1,2
# C_k = {12+3k, 13+3k, 14+3k} (C_3) for k=0,1,2
# Fixed:
#   h_k -> h_{k+1}
#   W_k -> h_k
#   C_k non-adj h_k
#   C_k -> W_k matching, W_k -> C_k non-matching
#   h_{k+1} -> C_k (no C_k -> h_{k+1}), C_k -> h_{k-1} (no h_{k-1} -> C_k)
#   W_k non-adj h_{k+1}, h_{k-1} -> W_k
#   C_k -> W_{k-1} (so M(h_k) = C_k U W_{k-1} has Q(M(h_k)) = singletons of C_k!)
# Free block-to-block relations (invariant under k -> k+1 mod 3):
#   r_CW: C_k vs W_{k+1} in {none, C_k->W_{k+1}, W_{k+1}->C_k}
#   r_CC: C_k vs C_{k+1} in {none, C_k->C_{k+1}, C_{k+1}->C_k}
#   r_WW: W_k vs W_{k+1} in {none, W_k->W_{k+1}, W_{k+1}->W_k}
# Wait: we can also vary h_{k-1} vs W_k and h_{k+1} vs C_k!

def check_21(r_CW, r_CC, r_WW, c_to_hprev=True, hnext_to_c=True):
    n = 21
    out = [0] * n
    in_adj = [0] * n
    def add(u, v):
        out[u] |= 1 << v
        in_adj[v] |= 1 << u
    W = [[3 + 3*k + i for i in range(3)] for k in range(3)]
    C = [[12 + 3*k + i for i in range(3)] for k in range(3)]
    for k in range(3):
        kp = (k + 1) % 3
        km = (k + 2) % 3
        add(k, kp)
        for i in range(3):
            add(W[k][i], W[k][(i + 1) % 3])
            add(C[k][i], C[k][(i + 1) % 3])
            add(W[k][i], k)
            add(km, W[k][i])
            add(C[k][i], W[k][i])
            for j in range(3):
                if i != j: add(W[k][i], C[k][j])
                add(C[k][i], W[km][j])
            if c_to_hprev: add(C[k][i], km)
            if hnext_to_c: add(kp, C[k][i])
        # Free block relations
        for i in range(3):
            for j in range(3):
                if r_CW == 1: add(C[k][i], W[kp][j])
                elif r_CW == 2: add(W[kp][j], C[k][i])
                if r_CC == 1: add(C[k][i], C[kp][j])
                elif r_CC == 2: add(C[kp][j], C[k][i])
                if r_WW == 1: add(W[k][i], W[kp][j])
                elif r_WW == 2: add(W[kp][j], W[k][i])

    all_m = (1 << n) - 1
    def nplus(m):
        r = m
        tmp = m
        while tmp:
            lb = tmp & -tmp
            r |= out[lb.bit_length() - 1]
            tmp ^= lb
        return r
    def is_qk_sub(m, sub):
        tmp = m
        while tmp:
            lb = tmp & -tmp
            if out[lb.bit_length() - 1] & m: return False
            tmp ^= lb
        d1 = m | (nplus(m) & sub)
        d2 = d1 | (nplus(d1) & sub)
        return d2 == sub
    def qks_sub(sub):
        verts = [i for i in range(n) if sub & (1 << i)]
        if not verts: return [0]
        if len(verts) > 12: return None
        res = []
        def dfs(idx, cur, forb):
            if idx == len(verts):
                if cur and is_qk_sub(cur, sub): res.append(cur)
                return
            v = verts[idx]
            dfs(idx + 1, cur, forb)
            if not (forb & (1 << v)):
                dfs(idx + 1, cur | (1 << v), forb | out[v] | in_adj[v])
        dfs(0, 0, 0)
        return res

    f1m = set()
    for v in range(n):
        mv = all_m & ~(out[v] | in_adj[v] | (1 << v))
        qm = qks_sub(mv)
        if qm is None: return None
        for q in qm:
            cand = (1 << v) | q
            if is_qk_sub(cand, all_m):
                f1m.add(cand)
    max_h = 0
    best_q = None
    for q in f1m:
        c = nplus(q) & 7
        pc = c.bit_count()
        if pc > max_h:
            max_h = pc
            best_q = q
    return len(f1m), max_h, best_q

print("=== Searching 21-vertex Z_3-symmetric 3-heavy-blocked digraphs ===")
for r_CW, r_CC, r_WW in itertools.product([0, 1, 2], repeat=3):
    res = check_21(r_CW, r_CC, r_WW)
    if res is None:
        print(f"  r_CW={r_CW} r_CC={r_CC} r_WW={r_WW}: skipped (|M(v)|>12)")
        continue
    sz, mh, bq = res
    qlist = [i for i in range(21) if bq & (1 << i)] if bq is not None else []
    if sz == 0 or mh <= 1:
        print(f"!!! JACKPOT !!! r_CW={r_CW} r_CC={r_CC} r_WW={r_WW} -> |F1M|={sz}, max_H={mh}/3!")
    else:
        print(f"  r_CW={r_CW} r_CC={r_CC} r_WW={r_WW}: |F1M|={sz}, max_H={mh}/3, sample_best={qlist}")
print("Done 21-vertex Z_3 sweep.")
