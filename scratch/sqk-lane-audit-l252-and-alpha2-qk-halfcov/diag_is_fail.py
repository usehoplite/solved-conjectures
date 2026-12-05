import random

def get_out12(n, adj):
    out1 = [adj[u] | (1 << u) for u in range(n)]
    out2 = [0]*n
    for u in range(n):
        m = out1[u]
        x = adj[u]
        while x:
            v = (x & -x).bit_length() - 1
            m |= adj[v]
            x &= x - 1
        out2[u] = m
    return out1, out2

def is_sc(n, adj):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                v = (nxt & -nxt).bit_length() - 1
                vis |= (1 << v)
                q.append(v)
                nxt &= nxt - 1
        if vis != full:
            return False
    return True

rng = random.Random(12345)
shown = 0
stats = {'is_fail': 0, 'size1': 0, 'size2': 0, 'u_in_S_swap_wins': 0, 'u_single_wins': 0, 'u_king_wins': 0, 'cl_from_S_wins': 0}

for trial in range(10000):
    n = rng.choice([7, 8, 9, 10])
    non = [0]*n
    pairs = [(u,v) for u in range(n) for v in range(u+1, n)]
    rng.shuffle(pairs)
    p = rng.uniform(0.3, 0.85)
    for u, v in pairs:
        if rng.random() < p and (non[u] & non[v]) == 0:
            non[u] |= (1 << v); non[v] |= (1 << u)
    adj = [0]*n
    for u in range(n):
        for v in range(u+1, n):
            if (non[u] >> v) & 1: continue
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    if not is_sc(n, adj): continue
    out1, out2 = get_out12(n, adj)
    full = (1 << n) - 1
    w = [rng.randint(0, 10) for _ in range(n)]
    W = sum(w)
    if W == 0: continue

    best_S, best_Sval = None, (-1, -1)
    for u in range(n):
        cw = sum(w[i] for i in range(n) if (out1[u] >> i) & 1)
        if (cw, out1[u].bit_count()) > best_Sval:
            best_Sval = (cw, out1[u].bit_count()); best_S = (u,)
        x = non[u] & ~((1 << (u+1)) - 1)
        while x:
            v = (x & -x).bit_length() - 1
            c = out1[u] | out1[v]
            cw = sum(w[i] for i in range(n) if (c >> i) & 1)
            if (cw, c.bit_count()) > best_Sval:
                best_Sval = (cw, c.bit_count()); best_S = (u, v)
            x &= x - 1
    c2 = out2[best_S[0]] | (out2[best_S[1]] if len(best_S) == 2 else 0)
    if c2 == full:
        continue
    stats['is_fail'] += 1
    if len(best_S) == 1: stats['size1'] += 1
    else: stats['size2'] += 1
    uncov = full ^ c2
    # Check all uncovered vertices u
    u_list = [i for i in range(n) if (uncov >> i) & 1]
    # Check if for some u in uncov: {u} is QK with cov >= W/2, or {u, b} (for b in S) is ind QK with cov >= W/2, or {u, k} (k king of non[u]) is QK with cov >= W/2
    sw = False; us = False; uk = False
    for u in u_list:
        if out2[u] == full and 2*sum(w[i] for i in range(n) if (out1[u] >> i) & 1) >= W:
            us = True
        for b in best_S:
            if (non[u] >> b) & 1 and (out2[u] | out2[b]) == full:
                c = out1[u] | out1[b]
                if 2*sum(w[i] for i in range(n) if (c >> i) & 1) >= W:
                    sw = True
        # king of non[u]
        ng = non[u]
        if ng:
            x = ng
            while x:
                k = (x & -x).bit_length() - 1
                if (out2[u] | out2[k]) == full:
                    c = out1[u] | out1[k]
                    if 2*sum(w[i] for i in range(n) if (c >> i) & 1) >= W:
                        uk = True
                x &= x - 1
    if sw: stats['u_in_S_swap_wins'] += 1
    if us: stats['u_single_wins'] += 1
    if uk: stats['u_king_wins'] += 1

    if shown < 3:
        shown += 1
        print(f"Example {shown}: n={n}, S={best_S}, w(N+[S])={best_Sval[0]}/{W}, uncov={u_list}, us={us}, sw={sw}, uk={uk}")

print("Stats:", stats)
