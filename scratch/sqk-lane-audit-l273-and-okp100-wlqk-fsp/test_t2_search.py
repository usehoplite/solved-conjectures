import random
from fractions import Fraction

# QR7 adjacency
qr7 = [0]*7
for i in range(7):
    for d in (1, 2, 4):
        qr7[i] |= 1 << ((i + d) % 7)

def all_qks(adj, n):
    sym = [0]*n
    for u in range(n):
        sym[u] |= (1 << u) | adj[u]
        for v in range(n):
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    full = (1 << n) - 1
    qks = []
    def bt(v, qmask, forbid, cov1):
        if v == n:
            if qmask == 0:
                return
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                idx = lsb.bit_length() - 1
                cov2 |= adj[idx]
                m ^= lsb
            if cov2 == full:
                qks.append((qmask, cov1))
            return
        if not ((forbid >> v) & 1):
            bt(v+1, qmask | (1<<v), forbid | sym[v], cov1 | (1<<v) | adj[v])
        bt(v+1, qmask, forbid, cov1)
    bt(0, 0, 0, 0)
    return qks

def wlqk_val_approx(cov_masks, t_size):
    unique_covs = list(set(cov_masks))
    if not unique_covs:
        return 0.0, [1.0/t_size]*t_size
    # Quick uniform check
    w = [1.0 / t_size] * t_size
    best_val = max(c.bit_count() for c in unique_covs) / t_size
    best_w = list(w)
    for eta in (0.3, 0.1):
        for _ in range(50):
            best_q = -1.0
            best_c = 0
            for c in unique_covs:
                val = 0.0
                for i in range(t_size):
                    if (c >> i) & 1:
                        val += w[i]
                if val > best_q:
                    best_q = val
                    best_c = c
            if best_q < best_val:
                best_val = best_q
                best_w = list(w)
            tot = 0.0
            for i in range(t_size):
                if (best_c >> i) & 1:
                    w[i] *= (1.0 - eta)
                tot += w[i]
            if tot == 0:
                break
            w = [x / tot for x in w]
    return best_val, best_w

def score_graph(adj, n, Tmask=127):
    qks = all_qks(adj, n)
    covs = [cov1 & Tmask for _, cov1 in qks]
    max_unif = max(c.bit_count() for c in covs)
    # Count how many QKs intersect T
    qks_hit_T = sum(1 for qm, _ in qks if qm & Tmask)
    val, w = wlqk_val_approx(covs, 7)
    return val, max_unif, qks_hit_T, len(qks), w

# Hill-climbing / simulated annealing to minimize WLQK value on QR7
rng = random.Random(12345)
global_best = (1.0, 7, 999, 0, None, None)

for n in [8, 9, 10]:
    for restart in range(25):
        adj = list(qr7) + [0]*(n - 7)
        # Initialize with arcs between T and V\T and inside V\T
        for u in range(n):
            for v in range(n):
                if u == v or (u < 7 and v < 7):
                    continue
                if rng.random() < 0.35:
                    adj[u] |= 1 << v
        cur_val, cur_unif, cur_hit, cur_nqk, cur_w = score_graph(adj, n)
        for step in range(150):
            # Flip a random arc not inside T
            while True:
                u = rng.randrange(n)
                v = rng.randrange(n)
                if u != v and not (u < 7 and v < 7):
                    break
            adj[u] ^= (1 << v)
            val, unif, hit, nqk, w = score_graph(adj, n)
            # Objective: primarily minimize val, tie-break by minimizing qks_hit_T
            if (val < cur_val - 1e-6) or (abs(val - cur_val) <= 1e-6 and hit <= cur_hit) or rng.random() < 0.03:
                cur_val, cur_unif, cur_hit, cur_nqk, cur_w = val, unif, hit, nqk, w
                if cur_val < global_best[0] - 1e-6 or (abs(cur_val - global_best[0]) <= 1e-6 and cur_hit < global_best[2]):
                    global_best = (cur_val, cur_unif, cur_hit, cur_nqk, list(adj), cur_w)
            else:
                adj[u] ^= (1 << v)

print("Hill-climbing on QR7 (n=8,9,10, 75 restarts):")
print(f"  Best val = {global_best[0]:.6f}, max_unif = {global_best[1]}/7, qks_hit_T = {global_best[2]}/{global_best[3]}")
print(f"  adj = {global_best[4]}")
if global_best[4]:
    qks = all_qks(global_best[4], len(global_best[4]))
    print(f"  QKs (mask, cov_T_popcount): {[(bin(q), (c&127).bit_count()) for q, c in qks[:10]]}")

# Also test: CAN we make qks_hit_T == 0 on QR7 (i.e. NO QK intersects T)?
best_zero_hit = None
for n in [8, 9, 10]:
    for restart in range(25):
        adj = list(qr7) + [0]*(n - 7)
        for u in range(n):
            for v in range(n):
                if u == v or (u < 7 and v < 7): continue
                if rng.random() < 0.3: adj[u] |= 1 << v
        cur_val, cur_unif, cur_hit, cur_nqk, cur_w = score_graph(adj, n)
        for step in range(150):
            while True:
                u = rng.randrange(n)
                v = rng.randrange(n)
                if u != v and not (u < 7 and v < 7): break
            adj[u] ^= (1 << v)
            val, unif, hit, nqk, w = score_graph(adj, n)
            if (hit < cur_hit) or (hit == cur_hit and val <= cur_val) or rng.random() < 0.02:
                cur_val, cur_unif, cur_hit, cur_nqk, cur_w = val, unif, hit, nqk, w
                if hit == 0 and (best_zero_hit is None or val < best_zero_hit[0]):
                    best_zero_hit = (val, unif, hit, nqk, list(adj), w)
            else:
                adj[u] ^= (1 << v)
print("Zero-hit-T search on QR7:")
if best_zero_hit:
    print(f"  Found hit=0! val={best_zero_hit[0]:.6f}, max_unif={best_zero_hit[1]}/7, nqk={best_zero_hit[3]}, adj={best_zero_hit[4]}")
else:
    print("  No hit=0 found")
