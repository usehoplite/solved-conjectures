import random

def get_qks(n, adj):
    full = (1 << n) - 1
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] & (1 << v)) or (adj[v] & (1 << u)):
                undir[u] |= (1 << v)
    qks = []
    def bt(idx, mask, n1, forbidden):
        if idx == n:
            if mask == 0: return
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n2 |= adj[u]
                m ^= lsb
            if n2 == full:
                qks.append((mask, n1))
            return
        bt(idx + 1, mask, n1, forbidden)
        if not (forbidden & (1 << idx)):
            bt(idx + 1, mask | (1 << idx), n1 | (1 << idx) | adj[idx], forbidden | undir[idx])
    bt(0, 0, 0, 0)
    return qks

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if adj[u] & (1 << v):
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

# Specifically construct Subcase B1 where A0=>A1=>A2=>A0 and try to block Q_{-0}, Q_{-1}, Q_{-2}!
# Necessary conditions we derived:
#   - A0, A1, A2, A3 pairwise disjoint
#   - u0 in A3 (N^-(u0) & K = {0}, A0 not-> u0)
#   - u2 in A3 (N^-(u2) & K = {2}, A2 not-> u2)
#   - u1 in A0 or A3 (N^-(u1) & K = {1}, A1 not-> u1)
#   - A0 <= N^+(K\{0}), A1 <= N^+(K\{1}), A2 <= N^+(K\{2})
rng = random.Random(999)
stats = {"tested": 0, "no_k": 0, "all_3_blocked": 0, "has_3_1_split": 0, "has_2_2_split": 0, "ks_fail": 0, "has_q_4": 0}
for trial in range(800):
    # K={0,1,2,3}, A0={4}, A1={5}, A2={6}, A3={7,8,9} (with u0=7, u1=8, u2=9!)
    n = 10
    adj = [0] * n
    # A0=>A1=>A2=>A0
    adj[4] |= (1 << 5); adj[5] |= (1 << 6); adj[6] |= (1 << 4)
    # A_i -> k_i
    adj[4] |= (1 << 0); adj[5] |= (1 << 1); adj[6] |= (1 << 2)
    adj[7] |= (1 << 3); adj[8] |= (1 << 3); adj[9] |= (1 << 3)
    # K -> u0=7 ONLY 0; K -> u1=8 ONLY 1; K -> u2=9 ONLY 2
    adj[0] |= (1 << 7); adj[1] |= (1 << 8); adj[2] |= (1 << 9)
    # K -> 4, 5, 6 so A_i <= N^+(K\{i}):
    # Put 3 -> 4, 5, 6 (or random from K\{i})
    for idx, v in [(0,4), (1,5), (2,6)]:
        others = [k for k in range(4) if k != idx]
        for k in rng.sample(others, rng.randint(1, 2)):
            adj[k] |= (1 << v)
    # Random arcs between {4,5,6} and {7,8,9} respecting blocking:
    # 4 not-> 7, 5 not-> 8, 6 not-> 9; also 7,8,9 pairwise non-adjacent!
    for u in (4, 5, 6):
        for v in (7, 8, 9):
            if (u == 4 and v == 7) or (u == 5 and v == 8) or (u == 6 and v == 9):
                pass
            else:
                if rng.random() < 0.25: adj[u] |= (1 << v)
            if rng.random() < 0.35: adj[v] |= (1 << u)
    if not is_source_free(n, adj): continue
    stats["tested"] += 1
    qks = get_qks(n, adj)
    kmask = 0b1111
    k_parts = {m & kmask for m, _ in qks}
    if 0 in k_parts: continue
    stats["no_k"] += 1
    # Check if Q_{-0} (0b1110), Q_{-1} (0b1101), Q_{-2} (0b1011) are all absent
    if not (k_parts & {0b1110, 0b1101, 0b1011}):
        stats["all_3_blocked"] += 1
    if 0b1000 in k_parts:
        stats["has_q_4"] += 1
    # Check 3+1 and 2+2 splits
    s31 = any((p in k_parts and (kmask ^ p) in k_parts) for p in [1, 2, 4, 8])
    s22 = any((p in k_parts and (kmask ^ p) in k_parts) for p in [3, 5, 6])
    if s31: stats["has_3_1_split"] += 1
    if s22: stats["has_2_2_split"] += 1
    if not (s31 or s22):
        stats["ks_fail"] += 1
        print("B1 KS FAIL! k_parts =", sorted(bin(p) for p in k_parts))
        print("  adj =", adj)
print("Stats:", stats)
