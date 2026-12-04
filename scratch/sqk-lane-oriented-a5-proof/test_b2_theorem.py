import random

def all_qks(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    qks = []
    def bt(idx, cur, forb):
        if idx == k:
            out1 = 0
            tmp = cur
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out1 |= (adj[v] & mask)
                tmp ^= lsb
            out2 = cur | out1
            tmp = out1
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out2 |= (adj[v] & mask)
                tmp ^= lsb
            if (out2 & mask) == mask:
                qks.append(cur)
            return
        v = verts[idx]
        bt(idx + 1, cur, forb)
        if not ((forb >> v) & 1) and (adj[v] & cur) == 0:
            bt(idx + 1, cur | (1 << v), forb | (adj[v] & mask))
    bt(0, 0, 0)
    return qks

# Test random digraphs H (WITH sources allowed, WITH digons allowed) with B = {0, 1}
# and B subseteq N^+_H(V(H) \ B)!
rng = random.Random(2026)
found = None
tested = 0
for n in range(4, 9):
    for _ in range(5000):
        adj = [0] * n
        p = rng.uniform(0.15, 0.5)
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < p:
                    adj[i] |= (1 << j)
        # B = {0, 1}
        B = 3
        W = ((1 << n) - 1) ^ B
        # Check B subseteq N^+(W)
        if not all(any(((W >> w) & 1) and ((adj[w] >> b) & 1) for w in range(n)) for b in [0, 1]):
            continue
        tested += 1
        qks = all_qks(n, adj, (1 << n) - 1)
        if not any((q & B) == 0 for q in qks):
            found = (n, adj)
            break
    if found:
        break

print(f"Tested {tested} digraphs (sources & digons allowed) with |B|=2, B subseteq N^+(W): found 0-avoiding? {found is not None}")
if found:
    n, adj = found
    print(f"  FOUND at n={n}: B={{0,1}}, adj={adj}")
    for v in range(n):
        print(f"    {v} -> {[u for u in range(n) if (adj[v]>>u)&1]}")
