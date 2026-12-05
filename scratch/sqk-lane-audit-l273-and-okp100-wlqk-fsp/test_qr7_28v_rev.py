qr7 = [0]*7
for i in range(7):
    for d in (1, 2, 4):
        qr7[i] |= 1 << ((i + d) % 7)

for inter_name, inter_set in [("QR7", {1,2,4}), ("rev_QR7", {3,5,6})]:
    n = 28
    adj = list(qr7) + [0]*21
    for k in range(7):
        a, b, c = (k + 3) % 7, (k + 5) % 7, (k + 6) % 7
        x0, x1, x2 = 7 + 3*k, 7 + 3*k + 1, 7 + 3*k + 2
        adj[x0] |= (1<<x1) | (1<<k) | (1<<a) | (1<<b); adj[c] |= (1<<x0)
        adj[x1] |= (1<<x2) | (1<<k) | (1<<b) | (1<<c); adj[a] |= (1<<x1)
        adj[x2] |= (1<<x0) | (1<<k) | (1<<c) | (1<<a); adj[b] |= (1<<x2)
    for i in range(7):
        for j in range(7):
            if i == j: continue
            if ((j - i) % 7) in inter_set:
                for a in range(3):
                    for b in range(3):
                        adj[7 + 3*i + a] |= 1 << (7 + 3*j + b)
    full = (1 << n) - 1
    qks = []
    for u in range(n):
        cov1 = (1 << u) | adj[u]
        cov2 = cov1
        m = cov1
        while m:
            lsb = m & -m
            cov2 |= adj[lsb.bit_length() - 1]
            m ^= lsb
        if cov2 == full:
            qks.append(((u,), (cov1 & 127).bit_count()))
    for u in range(7):
        for v in range(7, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            cov1 = (1 << u) | adj[u] | (1 << v) | adj[v]
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                cov2 |= adj[lsb.bit_length() - 1]
                m ^= lsb
            if cov2 == full:
                qks.append(((u, v), (cov1 & 127).bit_count()))
    hit_T = [q for q in qks if any(v < 7 for v in q[0])]
    print(f"28v ({inter_name}): total QKs={len(qks)}, hit_T={len(hit_T)}, max_cov={max(c for _, c in qks)}/7, min_cov={min(c for _, c in qks)}/7")
    if hit_T:
        print("  Sample hit_T:", hit_T[:5])
    else:
        print("  *** ZERO QKs HIT T! ALL QKs HAVE COVERAGE <= 3/7 < 1/2!! ***")
        print("  Sample QKs:", qks[:10])
