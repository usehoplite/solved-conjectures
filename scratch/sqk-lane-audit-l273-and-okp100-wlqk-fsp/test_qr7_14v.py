import random

# Test 14v gadget and also test arbitrary semicomplete T (e.g., T = C3, T4, T5, T6*, QR7)
# Wait: let's also check if there's a simpler counterexample for NON-uniform w or larger n!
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
            if qmask == 0: return
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                cov2 |= adj[lsb.bit_length() - 1]
                m ^= lsb
            if cov2 == full:
                qks.append((qmask, cov1))
            return
        if not ((forbid >> v) & 1):
            bt(v+1, qmask | (1<<v), forbid | sym[v], cov1 | (1<<v) | adj[v])
        bt(v+1, qmask, forbid, cov1)
    bt(0, 0, 0, 0)
    return qks

# Test 14v gadget: T = 0..6 (QR7), X = 7..13
for mode in ["X_empty", "X_QR7", "X_clique_digon", "X_rev_QR7"]:
    adj = list(qr7) + [0]*7
    for k in range(7):
        xk = 7 + k
        adj[xk] |= (1 << k)
        for u in range(7):
            if (adj[u] >> k) & 1:
                adj[u] |= (1 << xk)
    if mode == "X_QR7":
        for i in range(7):
            for d in (1, 2, 4):
                adj[7+i] |= 1 << (7 + (i+d)%7)
    elif mode == "X_rev_QR7":
        for i in range(7):
            for d in (3, 5, 6):
                adj[7+i] |= 1 << (7 + (i+d)%7)
    elif mode == "X_clique_digon":
        for i in range(7):
            for j in range(7):
                if i != j:
                    adj[7+i] |= 1 << (7+j)
    qks = all_qks(adj, 14)
    Tmask = 127
    covs = [(c & Tmask).bit_count() for _, c in qks]
    hit_T = sum(1 for q, _ in qks if q & Tmask)
    print(f"14v gadget ({mode}): num_qks={len(qks)}, hit_T={hit_T}, max_cov={max(covs) if covs else 0}/7, min_cov={min(covs) if covs else 0}/7")
