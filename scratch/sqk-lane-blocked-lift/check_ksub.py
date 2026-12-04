import random
rng = random.Random(99)
non_sink_missing = 0
max_deg_missing = 0
king_missing = 0
max_w_missing = 0
for trial in range(5000):
    m = rng.randint(4, 9)
    adj = [0]*m
    for i in range(m):
        for j in range(i+1, m):
            if rng.random() < 0.5: adj[i] |= (1<<j)
            else: adj[j] |= (1<<i)
    for i in range(m):
        if not any((adj[j]>>i)&1 for j in range(m)):
            j = (i+1)%m; adj[i] &= ~(1<<j); adj[j] |= (1<<i)
    ksub = set()
    for u in range(m):
        in_u = [x for x in range(m) if (adj[x]>>u)&1]
        in_mask = sum(1<<x for x in in_u)
        for x in in_u:
            o = adj[x] & in_mask
            r = (1<<x) | o
            for y in in_u:
                if (o>>y)&1: r |= (adj[y] & in_mask)
            if r == in_mask: ksub.add(x)
    degs = [bin(adj[i]).count("1") for i in range(m)]
    md = max(degs)
    for x in range(m):
        if x not in ksub and degs[x] > 0:
            non_sink_missing += 1
            o = adj[x]; r = (1<<x) | o
            for y in range(m):
                if (o>>y)&1: r |= adj[y]
            if r == (1<<m) - 1:
                king_missing += 1
                if degs[x] == md:
                    max_deg_missing += 1
print(f"5000 rand sf tournaments (m=4..9): non_sink_missing={non_sink_missing}, king_missing={king_missing}, max_deg_missing={max_deg_missing}")
