import random
rng = random.Random(2026)
fails = 0
for trial in range(10000):
    m = rng.randint(4, 10)
    adj = [0]*m
    for i in range(m):
        for j in range(i+1, m):
            if rng.random() < 0.5: adj[i] |= (1<<j)
            else: adj[j] |= (1<<i)
    for i in range(m):
        if not any((adj[j]>>i)&1 for j in range(m)):
            j = (i+1)%m; adj[i] &= ~(1<<j); adj[j] |= (1<<i)
    ws = [rng.randint(0, 5) for _ in range(m)]
    if sum(ws) == 0: ws[0] = 1
    # Find x* maximizing (w'(N^+[x]), d^+(x))
    best_x = max(range(m), key=lambda x: (sum(ws[v] for v in range(m) if v == x or ((adj[x]>>v)&1)), bin(adj[x]).count("1")))
    if adj[best_x] == 0:
        continue
    # Check if best_x is in K_sub(T)
    in_ksub = False
    for u in range(m):
        if not ((adj[best_x] >> u) & 1): continue
        in_u = [x for x in range(m) if (adj[x]>>u)&1]
        in_mask = sum(1<<x for x in in_u)
        o = adj[best_x] & in_mask
        r = (1<<best_x) | o
        for y in in_u:
            if (o>>y)&1: r |= (adj[y] & in_mask)
        if r == in_mask:
            in_ksub = True
            break
    if not in_ksub:
        fails += 1
        if fails == 1:
            print(f"Counterexample to max-(w,deg) in K_sub: m={m}, best_x={best_x}, ws={ws}, adj={adj}")
print(f"10000 random weighted tournaments (m=4..10): max-(w,deg) NOT in K_sub count = {fails}")
