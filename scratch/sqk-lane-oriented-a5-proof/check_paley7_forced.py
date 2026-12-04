def make_paley(p):
    qr = set((x * x) % p for x in range(1, p))
    adj = [0] * p
    for i in range(p):
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                adj[i] |= (1 << j)
    return adj

p7 = make_paley(7)
# For each arc r -> u in Paley_7, find the unique w with r -> w -> u.
# Note: in Paley_7, |N+(r) cap N-(u)| = 1 for every arc r -> u!
triples = {}
for r in range(7):
    for u in range(7):
        if (p7[r] >> u) & 1:
            ws = [w for w in range(7) if ((p7[r] >> w) & 1) and ((p7[w] >> u) & 1)]
            assert len(ws) == 1
            w = ws[0]
            triples[(r, u)] = frozenset([r, u, w])

print("Number of arcs r->u:", len(triples), "distinct triples:", len(set(triples.values())))
# Check if two arcs r->u and r'->u' give a contradiction:
# For arc (r, u) with triple T1 = {r, u, w}, we need T1 -> T2 whenever u in T2 and r not in T2!
# Wait: what if T1 and T2 BOTH need to beat each other?!
conflicts = 0
for (r1, u1), T1 in triples.items():
    for (r2, u2), T2 in triples.items():
        if T1 == T2: continue
        t1_must_beat_t2 = (u1 in T2) and (r1 not in T2)
        t2_must_beat_t1 = (u2 in T1) and (r2 not in T1)
        if t1_must_beat_t2 and t2_must_beat_t1:
            conflicts += 1
            if conflicts <= 5:
                print(f"  CONFLICT: ({r1}->{u1}) T1={sorted(T1)} <-> ({r2}->{u2}) T2={sorted(T2)}")
print("Total mutual conflicts:", conflicts)
