adj = [512, 461, 1081, 1200, 867, 834, 140, 1072, 204, 1352, 322]
n = len(adj)
out = [{v for v in range(n) if (adj[u] >> v) & 1} for u in range(n)]
inn = [{u for u in range(n) if v in out[u]} for v in range(n)]

def npp(u):
    r = {u} | out[u]
    for v in out[u]: r |= out[v]
    return r

def nmm(b):
    r = {b} | inn[b]
    for v in inn[b]: r |= inn[v]
    return r

def all_qks(sub):
    sub = sorted(sub)
    res = []
    def rec(i, cur):
        if i == len(sub):
            cov = set(cur)
            for v in cur:
                o1 = out[v] & set(sub)
                cov |= o1
                for w in o1: cov |= (out[w] & set(sub))
            if cov == set(sub): res.append(frozenset(cur))
            return
        v = sub[i]
        rec(i+1, cur)
        if all((v not in out[c]) and (c not in out[v]) for c in cur):
            rec(i+1, cur + [v])
    rec(0, [])
    return res

print("In-degrees:", [len(inn[u]) for u in range(n)])
print("Out-degrees:", [len(out[u]) for u in range(n)])
for u in range(n):
    B = inn[u] - npp(u)
    M = set(range(n)) - ({u} | out[u] | inn[u])
    qks = all_qks(M)
    valid = [q for q in qks if all(q & nmm(b) for b in B)]
    print(f"u={u:2d}: d-={len(inn[u])} d+={len(out[u])} |B|={len(B)} B={sorted(B)} M={sorted(M)} #QKs(M)={len(qks)} #valid={len(valid)}")
    if u == 0:
        print("  DETAILS for u=0:")
        print("  N+(0) =", sorted(out[0]), "N++[0] =", sorted(npp(0)))
        for b in sorted(B):
            print(f"    b={b}: N-(b)={sorted(inn[b])}, N--[b]&M={sorted(nmm(b)&M)}")
        print("  QKs of D[M(0)]:", [sorted(q) for q in qks])
