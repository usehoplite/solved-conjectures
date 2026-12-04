adj = [352,37,65,128,6,328,152,22,216]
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

print("=== n=9 ANY argmin |B| failure ===")
for u in range(n):
    B = inn[u] - npp(u)
    M = set(range(n)) - ({u} | out[u] | inn[u])
    qks = all_qks(M)
    valid = [q for q in qks if all(q & nmm(b) for b in B)]
    hits = {b: sorted(inn[b] & M) for b in sorted(B)}
    print(f"u={u}: d-={len(inn[u])} d+={len(out[u])} |B|={len(B)} B={sorted(B)} M={sorted(M)} #valid={len(valid)}/{len(qks)} inM={hits}")
