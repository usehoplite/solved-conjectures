from fractions import Fraction
import itertools

def enum_qks(n, adj):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in adj:
        out[u].add(v)
        inn[v].add(u)
    npp = [set([u]) | out[u] | set().union(*(out[w] for w in out[u])) for u in range(n)]
    qks = []
    full = set(range(n))
    for r in range(1, n + 1):
        for comb in itertools.combinations(range(n), r):
            S = set(comb)
            ok = True
            for u in S:
                if out[u] & S:
                    ok = False
                    break
            if not ok:
                continue
            cov = set().union(*(npp[u] for u in S))
            if cov == full:
                qks.append(frozenset(S))
    return qks, out, inn

def check_z0_blueprint(n, adj, name=""):
    qks, out, inn = enum_qks(n, adj)
    in_any = set().union(*qks) if qks else set()
    z0 = set(range(n)) - in_any
    hits = []
    for v in range(n):
        if inn[v] and inn[v].issubset(z0):
            for u in inn[v] - out[v]:
                if inn[u].issubset(out[v] | inn[v] | z0):
                    hits.append((v, u))
    if hits:
        print(f"BLUEPRINT HIT on {name}: n={n}, z0={z0}, hits={hits}, |qks|={len(qks)}")
    return hits, qks, z0

core = [(0,1),(1,2),(2,0),(0,3),(3,1)]
base = core + [(0,5),(5,4),(4,3)]
extra_candidates = [(u,v) for u in range(6) for v in range(6)
                    if u != v and (u,v) not in base and v not in (1,2) and u != 1]

found = False
for k in range(4):
    for comb in itertools.combinations(extra_candidates, k):
        adj = base + list(comb)
        s = set(adj)
        if any((v,u) in s for u,v in adj):
            continue
        hits, qks, z0 = check_z0_blueprint(6, adj, f"n6_k{k}")
        if hits:
            print("  adj =", adj)
            print("  qks =", [sorted(list(q)) for q in qks])
            found = True
            break
    if found:
        break

if not found:
    print("No n=6 oriented hit with fixed base; trying with digons allowed...")
    for k in range(3):
        for comb in itertools.combinations(extra_candidates, k):
            adj = base + list(comb)
            hits, qks, z0 = check_z0_blueprint(6, adj, f"n6_dig_k{k}")
            if hits:
                print("  adj =", adj)
                print("  qks =", [sorted(list(q)) for q in qks])
                found = True
                break
        if found:
            break

if not found:
    print("No n=6 hit on that base.")
