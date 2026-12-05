from itertools import combinations
import random

def is_qk(n, adj, Q):
    for u in Q:
        for v in Q:
            if u != v and v in adj[u]:
                return False
    r1 = set(Q)
    for u in Q:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    return len(r2) == n

def all_qks(n, adj):
    qks = []
    for u in range(n):
        if is_qk(n, adj, (u,)):
            qks.append((u,))
    for u in range(n):
        for v in range(u+1, n):
            if v not in adj[u] and u not in adj[v]:
                if is_qk(n, adj, (u, v)):
                    qks.append((u, v))
    return qks

def analyze(name, n, adj, vstar, S):
    indeg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
    assert all(d >= 1 for d in indeg), f"{name}: not source-free: {indeg}"
    for a, b, c in combinations(range(n), 3):
        edges = (b in adj[a] or a in adj[b]) + (c in adj[a] or a in adj[c]) + (c in adj[b] or b in adj[c])
        assert edges > 0, f"{name}: IS of size 3: {(a,b,c)}"
    K, B, U = [], [], {}
    for u in range(n):
        r1 = {u} | adj[u]
        r2 = set(r1)
        for w in r1:
            r2 |= adj[w]
        U[u] = set(range(n)) - r2
        (K if not U[u] else B).append(u)
    for a, b in combinations(B, 2):
        assert (b in adj[a] or a in adj[b]), f"{name}: B not semicomplete: {a},{b}"
    qks = all_qks(n, adj)
    N_minus_vstar = {u for u in range(n) if vstar in adj[u]}
    print(f"=== {name} ===")
    print(f"n={n}, K={K}, B={B}, v*={vstar}, S={S}, N^-(v*)={N_minus_vstar}")
    for b in S:
        non_nb = {u for u in range(n) if u != b and u not in adj[b] and b not in adj[u]}
        print(f"  b={b}: U(b)={U[b]}, V\\N[b]={non_nb}")
    for y in N_minus_vstar:
        qks_y = [q for q in qks if y in q]
        print(f"  y={y}: in B? {y in B}, U(y)={U[y]}, QKs containing y: {qks_y}")
    vstar_avoid_cover_S = []
    for q in qks:
        if vstar in q:
            continue
        cov = set(q)
        for u in q:
            cov |= adj[u]
        if set(S).issubset(cov):
            vstar_avoid_cover_S.append(q)
    print(f"  v*-avoiding QKs 1-covering S: {vstar_avoid_cover_S}")
    return qks, K, B, U, vstar_avoid_cover_S

# Test 1: 7-vertex witness where N^-(v*) = {y}, y in B, V\N[y] = empty, U(b) = {v*} for all b in S
n = 7
adj = [set() for _ in range(n)]
S = [0, 1, 2]
y, vstar, z, x = 3, 4, 5, 6
adj[0].add(1); adj[1].add(2); adj[2].add(0)
adj[y].add(vstar)
for b in S:
    adj[y].add(b)
adj[z].add(y); adj[x].add(y)
for b in S:
    adj[z].add(b)
for b in S:
    adj[x].add(b); adj[b].add(x)
adj[vstar].add(x); adj[x].add(z)
analyze("Witness1_NoQy", n, adj, vstar, S)

print("\n=== Searching for semicomplete D[T] where EVERY t in T fails to 2-reach v* or some vertex of T ===")
random.seed(42)
for nT in range(3, 8):
    found = False
    for trial in range(5000):
        tadj = [set() for _ in range(nT)]
        for i in range(nT):
            for j in range(i+1, nT):
                if random.random() < 0.5:
                    tadj[i].add(j)
                else:
                    tadj[j].add(i)
        kings_T = set()
        for u in range(nT):
            r1 = {u} | tadj[u]
            r2 = set(r1)
            for w in r1:
                r2 |= tadj[w]
            if len(r2) == nT:
                kings_T.add(u)
        for y in range(nT):
            nm = {u for u in range(nT) if y in tadj[u]}
            if (nm | {y}).isdisjoint(kings_T):
                print(f"FOUND at |T|={nT}! y={y}, N^-(y)={nm}, kings_T={kings_T}")
                for u in range(nT):
                    print(f"  {u} -> {sorted(tadj[u])}")
                found = True
                break
        if found:
            break
    if not found:
        print(f"No tournament at |T|={nT} in 5000 trials")
