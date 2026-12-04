from fractions import Fraction
from itertools import combinations

adj = [
  [1,4,5,6], # u=0
  [5],       # u=1
  [0,1,3,5], # u=2
  [0,1,5],   # u=3
  [2,6,8],   # u=4
  [4,6,7,8], # u=5
  [7,8],     # u=6
  [0,2,3,4], # u=7
  [0,2,3,7], # u=8
]
n = len(adj)
out = [set(a) for a in adj]
in_ = [set(u for u in range(n) if v in out[u]) for v in range(n)]
M = [set(range(n)) - out[u] - in_[u] - {u} for u in range(n)]

digons = [(u,v) for u in range(n) for v in out[u] if u in out[v] and u < v]
triples = [(u,v,w) for u,v,w in combinations(range(n), 3) if v in M[u] and w in M[u] and w in M[v]]
print(f"n={n}, digons={digons}, indep_3={triples}")

color = {}
bip = True
for s in range(n):
    if s not in color:
        color[s] = 0
        q = [s]
        while q:
            u = q.pop()
            for v in M[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    bip = False
print(f"co-bipartite (complement bipartite): {bip}")
if bip:
    print("  K0:", [u for u in range(n) if color[u] == 0])
    print("  K1:", [u for u in range(n) if color[u] == 1])

Npp = []
B = []
for u in range(n):
    s = {u} | out[u]
    for x in out[u]: s |= out[x]
    Npp.append(s)
    B.append(set(range(n)) - s)

qks = []
for u in range(n):
    if not B[u]: qks.append((u,))
for u in range(n):
    for v in M[u]:
        if u < v and not (B[u] & B[v]):
            qks.append((u, v))

print(f"Total QKs: {len(qks)}")
for q in qks:
    cov = set()
    for u in q: cov |= {u} | out[u]
    print(f"  QK {q}: N+[Q]={sorted(cov)}")

w_num = [18, 0, 8, 0, 16, 25, 22, 20, 16]
print("sum(w_num) =", sum(w_num))
w = [Fraction(x, sum(w_num)) for x in w_num]

print("\nVertex analysis:")
for u in range(n):
    np = {u} | out[u]
    fu = sum(w[v] for v in np) + Fraction(1, 2) * sum(w[v] for v in M[u])
    my_qks = [q for q in qks if u in q]
    phi = max((sum(w[v] for v in set().union(*({x}|out[x] for x in q))) for q in my_qks), default=Fraction(0))
    print(f"  u={u}: w={w[u]}, M={sorted(M[u])}, B={sorted(B[u])}, my_qks={my_qks}, f(u)={fu} ({float(fu):.6f}), Phi(u)={phi} ({float(phi):.6f})")

best_q = max(qks, key=lambda q: sum(w[v] for v in set().union(*({x}|out[x] for x in q))))
best_cov = sum(w[v] for v in set().union(*({x}|out[x] for x in best_q)))
print(f"\nBest QK on w*: {best_q} with w*(N+[Q]) = {best_cov} ({float(best_cov):.6f})")

bcov = []
for u in range(n):
    for b in B[u]:
        if not (in_[b] & M[u]):
            bcov.append((u, b))
print("B-covered pairs (u, b):", bcov)
