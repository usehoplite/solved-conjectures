from fractions import Fraction

n = 7
arcs = [(0,1),(0,2),(1,5),(1,6),(2,1),(2,6),(3,4),(4,1),(4,2),(4,5),(5,0),(5,2),(5,6),(6,3),(6,4)]
out = [set() for _ in range(n)]
inn = [set() for _ in range(n)]
for u, v in arcs:
    out[u].add(v)
    inn[v].add(u)

def reach(u):
    vis = {u}
    q = [u]
    while q:
        x = q.pop()
        for y in out[x]:
            if y not in vis:
                vis.add(y); q.append(y)
    return vis

sc = all(len(reach(u)) == n for u in range(n))
indep = []
for mask in range(1, 1 << n):
    verts = [i for i in range(n) if (mask >> i) & 1]
    if all(j not in out[i] for i in verts for j in verts):
        indep.append(verts)
alpha = max(len(s) for s in indep)
print(f"n={n}, |A|={len(arcs)}, SC={sc}, alpha={alpha}, #IS={len(indep)}")

r2 = []
for u in range(n):
    s = {u} | out[u]
    for x in out[u]:
        s |= out[x]
    r2.append(s)

qks = [s for s in indep if len(set().union(*(r2[u] for u in s))) == n]
print("QKs:", qks)
v_qk = sorted({v for q in qks for v in q})
print("V_QK:", v_qk, "V \\ V_QK:", [v for v in range(n) if v not in v_qk])

w = [1, 40, 40, 1, 64, 25, 32]
W = sum(w)
print("w =", w, "W =", W)

min_his = None
for s in indep:
    wS = sum(w[u] for u in s)
    nplus = set().union(*(out[u] for u in s)) - set(s)
    wOut = sum(w[u] for u in nplus)
    diff = wOut - wS
    if min_his is None or diff < min_his[0]:
        min_his = (diff, s, wS, wOut)
print("Min Heavy-IS margin (w(N+(S)) - w(S)):", min_his)

safe_viol = []
for s in indep:
    Sset = set(s)
    nplus = set().union(*(out[u] for u in s)) - Sset
    nplus_closed = Sset | nplus
    U_safe = {u for u in nplus if inn[u].issubset(nplus_closed)}
    U_risk = nplus - U_safe
    if sum(w[u] for u in U_risk) <= sum(w[u] for u in Sset) + sum(w[u] for u in U_safe):
        safe_viol.append((s, sorted(U_safe), sorted(U_risk)))
print("Safe-Out-Heavy-IS reductions applicable:", safe_viol)

locked_viol = []
for s in indep:
    Sset = set(s)
    nplus_closed = Sset | set().union(*(out[u] for u in s))
    r2S = set().union(*(r2[u] for u in s))
    n2_only = r2S - nplus_closed
    B = set(range(n)) - r2S
    inS = set().union(*(inn[u] for u in s))
    if not (inS & B):
        if sum(w[u] for u in n2_only) <= sum(w[u] for u in nplus_closed):
            locked_viol.append(s)
print("Locked-2-Reach reductions applicable:", locked_viol)

mqk = [set() for _ in range(n)]
for q in qks:
    if len(q) == 2:
        mqk[q[0]].add(q[1])
        mqk[q[1]].add(q[0])

for v in range(n):
    phi_qk = Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in mqk[v]), 2)
    M_v = set(range(n)) - ({v} | out[v] | inn[v])
    phi = Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in M_v), 2)
    print(f"  v={v} in_VQK={v in v_qk} | Phi_QK={phi_qk}/{W} = {float(phi_qk/W):.5f} | Phi={phi}/{W} = {float(phi/W):.5f} | M={sorted(M_v)} M_QK={sorted(mqk[v])}")

max_qk = max(sum(w[x] for x in (set(q) | set().union(*(out[u] for u in q)))) for q in qks)
print(f"max_QK = {max_qk}/{W} = {float(Fraction(max_qk, W)):.5f}")
