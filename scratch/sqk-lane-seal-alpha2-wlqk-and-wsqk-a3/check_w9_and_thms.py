from fractions import Fraction

# Exact check of W9_HIS_SOK0 (n=9, SC, oriented, alpha=2, S_ok=empty, survives Heavy-IS, max_{v in V_QK} Phi_QK < W/2)
n = 9
arcs = [
    (0,2),(0,5),(0,8),(1,3),(1,5),(1,8),(2,4),(2,5),(2,8),(3,0),(3,7),
    (4,1),(4,7),(5,4),(6,1),(6,3),(6,4),(6,5),(7,1),(7,5),(7,6),(8,3),(8,4),(8,5),(8,7)
]
out = [set() for _ in range(n)]
inn = [set() for _ in range(n)]
for u, v in arcs:
    out[u].add(v); inn[v].add(u)

def reach(u):
    vis = {u}; q = [u]
    while q:
        x = q.pop()
        for y in out[x]:
            if y not in vis: vis.add(y); q.append(y)
    return vis

sc = all(len(reach(u)) == n for u in range(n))
indep = []
for mask in range(1, 1 << n):
    vs = [i for i in range(n) if (mask >> i) & 1]
    if all(j not in out[i] for i in vs for j in vs):
        indep.append(vs)
alpha = max(len(s) for s in indep)
r2 = [{u} | out[u] | set().union(*(out[x] for x in out[u])) for u in range(n)]
qks = [s for s in indep if len(set().union(*(r2[u] for u in s))) == n]
one_qks = [s for s in qks if len(s) == 1]
v_qk = sorted({v for q in qks for v in q})

# Clean exact integer weights rounded from SA output:
# raw: 0.004979 0.141225 0.018004 0.217194 0.002042 0.001845 0.102435 0.222743 0.289534
w = [5, 141, 18, 217, 2, 2, 102, 223, 290]
W = sum(w)
print(f"W9_HIS_SOK0: n={n}, |A|={len(arcs)}, SC={sc}, alpha={alpha}, #1QKs={len(one_qks)}, #QKs={len(qks)}, W={W}")
print("QKs:", qks)
print("V_QK:", v_qk, "V \\ V_QK:", [v for v in range(n) if v not in v_qk])

min_his = min((sum(w[x] for x in (set().union(*(out[u] for u in s)) - set(s))) - sum(w[u] for u in s), s) for s in indep)
print("Min Heavy-IS margin:", min_his)

mqk = [set() for _ in range(n)]
for q in qks:
    if len(q) == 2:
        mqk[q[0]].add(q[1]); mqk[q[1]].add(q[0])

max_phi_vqk = max(Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in mqk[v]), 2) for v in v_qk)
max_phi_all = max(Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in mqk[v]), 2) for v in range(n))
max_qk = max(sum(w[x] for x in (set(q) | set().union(*(out[u] for u in q)))) for q in qks)
print(f"max_{{v in V_QK}} Phi_QK(v)/W = {max_phi_vqk/W} = {float(max_phi_vqk/W):.6f} (< 1/2: {max_phi_vqk * 2 < W})")
print(f"max_{{v in V}}    Phi_QK(v)/W = {max_phi_all/W} = {float(max_phi_all/W):.6f}")
print(f"max_QK / W                    = {Fraction(max_qk, W)} = {float(Fraction(max_qk, W)):.6f}")

# Check Safe-Out-Heavy-IS and Locked-2-Reach on W9_HIS_SOK0
safe_cnt = 0
for s in indep:
    Sset = set(s)
    np = set().union(*(out[u] for u in s)) - Sset
    npcl = Sset | np
    usafe = {u for u in np if inn[u].issubset(npcl)}
    urisk = np - usafe
    if sum(w[u] for u in urisk) <= sum(w[u] for u in Sset) + sum(w[u] for u in usafe):
        safe_cnt += 1
locked_cnt = 0
for s in indep:
    Sset = set(s)
    npcl = Sset | set().union(*(out[u] for u in s))
    r2S = set().union(*(r2[u] for u in s))
    B = set(range(n)) - r2S
    inS = set().union(*(inn[u] for u in s))
    if not (inS & B) and sum(w[u] for u in (r2S - npcl)) <= sum(w[u] for u in npcl):
        locked_cnt += 1
print(f"Safe-Out-Heavy-IS applicable: {safe_cnt}, Locked-2-Reach applicable: {locked_cnt}")
