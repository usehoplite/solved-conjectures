from fractions import Fraction
import random

def in_adj(adj):
    n = len(adj)
    radj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            radj[v] |= 1 << u
            m ^= lsb
    return radj

def out_closed(adj, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def out2_closed(adj, mask):
    return out_closed(adj, out_closed(adj, mask))

def all_qks(adj, sub=None):
    n = len(adj)
    if sub is None:
        sub = (1 << n) - 1
    if sub == 0:
        return [0]
    verts = [v for v in range(n) if (sub >> v) & 1]
    radj = in_adj(adj)
    sym = [(adj[v] | radj[v]) & sub for v in range(n)]
    outs = [adj[v] & sub for v in range(n)]
    res = []
    def dfs(idx, chosen, avail):
        n1 = chosen
        m = chosen
        while m:
            lsb = m & -m
            n1 |= outs[lsb.bit_length() - 1]
            m ^= lsb
        n2 = n1
        m = n1
        while m:
            lsb = m & -m
            n2 |= outs[lsb.bit_length() - 1]
            m ^= lsb
        if n2 == sub:
            res.append(chosen)
        for i in range(idx, len(verts)):
            v = verts[i]
            if (avail >> v) & 1:
                dfs(i + 1, chosen | (1 << v), avail & ~(sym[v] | (1 << v)))
    dfs(0, 0, sub)
    return res

def f1_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    radj = in_adj(adj)
    s = set()
    for v in range(n):
        hv = full & ~(adj[v] | (1 << v))
        if hv == 0:
            s.add(1 << v)
            continue
        for qv in all_qks(adj, hv):
            if qv & radj[v]:
                s.add(qv)
            else:
                s.add(qv | (1 << v))
    return sorted(s)

def f1_mv_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    radj = in_adj(adj)
    s = set()
    for v in range(n):
        mv = full & ~(adj[v] | radj[v] | (1 << v))
        for qv in all_qks(adj, mv):
            q = qv | (1 << v)
            if out2_closed(adj, q) == full:
                s.add(q)
    return sorted(s)

def exact_w(f, mask):
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        s += f[lsb.bit_length() - 1]
        m ^= lsb
    return s

def exact_rhs(f):
    return Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f)

print("=== 1. Exact Verification of F_1(T_8) Quadratic LQK Refutation ===")
n = 8
arcs_t8 = [
    (0,2), (0,4), (0,6), (1,0), (1,2), (1,3), (1,5), (1,6),
    (2,3), (2,6), (2,7), (3,0), (3,4), (3,6), (4,1), (4,2),
    (4,7), (5,0), (5,2), (5,3), (5,4), (6,4), (6,5), (6,7),
    (7,0), (7,1), (7,3), (7,5)
]
adj_t8 = [0] * n
for u, v in arcs_t8:
    adj_t8[u] |= 1 << v
for u in range(n):
    for v in range(u + 1, n):
        assert ((adj_t8[u] >> v) & 1) + ((adj_t8[v] >> u) & 1) == 1
qks_t8 = all_qks(adj_t8)
f1_t8 = f1_qks(adj_t8)
missing = set(qks_t8) - set(f1_t8)
print(f"T_8: |Q|={len(qks_t8)}, |F_1|={len(f1_t8)}, missing king(s)={[m.bit_length()-1 for m in missing]}")
f_t8 = [Fraction(3,10), Fraction(0), Fraction(1,10), Fraction(0), Fraction(2,10), Fraction(0), Fraction(1,10), Fraction(3,10)]
assert sum(f_t8) == 1
rhs_t8 = exact_rhs(f_t8)
best_f1 = max(exact_w(f_t8, out_closed(adj_t8, q)) for q in f1_t8)
best_all = max(exact_w(f_t8, out_closed(adj_t8, q)) for q in qks_t8)
l2_t8 = sum(x * x for x in f_t8)
phi_t8 = best_f1 - rhs_t8
psi_t8 = phi_t8 / (1 - l2_t8)
print(f"  ||f||_2^2 = {l2_t8}, RHS = {rhs_t8}")
print(f"  max F_1 = {best_f1}, max Q = {best_all}")
print(f"  Phi(F_1) = {phi_t8}, Psi(F_1) = {psi_t8}")
assert best_f1 < rhs_t8 and best_all >= rhs_t8
for q in qks_t8:
    v = q.bit_length() - 1
    print(f"    king {v} ({'in F1' if q in f1_t8 else 'MISSING'}): cov={exact_w(f_t8, out_closed(adj_t8, q))}")

print("\n=== 2. Exact Verification of H_{I*}-Lifting (Repair R3) Refutation ===")
arcs_r3 = [(0,5), (1,2), (2,3), (2,5), (3,0), (3,4), (4,5), (5,3)]
adj_r3 = [0] * 6
for u, v in arcs_r3:
    adj_r3[u] |= 1 << v
f_r3 = [Fraction(0), Fraction(0), Fraction(0), Fraction(3,5), Fraction(0), Fraction(2,5)]
f_r3_pos = [Fraction(1,100), Fraction(1,100), Fraction(1,100), Fraction(57,100), Fraction(1,100), Fraction(39,100)]
for label, f in [("sparse", f_r3), ("strictly positive", f_r3_pos)]:
    rhs = exact_rhs(f)
    indep = []
    for mask in range(1, 1 << 6):
        ok = True
        for u in range(6):
            if ((mask >> u) & 1) and (adj_r3[u] & mask):
                ok = False; break
        if ok:
            indep.append(mask)
    istar = max(indep, key=lambda I: (exact_w(f, out_closed(adj_r3, I)), exact_w(f, out2_closed(adj_r3, I)), out_closed(adj_r3, I).bit_count(), out2_closed(adj_r3, I).bit_count()))
    h = ((1 << 6) - 1) & ~out_closed(adj_r3, istar)
    qhs = all_qks(adj_r3, h)
    reps = [(istar & ~out_closed(adj_r3, q)) | q for q in qhs]
    best_rep = max(exact_w(f, out_closed(adj_r3, r)) for r in reps)
    best_all = max(exact_w(f, out_closed(adj_r3, q)) for q in all_qks(adj_r3))
    print(f"  [{label}] I*={[v for v in range(6) if (istar>>v)&1]}, cov(I*)={exact_w(f, out_closed(adj_r3, istar))}, H={[v for v in range(6) if (h>>v)&1]}")
    print(f"    best H_{{I*}}-lift = {best_rep} < 1/2 < RHS = {rhs} (full Q achieves {best_all})")
    assert best_rep < Fraction(1, 2) < rhs <= best_all

print("\n=== 3. F_1^M(D) on C9(1,4) and C11(1,3,4,5) ===")
for name, n, steps in [("C9(1,4)", 9, [1, 4]), ("C11(1,3,4,5)", 11, [1, 3, 4, 5])]:
    adj = [0] * n
    for i in range(n):
        for s in steps:
            adj[i] |= 1 << ((i + s) % n)
    qks = all_qks(adj)
    fm = f1_mv_qks(adj)
    print(f"  {name}: |Q|={len(qks)}, |F_1^M|={len(fm)}")

print("\n=== 4. Hard-core measure on I(D) vs Quadratic LQK ===")
adj_star = [0b1110, 0, 0, 0]
f_star = [Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)]
rhs_star = exact_rhs(f_star)
for lam in [Fraction(1, 10), Fraction(1), Fraction(10), Fraction(100)]:
    num = Fraction(0)
    den = Fraction(0)
    for mask in range(1, 1 << 4):
        if mask != 1 and (mask & 1):
            continue
        w = Fraction(1)
        for v in range(4):
            if (mask >> v) & 1:
                w *= lam * f_star[v]
        num += w * exact_w(f_star, out_closed(adj_star, mask))
        den += w
    print(f"  Star 0->{{1,2,3}}, f=(1/2,1/6,1/6,1/6), lambda={lam}: E_HC={float(num/den):.6f} vs RHS={float(rhs_star):.6f} ({num/den} vs {rhs_star})")
