from fractions import Fraction
from probe_basics import get_qks, exact_wlqk_lp

adj = [2, 28, 296, 400, 324, 91, 143, 55, 227]
n = 9
# Check oriented, alpha(D), SC, Two-OKP, Strong-P, exact WLQK!
oriented = all(not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1)) for u in range(n) for v in range(u+1, n))
print("Oriented:", oriented)
max_indep = 0
for mask in range(1, 1 << n):
    ok = True
    for u in range(n):
        if (mask >> u) & 1:
            if adj[u] & mask:
                ok = False; break
    if ok:
        max_indep = max(max_indep, mask.bit_count())
print("alpha(D):", max_indep)

def has_ok(mask):
    for sub in range(1, 1 << n):
        if (sub & mask) != sub: continue
        ok = True
        n1 = sub
        for u in range(n):
            if (sub >> u) & 1:
                if adj[u] & sub: ok = False; break
                n1 |= adj[u]
        if ok and (n1 & mask) == mask:
            return sub
    return 0

all_v = (1 << n) - 1
twokp = None
for v1 in range(1, 1 << (n - 1)):
    v2 = all_v ^ v1
    k1 = has_ok(v1)
    if k1:
        k2 = has_ok(v2)
        if k2:
            twokp = (v1, k1, v2, k2)
            break
print("Two-OKP:", twokp)
if twokp:
    v1, k1, v2, k2 = twokp
    print("  V1:", [i for i in range(n) if (v1>>i)&1], "K1:", [i for i in range(n) if (k1>>i)&1])
    print("  V2:", [i for i in range(n) if (v2>>i)&1], "K2:", [i for i in range(n) if (k2>>i)&1])

qks = get_qks(n, adj)
print("Num QKs:", len(qks))
for q, c in qks:
    print("  QK:", [i for i in range(n) if (q>>i)&1], "cov:", [i for i in range(n) if (c>>i)&1])
sp = any((c1 | c2) == all_v for _, c1 in qks for _, c2 in qks)
print("Strong-P:", sp)
t, w, p = exact_wlqk_lp(n, [c for _, c in qks])
print("Exact t_WLQK:", t, "w=", w)

# Check if Two-IN-KP (V = V1 u V2 with in-kernels N^-[K_i] = V_i)
rev = [0] * n
for u in range(n):
    for v in range(n):
        if (adj[u] >> v) & 1:
            rev[v] |= (1 << u)

def has_ik(mask):
    for sub in range(1, 1 << n):
        if (sub & mask) != sub: continue
        ok = True
        n1 = sub
        for u in range(n):
            if (sub >> u) & 1:
                if rev[u] & sub: ok = False; break
                n1 |= rev[u]
        if ok and (n1 & mask) == mask:
            return sub
    return 0

two_ikp = None
for v1 in range(1, 1 << (n - 1)):
    v2 = all_v ^ v1
    k1 = has_ik(v1)
    if k1:
        k2 = has_ik(v2)
        if k2:
            two_ikp = (v1, k1, v2, k2)
            break
print("Two-IN-KP:", two_ikp)

# Check if D is strongly connected
def is_sc(n, adj):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                m ^= lb
        if vis != (1 << n) - 1:
            return False
    return True
print("Strongly connected:", is_sc(n, adj))
print("d^+:", [adj[u].bit_count() for u in range(n)])
print("d^-:", [rev[u].bit_count() for u in range(n)])
