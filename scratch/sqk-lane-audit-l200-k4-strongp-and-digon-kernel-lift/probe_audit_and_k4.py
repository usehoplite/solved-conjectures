import itertools
from fractions import Fraction

def get_qks(n, adj):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        indep = True
        n1 = mask
        for u in range(n):
            if mask & (1 << u):
                if adj[u] & mask:
                    indep = False
                    break
                n1 |= adj[u]
        if not indep:
            continue
        n2 = n1
        for u in range(n):
            if n1 & (1 << u):
                n2 |= adj[u]
        if n2 == full:
            qks.append((mask, n1))
    return qks

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if adj[u] & (1 << v):
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def is_out_kernel(n, adj, kmask):
    full = (1 << n) - 1
    cov = kmask
    for u in range(n):
        if kmask & (1 << u):
            if adj[u] & kmask:
                return False
            cov |= adj[u]
    return cov == full

def is_irredundant_kernel(n, adj, kmask):
    if not is_out_kernel(n, adj, kmask):
        return False
    for u in range(n):
        if kmask & (1 << u):
            if is_out_kernel(n, adj, kmask ^ (1 << u)):
                return False
    return True

def check_witness(name, n, adj, kmask):
    sf = is_source_free(n, adj)
    irred = is_irredundant_kernel(n, adj, kmask)
    qks = get_qks(n, adj)
    full = (1 << n) - 1
    ks_pairs = []
    sp_pairs = []
    for i in range(len(qks)):
        m1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            m2, c2 = qks[j]
            if (m1 & m2) == 0 and (c1 | c2) == full:
                sp_pairs.append((m1, m2))
                if ((m1 & kmask) | (m2 & kmask)) == kmask:
                    ks_pairs.append((m1, m2))
    oriented = True
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] & (1 << v)) and (adj[v] & (1 << u)):
                oriented = False
    k_verts = [u for u in range(n) if kmask & (1 << u)]
    As = {}
    for k in k_verts:
        As[k] = [u for u in range(n) if adj[u] & (1 << k)]
    print(f"=== {name} (n={n}, oriented={oriented}) ===")
    print(f"  source_free={sf}, irred_kernel={irred}, |QKs|={len(qks)}, SP_pairs={len(sp_pairs)}, KS_pairs={len(ks_pairs)}")
    print(f"  K={k_verts}, A_k={As}")
    if sp_pairs:
        m1, m2 = sp_pairs[0]
        q1 = [u for u in range(n) if m1 & (1 << u)]
        q2 = [u for u in range(n) if m2 & (1 << u)]
        print(f"  Example SP pair: Q1={q1}, Q2={q2}")
    no_k_qks = [m for m, _ in qks if (m & kmask) == 0]
    print(f"  QKs disjoint from K: {len(no_k_qks)}")

w8 = [16, 32, 64, 128, 41, 202, 28, 8]
check_witness("L200 n=8 general", 8, w8, 0b1111)

w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
k12 = None
for comb in itertools.combinations(range(12), 4):
    km = sum(1 << u for u in comb)
    if is_out_kernel(12, w12, km):
        k12 = km
        break
check_witness("L200 n=12 oriented", 12, w12, k12)

def has_kernel(n, adj):
    full = (1 << n) - 1
    for m in range(1, 1 << n):
        indep = True
        cov = m
        for u in range(n):
            if m & (1 << u):
                if adj[u] & m:
                    indep = False
                    break
                cov |= adj[u]
        if indep and cov == full:
            return True
    return False

def has_pure_c3(n, adj):
    for a, b, c in itertools.combinations(range(n), 3):
        e_ab = bool(adj[a] & (1 << b))
        e_ba = bool(adj[b] & (1 << a))
        e_bc = bool(adj[b] & (1 << c))
        e_cb = bool(adj[c] & (1 << b))
        e_ca = bool(adj[c] & (1 << a))
        e_ac = bool(adj[a] & (1 << c))
        if (e_ab and not e_ba and e_bc and not e_cb and e_ca and not e_ac) or \
           (e_ba and not e_ab and e_ac and not e_ca and e_cb and not e_bc):
            return True
    return False

kless_4 = 0
kless_c3 = 0
kless_no_c3 = []
non_1okp_4 = 0
non_1okp_with_kernel = 0
for bits in range(1 << 12):
    adj = [0] * 4
    idx = 0
    for u in range(4):
        for v in range(4):
            if u != v:
                if bits & (1 << idx):
                    adj[u] |= (1 << v)
                idx += 1
    hk = has_kernel(4, adj)
    hc3 = has_pure_c3(4, adj)
    if not hk:
        kless_4 += 1
        if hc3:
            kless_c3 += 1
        else:
            kless_no_c3.append(adj)
    if (not hk) or hc3:
        non_1okp_4 += 1
        if hk:
            non_1okp_with_kernel += 1

print(f"\n4-vertex classification (total 4096):")
print(f"  kernel-less = {kless_4} (pure-C3: {kless_c3}, no pure-C3: {len(kless_no_c3)})")
print(f"  non-1-OKP = {non_1okp_4} (of which kernel-bearing with pure-C3 = {non_1okp_with_kernel})")
print(f"  no-pure-C3 kernel-less graphs: {kless_no_c3}")

print("\nL200 theta_k formula catch on D'=C_3, mu'=(1/3,1/3,1/3):")
p3, q3, r3 = Fraction(2, 3), Fraction(1, 3), Fraction(0)
print(f"  N^-(k)={{0,1}}: p={p3}, q={q3}, r={r3} => L200 theta=(1/2-r)/q = {(Fraction(1,2)-r3)/q3} (> 1!)")
print(f"  Repaired theta=min(1,(1/2-r)/q)=1 => Pr[k in Q]={r3+q3}=1/3<=1/2, Pr[k in N^+[Q]]={p3+r3+q3}=1>=1/2")
print(f"  Or theta=0 (since p+r=2/3>=1/2) => Pr[k in Q]=0<=1/2, Pr[k in N^+[Q]]=2/3>=1/2")
print(f"  N^-(k)={{0,1,2}}: p=1, q=0, r=0 => L200 theta divides by 0; repaired theta=0 works!")
