from fractions import Fraction
from itertools import combinations

def N1_closed(adj, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= adj[u]
        m ^= lsb
    return res

def N1_open(adj, mask):
    res = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= adj[u]
        m ^= lsb
    return res & ~mask

def N2_closed(adj, mask):
    n1 = N1_closed(adj, mask)
    return N1_closed(adj, n1)

def is_indep(adj, mask):
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lsb
    return True

def is_oriented(adj):
    n = len(adj)
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                return False
    return True

def is_sc(adj):
    n = len(adj)
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                nxt ^= lsb
        if vis != full:
            return False
    return True

def all_indep_sets(adj):
    n = len(adj)
    res = []
    for mask in range(1, 1 << n):
        if is_indep(adj, mask):
            res.append(mask)
    return res

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [m for m in all_indep_sets(adj) if N2_closed(adj, m) == full]

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    comp = [0] * n
    for u in range(n):
        in_u = 0
        for v in range(n):
            if (adj[v] >> u) & 1:
                in_u |= 1 << v
        comp[u] = full ^ (1 << u) ^ (adj[u] | in_u)
    return comp

def mask_to_list(mask):
    res = []
    while mask:
        lsb = mask & -mask
        res.append(lsb.bit_length() - 1)
        mask ^= lsb
    return res

print("=== 1. Audit 8v Repaired Thm 2.15 Witness ===")
adj8 = [16, 68, 168, 2, 14, 153, 181, 27]
n8 = len(adj8)
comp8 = complement_adj(adj8)
print("n=", n8, "oriented=", is_oriented(adj8), "SC=", is_sc(adj8))
isets8 = all_indep_sets(adj8)
alpha8 = max(m.bit_count() for m in isets8)
max_deg_comp8 = max(c.bit_count() for c in comp8)
print("alpha=", alpha8, "Delta(D_bar)=", max_deg_comp8)
print("D_bar edges:", [(u, mask_to_list(comp8[u])) for u in range(n8) if comp8[u]])
best_cov = max(N1_closed(adj8, m).bit_count() for m in isets8)
max_is = [m for m in isets8 if N1_closed(adj8, m).bit_count() == best_cov]
print("Max IS cov:", best_cov, "maximizers:", [mask_to_list(m) for m in max_is])
full8 = (1 << n8) - 1
for S in max_is:
    U = full8 ^ N2_closed(adj8, S)
    print("  S=", mask_to_list(S), "N1[S]=", mask_to_list(N1_closed(adj8, S)), "U=", mask_to_list(U))
    if U.bit_count() == 1:
        u_star = U.bit_length() - 1
        B = mask_to_list(comp8[u_star])
        print("  u*=", u_star, "B=", B)
        for idx, b in enumerate(B, 1):
            pair = (1 << u_star) | (1 << b)
            Zi = full8 ^ N2_closed(adj8, pair)
            print(f"    i={idx}, b_i={b}, Z_{idx}={mask_to_list(Zi)}")
            for z in mask_to_list(Zi):
                miss_z = full8 ^ N2_closed(adj8, 1 << z)
                print(f"      z={z}, deg_Dbar(z)={comp8[z].bit_count()}, N2[z] misses={mask_to_list(miss_z)}")

print("\n=== 2. Audit Naive Out-Kernel 100%-Coverage Refutations ===")
for name, adj in [("5v", [14, 4, 8, 2, 1]), ("6v SC", [14, 4, 24, 2, 35, 1])]:
    n = len(adj)
    qks = all_qks(adj)
    print(f"{name}: n={n}, oriented={is_oriented(adj)}, SC={is_sc(adj)}, #QKs={len(qks)}")
    witnesses = []
    for T in range(1, 1 << n):
        has_ok = False
        sub = T
        while sub:
            if is_indep(adj, sub) and (N1_closed(adj, sub) & T) == T:
                has_ok = True
                break
            sub = (sub - 1) & T
        if not has_ok:
            continue
        covered = any((N1_closed(adj, q) & T) == T for q in qks)
        if not covered:
            is_okp = True
            st = T
            while st:
                ok_st = False
                k = st
                while k:
                    if is_indep(adj, k) and (N1_closed(adj, k) & st) == st:
                        ok_st = True
                        break
                    k = (k - 1) & st
                if not ok_st:
                    is_okp = False
                    break
                st = (st - 1) & T
            witnesses.append((T, is_okp))
    print(f"  #subsets T with out-kernel but no 100%-covering QK: {len(witnesses)}")
    for T, okp in witnesses[:5]:
        print(f"    T={mask_to_list(T)}, OKP={okp}")

print("\n=== 3. Audit G_12^{2-step} ===")
adj12 = [464, 452, 456, 482, 462, 23, 1152, 2304, 576, 1279, 2495, 895]
n12 = len(adj12)
comp12 = complement_adj(adj12)
full12 = (1 << n12) - 1
print("n=", n12, "oriented=", is_oriented(adj12), "SC=", is_sc(adj12))
print("D_bar edges:", [(u, mask_to_list(comp12[u])) for u in range(n12) if comp12[u]])
max_deg12 = max(c.bit_count() for c in comp12)
isets12 = all_indep_sets(adj12)
alpha12 = max(m.bit_count() for m in isets12)
print("alpha=", alpha12, "Delta(D_bar)=", max_deg12)
best_cov12 = max(N1_closed(adj12, m).bit_count() for m in isets12)
max_is12 = [m for m in isets12 if N1_closed(adj12, m).bit_count() == best_cov12]
print("Max IS cov:", best_cov12, "maximizers:", [mask_to_list(m) for m in max_is12])
for S in max_is12:
    U = full12 ^ N2_closed(adj12, S)
    print("  S=", mask_to_list(S), "U=", mask_to_list(U))
    if U.bit_count() == 1:
        u_star = U.bit_length() - 1
        B = mask_to_list(comp12[u_star])
        print("  u*=", u_star, "B=", B)
        for idx, b in enumerate(B, 1):
            Zi = full12 ^ N2_closed(adj12, (1 << u_star) | (1 << b))
            print(f"    i={idx}, b_i={b}, Z_{idx}={mask_to_list(Zi)}")
            for z in mask_to_list(Zi):
                Tz = mask_to_list(comp12[z])
                print(f"      z={z}, N_Dbar(z)={Tz}")
                for k in Tz:
                    miss = full12 ^ N2_closed(adj12, (1 << z) | (1 << k))
                    print(f"        pair {{{z},{k}}} misses {mask_to_list(miss)}")
                    for m in mask_to_list(miss):
                        miss_m = full12 ^ N2_closed(adj12, 1 << m)
                        print(f"          singleton {{{m}}} misses {mask_to_list(miss_m)}")
