from fractions import Fraction

def N1_closed(adj, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def N2_closed(adj, mask):
    return N1_closed(adj, N1_closed(adj, mask))

def is_indep(adj, mask):
    m = mask
    while m:
        lsb = m & -m
        if adj[lsb.bit_length() - 1] & mask:
            return False
        m ^= lsb
    return True

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    comp = [0] * n
    for u in range(n):
        in_u = sum((1 << v) for v in range(n) if (adj[v] >> u) & 1)
        comp[u] = full ^ (1 << u) ^ (adj[u] | in_u)
    return comp

def mask_to_list(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]

print("=== Weighted Audit of 8v Repaired Thm 2.15 Witness ===")
adj8 = [16, 68, 168, 2, 14, 153, 181, 27]
comp8 = complement_adj(adj8)
full8 = 255
w8 = [Fraction(0), Fraction(1,3), Fraction(1,3), Fraction(1,3), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
# Check IS-maximizers under w8 (or with tiny weight on 4)
S8 = 1 << 4
U8 = full8 ^ N2_closed(adj8, S8)
print("S={4}: N1[S]=", mask_to_list(N1_closed(adj8, S8)), "w(N1[S])=", sum(w8[i] for i in mask_to_list(N1_closed(adj8, S8))), "U=", mask_to_list(U8))
u_star = 0
B8 = mask_to_list(comp8[u_star])
print("u*=0, B=N_Dbar(0)=", B8)
for idx, b in enumerate(B8, 1):
    Zi = full8 ^ N2_closed(adj8, (1 << u_star) | (1 << b))
    print(f"  b_{idx}={b}, Z_{idx}={mask_to_list(Zi)}")
    for z in mask_to_list(Zi):
        miss_z = full8 ^ N2_closed(adj8, 1 << z)
        print(f"    z={z}: deg_Dbar={comp8[z].bit_count()}, N2[z] misses={mask_to_list(miss_z)}, in_Zi={all((Zi >> m) & 1 for m in mask_to_list(miss_z))}")

print("\n=== Weighted Audit of G_12^{2-step} ===")
adj12 = [464, 452, 456, 482, 462, 23, 1152, 2304, 576, 1279, 2495, 895]
comp12 = complement_adj(adj12)
full12 = (1 << 12) - 1
S12 = 1 << 4
U12 = full12 ^ N2_closed(adj12, S12)
print("S={4}: N1[S]=", mask_to_list(N1_closed(adj12, S12)), "U=", mask_to_list(U12))
B12 = mask_to_list(comp12[0])
print("u*=0, B=N_Dbar(0)=", B12)
for idx, b in enumerate(B12, 1):
    Zi = full12 ^ N2_closed(adj12, (1 << 0) | (1 << b))
    print(f"  b_{idx}={b}, Z_{idx}={mask_to_list(Zi)}")
    for z in mask_to_list(Zi):
        Tz = mask_to_list(comp12[z])
        print(f"    z={z}, N_Dbar(z)={Tz}")
        for k in Tz:
            miss = full12 ^ N2_closed(adj12, (1 << z) | (1 << k))
            print(f"      pair {{{z},{k}}} misses {mask_to_list(miss)}")
            for m in mask_to_list(miss):
                miss_m = full12 ^ N2_closed(adj12, 1 << m)
                print(f"        singleton {{{m}}} misses {mask_to_list(miss_m)}")

print("\n=== Audit T_6* & QR_7 ===")
t6_star = [14, 52, 56, 50, 33, 1]
w_t6 = [Fraction(1,5), Fraction(1,5), Fraction(1,5), Fraction(2,15), Fraction(2,15), Fraction(2,15)]
# Wait: check which vertices in t6_star have which weights!
# In t6_star: out_degs = [3,3,3,3,2,1], 5->0, 4->{0,5}, 0->{1,2,3}, {1,2,3} is C3 beating {4,5}!
# Under w* = (1/5, 2/15, 2/15, 2/15, 1/5, 1/5)? Let's check!
w_t6_alt = [Fraction(1,5), Fraction(2,15), Fraction(2,15), Fraction(2,15), Fraction(1,5), Fraction(1,5)]
for label, w in [("order1", w_t6), ("order2(0,4,5=1/5)", w_t6_alt)]:
    # Check 1-step & 2-step min bad weight
    def is_dag(adj, mask):
        rem = mask
        while rem:
            found = 0
            m = rem
            while m:
                l = m & -m
                u = l.bit_length() - 1
                if (adj[u] & rem) == 0: found |= l
                m ^= l
            if not found: return False
            rem ^= found
        return True
    min_b1 = Fraction(1)
    min_b2 = Fraction(1)
    for u in range(6):
        S1 = 1 << u
        B1 = t6_star[u]
        H1 = 63 ^ (S1 | B1)
        if is_dag(t6_star, H1):
            bw = sum(w[i] for i in mask_to_list(B1))
            if bw < min_b1: min_b1 = bw
        else:
            for v in mask_to_list(H1):
                S2 = 1 << v
                B2 = t6_star[v] & H1
                H2 = H1 ^ (S2 | B2)
                if is_dag(t6_star, H2):
                    bw = sum(w[i] for i in mask_to_list(B1 | B2))
                    if bw < min_b2: min_b2 = bw
    print(f"T_6* {label}: min 1-step bad={min_b1} (cov={1-min_b1}), min 2-step bad={min_b2} (cov={1-min_b2})")

# QR_7: quadratic residues mod 7 are {1, 2, 4}
qr7 = [0] * 7
for u in range(7):
    for r in (1, 2, 4):
        qr7[u] |= 1 << ((u + r) % 7)
# Check ALL k-step acyclic-rem peels on QR_7 under uniform weights (1/7)
def min_kstep_bad_qr7():
    best = 7
    def is_dag(adj, mask):
        rem = mask
        while rem:
            found = 0
            m = rem
            while m:
                l = m & -m
                u = l.bit_length() - 1
                if (adj[u] & rem) == 0: found |= l
                m ^= l
            if not found: return False
            rem ^= found
        return True
    def dfs(rem, bad_cnt):
        nonlocal best
        if bad_cnt >= best:
            return
        if is_dag(qr7, rem):
            best = bad_cnt
            return
        for u in mask_to_list(rem):
            B = qr7[u] & rem
            dfs(rem ^ ((1 << u) | B), bad_cnt + B.bit_count())
    dfs(127, 0)
    return Fraction(best, 7)
print(f"QR_7 min k-step bad (all k>=1, uniform): {min_kstep_bad_qr7()}")
