import math

def has_extended_hc(n, a, b, c):
    half = n // 2  # [1, floor(n/2)]
    for u in range(1, n):
        ua = (u * a) % n
        ub = (u * b) % n
        uc = (u * c) % n
        if 1 <= ua <= half and 1 <= ub <= half and 1 <= uc <= half:
            return u
    return 0

def has_strict_hc(n, a, b, c):
    half = (n - 1) // 2
    for u in range(1, n):
        ua = (u * a) % n
        ub = (u * b) % n
        uc = (u * c) % n
        if 1 <= ua <= half and 1 <= ub <= half and 1 <= uc <= half:
            return u
    return 0

# 1. Check ALL connected 3-reg oriented circulants for 7 <= n <= 35 under BOTH strict and extended HC
print("=== Connected 3-reg oriented circulants 7 <= n <= 35 ===")
ext_fails = []
strict_only_fails = []
for n in range(7, 36):
    seen_ext = set()
    for a in range(1, n):
        if (2 * a) % n == 0: continue
        for b in range(a + 1, n):
            if (2 * b) % n == 0 or (a + b) % n == 0: continue
            for c in range(b + 1, n):
                if (2 * c) % n == 0 or (a + c) % n == 0 or (b + c) % n == 0: continue
                if math.gcd(math.gcd(a, b), math.gcd(c, n)) != 1: continue
                u_ext = has_extended_hc(n, a, b, c)
                if u_ext == 0:
                    # canonicalize under Z_n^*
                    orb = min(tuple(sorted(((u*a)%n, (u*b)%n, (u*c)%n))) for u in range(1, n) if math.gcd(u, n) == 1)
                    seen_ext.add(orb)
                else:
                    u_str = has_strict_hc(n, a, b, c)
                    if u_str == 0:
                        orb = min(tuple(sorted(((u*a)%n, (u*b)%n, (u*c)%n))) for u in range(1, n) if math.gcd(u, n) == 1)
                        if (n, orb) not in strict_only_fails:
                            strict_only_fails.append((n, orb))
    if seen_ext:
        for orb in sorted(seen_ext):
            ext_fails.append((n, orb))

print("Extended HC failures (7 <= n <= 35):", ext_fails)
print("Strict-only HC failures (pass extended, fail strict) count:", len(strict_only_fails))
for ex in strict_only_fails[:10]:
    print("  strict-only fail:", ex)

# 2. Check Case A analytic threshold:
# S(alpha, beta; m, r) >= -m/3 - 4*sqrt(m) and (2m - 30)^2 > 144m
print("\n=== Case A threshold check ===")
for m in range(60, 66):
    lhs = (2*m - 30)**2
    rhs = 144*m
    print(f"  m={m}: (2m-30)^2={lhs}, 144m={rhs}, lhs>rhs: {lhs > rhs}")

# 3. Check Case A bad example q=5, m=7, n=35, S={7, 1, 15}
print("\n=== Case A gamma=1 test: n=35, S={7, 1, 15} ===")
print("  u_ext =", has_extended_hc(35, 7, 1, 15), "u_str =", has_strict_hc(35, 7, 1, 15))

# 4. Check Case B Fourier bound & Cert 1 / Cert 3a / Cert 3b threshold alignment
# Wait: where does n >= 3952 come from in Case B?
# Let's compute!
# For g_x, g_y: D_m(x, y) >= -m/5 - 4*g_x*g_y*sqrt(m).
# We want D_m(x, y) >= -m/4 (or -m/3?)
# -m/5 - 4*g_x*g_y*sqrt(m) >= -m/4  <=>  m/20 >= 4*g_x*g_y*sqrt(m)  <=>  sqrt(m) >= 80*g_x*g_y
# For g_x=1, g_y=1: m >= 6400? Wait, what if the bound is -m/3?
# -m/5 - 4*sqrt(m) >= -m/3  <=>  2m/15 >= 4*sqrt(m)  <=>  sqrt(m) >= 30  <=>  m >= 900!
# What about D_m >= -m/4 with 4*sqrt(m)? Wait: why 3952?
print("\n=== Check 3952 / 650 / 990 arithmetic ===")
for g in [1, 2]:
    # Suppose 8*N_+ = m - Z + D(a,b) + D(a,c) + D(b,c)
    # With g_x=2, g_y=1: D >= -m/5 - 8*sqrt(m). Wait: for -m/4: 8*20 = 160 -> 25600.
    # Wait: what is sqrt(3952)? 62.8649!
    print(f"  sqrt(3952) = {math.sqrt(3952):.4f}, 62^2 = {62**2}, 63^2 = {63**2}")
EOF
