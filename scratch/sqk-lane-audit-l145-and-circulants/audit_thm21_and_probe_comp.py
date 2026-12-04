import math
from fractions import Fraction

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def D_prime(p, r):
    # D(r) = sum_{u=1}^{p-1} g(u) g(u*r mod p)
    # where g(x) = +1 for 1 <= x <= (p-1)//2, -1 for (p+1)//2 <= x <= p-1.
    half = (p - 1) // 2
    # By symmetry u -> p-u, g(p-u)g((p-u)r) = (-g(u))(-g(ur)) = g(u)g(ur),
    # so D(r) = 2 * sum_{u=1}^{half} g(u*r mod p).
    s = 0
    cur = 0
    for u in range(1, half + 1):
        cur += r
        if cur >= p:
            cur -= p
        if cur <= half:
            s += 1
        else:
            s -= 1
    return 2 * s

def audit_thm21_primes():
    primes = [p for p in range(11, 3701) if is_prime(p)]
    print(f"Number of primes in [11, 3700]: {len(primes)} (first={primes[0]}, last={primes[-1]})")
    # Check Lane 145's claim:
    # 1. For ALL primes 11 <= p <= 3700, for all r in {1..p-2}:
    #    If r not in {p-3, (-3)^-1 mod p}, then D(r) > -(p-1)/3 (i.e. 3*D(r) > -(p-1)).
    # 2. For r in {p-3, (-3)^-1 mod p}, D(r) >= -(p-1)/3 (exact formula!).
    # 3. Also check if ANY triple {1, r1, r2} (oriented) fails 8*N_+ = (p-1)+D(r1)+D(r2)+D(r2/r1) > 0!
    # Wait: if r1 = -3, r2 = -3^-1, then r2/r1 = 1/9; what if D(-3) = -(p-1)/3?
    # Then D(r1) + D(r2) + D(r2/r1) >= -(p-1)/3 - (p-1)/3 + D(1/9) > -(p-1) as long as D(1/9) > -(p-1)/3!
    # Check for ALL primes 11 <= p <= 3700!
    worst_non_neg3 = Fraction(1, 1)
    worst_pair = None
    violations = 0
    neg3_violations = 0
    for p in primes:
        inv_neg3 = pow(p - 3, p - 2, p)
        for r in range(1, p - 1):
            d = D_prime(p, r)
            if r == p - 3 or r == inv_neg3:
                if 3 * d < -(p - 1):
                    neg3_violations += 1
                    print(f"NEG3 VIOLATION: p={p}, r={r}, D={d}, -(p-1)/3={-(p-1)/3}")
            else:
                if 3 * d <= -(p - 1):
                    violations += 1
                    print(f"VIOLATION: p={p}, r={r}, D={d}, -(p-1)/3={-(p-1)/3}")
                ratio = Fraction(d, p - 1)
                if ratio < worst_non_neg3:
                    worst_non_neg3 = ratio
                    worst_pair = (p, r, d)
    print(f"512-prime audit: violations={violations}, neg3_violations={neg3_violations}")
    print(f"Worst non-{{-3,-3^-1}} ratio D(r)/(p-1) = {worst_non_neg3} at p={worst_pair[0]}, r={worst_pair[1]}, D={worst_pair[2]}")
    # Also check D(-3) exact values for p = 11, 13, 17, 19, 23, 29, 31
    print("Sample D(-3) values:")
    for p in [11, 13, 17, 19, 23, 29, 31]:
        d = D_prime(p, p - 3)
        print(f"  p={p} (mod 6 = {p%6}): D(-3)={d}, -(p-1)/3={Fraction(-(p-1), 3)}, diff={d + Fraction(p-1, 3)}")

if __name__ == '__main__':
    audit_thm21_primes()
