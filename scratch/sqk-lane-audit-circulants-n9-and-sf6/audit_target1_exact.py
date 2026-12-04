import math
from fractions import Fraction

# Independent audit of Lane 151's 5 HC-failure orbits + Riemann bounds + Case A/B bounds

def circulant_adj(n, S):
    adj = [0] * n
    for v in range(n):
        for s in S:
            adj[v] |= 1 << ((v + s) % n)
    return adj

def is_acyclic(n, adj, mask):
    rem = mask
    while rem:
        prog = False
        cur = rem
        while cur:
            lb = cur & -cur
            v = lb.bit_length() - 1
            cur ^= lb
            if (adj[v] & rem) == 0:
                rem ^= lb
                prog = True
        if not prog:
            return False
    return True

def is_2_acyclic(n, adj):
    # Fix vertex 0 in A
    all_mask = (1 << n) - 1
    for sub in range(1 << (n - 1)):
        A = (sub << 1) | 1
        B = all_mask ^ A
        if is_acyclic(n, adj, A) and is_acyclic(n, adj, B):
            return True, (A, B)
    return False, None

def check_2_cover(n, adj):
    all_mask = (1 << n) - 1
    # Find all QKs (for n <= 15, branch on independent sets!)
    # Actually for circulants, we can check if there exist 2 disjoint QKs covering V in N^+[Q1] u N^+[Q2]
    # Using backtracking on independent sets of size <= n//2
    qks = []
    def dfs(v, Q, forbid, nplus):
        if v == n:
            if Q == 0: return
            r1 = Q | nplus
            r2 = r1
            cur = nplus
            while cur:
                lb = cur & -cur
                u = lb.bit_length() - 1
                cur ^= lb
                r2 |= adj[u]
            if r2 == all_mask:
                qks.append((Q, r1))
            return
        # skip v
        dfs(v + 1, Q, forbid, nplus)
        if not ((forbid >> v) & 1):
            # add v: forbid v and N^+(v) and N^-(v)
            f2 = forbid | (1 << v) | adj[v]
            for u in range(n):
                if (adj[u] >> v) & 1:
                    f2 |= (1 << u)
            dfs(v + 1, Q | (1 << v), f2, nplus | adj[v])
    dfs(0, 0, 0, 0)
    for i in range(len(qks)):
        Q1, C1 = qks[i]
        for j in range(i + 1, len(qks)):
            Q2, C2 = qks[j]
            if (Q1 & Q2) == 0 and (C1 | C2) == all_mask:
                return True, len(qks), (Q1, Q2)
    return False, len(qks), None

orbits = [
    (7, (1, 2, 4)),
    (9, (1, 4, 6)),
    (12, (1, 4, 9)),
    (15, (1, 6, 10)),
    (15, (1, 10, 12)),
]
print("=== Auditing the 5 Extended-HC-Failure Orbits ===")
for n, S in orbits:
    adj = circulant_adj(n, S)
    acyc2, part = is_2_acyclic(n, adj)
    cov2, nqks, pair = check_2_cover(n, adj)
    print(f"  Circ({n}, {S}): 2-acyclic={acyc2}, 2-cover={cov2}, #QKs={nqks}")

# Verify Riemann bounds D_m(1, 9) >= m/9 - 18 and D_{3q}(1, 1+-q) >= n/9 - 12
def g_sign(r, m):
    r %= m
    if r == 0 or 2 * r == m:
        return 0
    return 1 if 2 * r < m else -1

def D_sum(m, x, y):
    return sum(g_sign(u * x, m) * g_sign(u * y, m) for u in range(m))

min_margin_19 = Fraction(10**9)
worst_19 = None
for m in range(1, 500):
    d = D_sum(m, 1, 9)
    margin = Fraction(d) - (Fraction(m, 9) - 18)
    if margin < min_margin_19:
        min_margin_19 = margin
        worst_19 = (m, d)
print(f"\nRiemann bound D_m(1, 9) >= m/9 - 18 for 1 <= m < 500: min margin = {min_margin_19} at {worst_19}")

min_margin_3q = Fraction(10**9)
worst_3q = None
for q in range(1, 200):
    n = 3 * q
    for sgn in (1, -1):
        d = D_sum(n, 1, 1 + sgn * q)
        margin = Fraction(d) - (Fraction(n, 9) - 12)
        if margin < min_margin_3q:
            min_margin_3q = margin
            worst_3q = (n, sgn, d)
print(f"Riemann bound D_{{3q}}(1, 1+-q) >= n/9 - 12 for 1 <= q < 200: min margin = {min_margin_3q} at {worst_3q}")
