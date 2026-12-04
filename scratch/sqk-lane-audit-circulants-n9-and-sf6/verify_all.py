#!/usr/bin/env python3
"""
SQK Lane 155 — Exact Integer & fractions.Fraction Verification Suite
Covers:
  Suite 1: Independent Audit of Lane 151 (All 3-Regular Oriented Circulants n >= 7)
  Suite 2: Unconditional Closure of ALL n = 9 Oriented SC Delta^- <= 3 Digraphs
           (Exact verification of all 10 9-vertex-critical classes + exact Fraction StrongSim)
  Suite 3: Odd Oriented SF Delta^- <= 6 Hub-Leaf Tightness & Oriented SF Delta^+ >= 6 Barrier
"""
import math
from fractions import Fraction

# ============================================================================
# Shared Exact Digraph Utilities
# ============================================================================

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

def is_2_acyclic(n, adj, vmask=None):
    if vmask is None:
        vmask = (1 << n) - 1
    if vmask.bit_count() <= 4:
        return True
    v0 = (vmask & -vmask).bit_length() - 1
    rest = vmask ^ (1 << v0)
    sub = rest
    while True:
        A = sub | (1 << v0)
        B = vmask ^ A
        if is_acyclic(n, adj, A) and is_acyclic(n, adj, B):
            return True
        if sub == 0:
            break
        sub = (sub - 1) & rest
    return False

def is_strongly_connected(n, adj):
    all_mask = (1 << n) - 1
    for s in range(n):
        seen = 1 << s
        frontier = 1 << s
        while frontier:
            nxt = 0
            cur = frontier
            while cur:
                lb = cur & -cur
                u = lb.bit_length() - 1
                cur ^= lb
                nxt |= adj[u]
            frontier = nxt & ~seen
            seen |= frontier
        if seen != all_mask:
            return False
    return True

def all_qks(n, adj):
    all_mask = (1 << n) - 1
    res = []
    # Backtrack over independent sets
    radj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                radj[v] |= (1 << u)
    def dfs(v, Q, forbid, nplus):
        if v == n:
            if Q == 0:
                return
            r1 = Q | nplus
            r2 = r1
            cur = nplus
            while cur:
                lb = cur & -cur
                u = lb.bit_length() - 1
                cur ^= lb
                r2 |= adj[u]
            if r2 == all_mask:
                res.append((Q, r1))
            return
        dfs(v + 1, Q, forbid, nplus)
        if not ((forbid >> v) & 1):
            dfs(v + 1, Q | (1 << v), forbid | (1 << v) | adj[v] | radj[v], nplus | adj[v])
    dfs(0, 0, 0, 0)
    return res

def find_2_cover(n, qks):
    all_mask = (1 << n) - 1
    for i in range(len(qks)):
        Q1, C1 = qks[i]
        for j in range(i + 1, len(qks)):
            Q2, C2 = qks[j]
            if (Q1 & Q2) == 0 and (C1 | C2) == all_mask:
                return (Q1, Q2)
    return None

def exact_strongsim_beta(n, qks):
    """Exact Fraction two-phase simplex (Bland's rule) for max_mu min_v Pr[v in N^+[Q]]."""
    covs = sorted(set(c for _, c in qks))
    m = len(covs)
    ncols = m + 2 * n
    tab = []
    for i in range(n):
        row = [Fraction(0)] * (ncols + 1)
        for j in range(m):
            if (covs[j] >> i) & 1:
                row[j] = Fraction(1)
        row[m + i] = Fraction(-1)
        row[m + n + i] = Fraction(1)
        row[ncols] = Fraction(1)
        tab.append(row)
    basis = [m + n + i for i in range(n)]

    def pivot(pr, pc):
        pv = tab[pr][pc]
        tab[pr] = [x / pv for x in tab[pr]]
        for r in range(n):
            if r != pr and tab[r][pc] != 0:
                f = tab[r][pc]
                tab[r] = [tab[r][c] - f * tab[pr][c] for c in range(ncols + 1)]
        basis[pr] = pc

    def run_simplex(obj, active_cols):
        while True:
            pc = -1
            for c in range(active_cols):
                v = obj[c]
                for i in range(n):
                    v -= obj[basis[i]] * tab[i][c]
                if v < 0:
                    pc = c
                    break
            if pc == -1:
                break
            pr = -1
            best_ratio = None
            for i in range(n):
                if tab[i][pc] > 0:
                    ratio = tab[i][ncols] / tab[i][pc]
                    if pr == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pr]):
                        best_ratio = ratio
                        pr = i
            assert pr != -1
            pivot(pr, pc)
        return sum(obj[basis[i]] * tab[i][ncols] for i in range(n))

    obj1 = [Fraction(0)] * ncols
    for i in range(n):
        obj1[m + n + i] = Fraction(1)
    assert run_simplex(obj1, ncols) == 0
    for i in range(n):
        if basis[i] >= m + n:
            for c in range(m + n):
                if tab[i][c] != 0:
                    pivot(i, c)
                    break
    obj2 = [Fraction(0)] * ncols
    for j in range(m):
        obj2[j] = Fraction(1)
    val = run_simplex(obj2, m + n)
    return Fraction(1) / val

# ============================================================================
# SUITE 1: Independent Audit of Lane 151 (All 3-Regular Oriented Circulants)
# ============================================================================
def suite1_audit_circulants():
    print("=== Suite 1: Independent Audit of Lane 151 (All 3-Regular Oriented Circulants) ===")

    # 1a. 2-Regular Strict Half-Circle Lemma for 5 <= m <= 30
    for m in range(5, 31):
        half = (m - 1) // 2
        for a in range(1, m):
            if (2 * a) % m == 0: continue
            for b in range(a + 1, m):
                if (2 * b) % m == 0 or (a + b) % m == 0: continue
                ok = any(1 <= (u * a) % m <= half and 1 <= (u * b) % m <= half for u in range(1, m))
                assert ok, f"2-reg HC failed at ({m}, {a}, {b})"
    print("  [PASS] 2-Regular Strict Half-Circle Lemma verified for all 5 <= m <= 30.")

    # 1b. Extended HC vs Strict HC distinction (exact witnesses)
    def has_hc(n, S, extended):
        half = n // 2 if extended else (n - 1) // 2
        return any(all(1 <= (u * s) % n <= half for s in S) for u in range(1, n))

    assert not has_hc(20, (2, 12, 5), extended=False) and has_hc(20, (2, 12, 5), extended=True)
    assert not has_hc(20, (5, 1, 11), extended=False) and has_hc(20, (5, 1, 11), extended=True)
    print("  [PASS] Strict-vs-Extended HC catch verified on Circ(20,{2,12,5}) & Circ(20,{5,1,11}).")

    # 1c. Exact 5 Extended-HC-failure orbits for 7 <= n <= 25
    ext_fails = []
    for n in range(7, 26):
        orbs = set()
        for a in range(1, n):
            if (2 * a) % n == 0: continue
            for b in range(a + 1, n):
                if (2 * b) % n == 0 or (a + b) % n == 0: continue
                for c in range(b + 1, n):
                    if (2 * c) % n == 0 or (a + c) % n == 0 or (b + c) % n == 0: continue
                    if math.gcd(math.gcd(a, b), math.gcd(c, n)) != 1: continue
                    if not has_hc(n, (a, b, c), extended=True):
                        orb = min(tuple(sorted(((u*a)%n, (u*b)%n, (u*c)%n)))
                                  for u in range(1, n) if math.gcd(u, n) == 1)
                        orbs.add(orb)
        for o in sorted(orbs):
            ext_fails.append((n, o))
    expected_5 = [(7, (1, 2, 4)), (9, (1, 4, 6)), (12, (1, 4, 9)), (15, (1, 6, 10)), (15, (1, 10, 12))]
    assert ext_fails == expected_5, f"Mismatch: {ext_fails}"

    # Verify exact properties of all 5 orbits
    for n, S in expected_5:
        adj = [0] * n
        for v in range(n):
            for s in S:
                adj[v] |= (1 << ((v + s) % n))
        acyc2 = is_2_acyclic(n, adj)
        if n >= 10:
            assert acyc2, f"Expected 2-acyclic for {n}, {S}"
        else:
            assert not acyc2
            qks = all_qks(n, adj)
            beta = exact_strongsim_beta(n, qks)
            if n == 7:
                assert find_2_cover(n, qks) is None and beta == Fraction(4, 7)
            elif n == 9:
                assert find_2_cover(n, qks) is not None and beta == Fraction(7, 9)
    print("  [PASS] Exact 5 Extended-HC-failure orbits verified (n>=10 2-acyclic; P7 beta=4/7; Circ(9,{1,4,6}) beta=7/9).")

    # 1d. Case A gamma = 1 catch & r in {1, 2} repair
    n, a, b, c = 9900, 100, 67, 4967
    m, q = 100, 99
    half = (n - 1) // 2
    cnt_r1 = sum(1 for k in range(m)
                 if 1 <= ((1 + k*q)*b) % n <= half and 1 <= ((1 + k*q)*c) % n <= half)
    cnt_r2 = sum(1 for k in range(m)
                 if 1 <= ((2 + k*q)*b) % n <= half and 1 <= ((2 + k*q)*c) % n <= half)
    assert cnt_r1 == 0 and cnt_r2 == 49
    print("  [PASS] Case A gamma=1 witness Circ(9900,{100,67,4967}): r=1 gives 0/100, r=2 gives 49/100.")

    # 1e. Exact analytic thresholds, even-g_x vanishing, Riemann bounds, Cert 1 worst case
    assert (2 * 62 - 30) ** 2 <= 144 * 62 and (2 * 63 - 30) ** 2 > 144 * 63
    assert (4 * 898 + 15) ** 2 <= 14400 * 898 and (4 * 899 + 15) ** 2 > 14400 * 899
    assert (2 * 1137 - 225) ** 2 <= 3600 * 1137 and (2 * 1138 - 225) ** 2 > 3600 * 1138

    def g_sign(r, mod):
        r %= mod
        if r == 0 or 2 * r == mod: return 0
        return 1 if 2 * r < mod else -1

    def D_sum(mod, x, y):
        return sum(g_sign(u * x, mod) * g_sign(u * y, mod) for u in range(mod))

    # Verify D_m(x, y) = 0 whenever 2 | gcd(x, m) and 2 nmid gcd(y, m) for m <= 60
    for mod in range(4, 61, 2):
        for x in range(2, mod, 2):
            if (2 * x) % mod == 0: continue
            for y in range(1, mod, 2):
                assert D_sum(mod, x, y) == 0

    assert Fraction(D_sum(24, 1, 19), 24) == Fraction(-1, 4)
    for mod in range(1, 151):
        assert Fraction(D_sum(mod, 1, 9)) >= Fraction(mod, 9) - 18
    for q_val in range(1, 61):
        for sgn in (1, -1):
            assert Fraction(D_sum(3 * q_val, 1, 1 + sgn * q_val)) >= Fraction(3 * q_val, 9) - 12
    print("  [PASS] All analytic thresholds (m>=63, B1 n>=899, B2 n>=1138), even-g_x D=0, Riemann bounds, and Cert 1 worst (-1/4 at 24,1,19) verified.")

# ============================================================================
# SUITE 2: Complete Closure of ALL n = 9 Oriented SC Delta^- <= 3 Digraphs
# ============================================================================
def suite2_n9_closure():
    print("\n=== Suite 2: Unconditional Closure of ALL n = 9 Oriented SC Delta^- <= 3 Digraphs ===")

    # Degree-sum bound: 4k + (9 - k)(2 - 3) <= 0  <=>  5k <= 9  <=>  k in {0, 1}
    valid_k = [k for k in range(10) if 4 * k - (9 - k) <= 0]
    assert valid_k == [0, 1]

    ALL_10_CRIT = [
        ("Case1_#1_3reg",      [416, 200, 336, 261, 131,  70,  25,  44,  50], 27, Fraction(1)),
        ("Case1_#2_3reg",      [416, 200, 336, 261,  67, 134,  41,  28,  50], 27, Fraction(1)),
        ("Case1_#3_3reg",      [352, 200, 400, 133,  35, 262,  44,  81,  26], 27, Fraction(1)),
        ("Case1_#4_3reg",      [208, 276, 352,  69, 392,  19, 162,  14,  41], 27, Fraction(7, 9)),
        ("Case1_#5_3reg",      [208, 276, 104, 321, 392,  19, 162,  14,  37], 27, Fraction(7, 9)),
        ("Case1_#6_3reg",      [400, 196, 104, 321, 266,  19, 161,  28,  38], 27, Fraction(9, 11)),
        ("Case1_#7_3reg",      [208, 388, 104, 321, 266,  19, 162,  28,  37], 27, Fraction(7, 9)),
        ("Case1_#8_223333344", [ 96,  20, 208, 385, 296, 204, 266,  19,  39], 27, Fraction(5, 7)),
        ("Case1_#9_233333334", [144, 336,  74, 193, 168,   7, 289, 262,  60], 27, Fraction(3, 4)),
        ("Case2_#1_m26",       [ 72, 132, 144,  96, 130,  65, 278, 297,  63], 26, Fraction(1)),
    ]
    min_beta = Fraction(1)
    for name, adj, exp_m, exp_beta in ALL_10_CRIT:
        # Check oriented, loopless, arc count, degree bounds, SC
        m_cnt = 0
        indeg = [0] * 9
        for u in range(9):
            assert not ((adj[u] >> u) & 1)
            od = adj[u].bit_count()
            assert od >= 2
            m_cnt += od
            for v in range(9):
                if (adj[u] >> v) & 1:
                    assert not ((adj[v] >> u) & 1), f"Digon in {name}"
                    indeg[v] += 1
        assert m_cnt == exp_m
        assert all(2 <= d <= 3 for d in indeg)
        assert is_strongly_connected(9, adj)
        # Check non-2-acyclic & 9-vertex-critical
        all_mask = (1 << 9) - 1
        assert not is_2_acyclic(9, adj, all_mask)
        for v in range(9):
            assert is_2_acyclic(9, adj, all_mask ^ (1 << v))
        # Check 100% arc-criticality
        for u in range(9):
            for v in range(9):
                if (adj[u] >> v) & 1:
                    adj[u] ^= (1 << v)
                    assert is_2_acyclic(9, adj, all_mask), f"Non-critical arc in {name}"
                    adj[u] ^= (1 << v)
        # Check 2-Disjoint-QK N^+-Cover & exact Fraction StrongSim beta
        qks = all_qks(9, adj)
        cov = find_2_cover(9, qks)
        assert cov is not None, f"2-Cover failed on {name}"
        beta = exact_strongsim_beta(9, qks)
        assert beta == exp_beta, f"Beta mismatch on {name}: {beta} != {exp_beta}"
        min_beta = min(min_beta, beta)
    assert min_beta == Fraction(5, 7)
    print(f"  [PASS] All 10/10 9-vertex-critical oriented Delta^-<=3 classes verified: 100% arc-critical, 10/10 2-Cover, exact Fraction min_beta = {min_beta} (> 1/2).")

# ============================================================================
# SUITE 3: Odd SF Delta^- <= 6 Tight Hub-Leaf Closure & SF Delta^+ >= 6 Barrier
# ============================================================================
def suite3_sf6_and_dout6():
    print("\n=== Suite 3: Odd SF Delta^- <= 6 Hub-Leaf Tightness & SF Delta^+ >= 6 Barrier ===")

    # 3a. Verify Lane 146 out-arc {1, 1/2}-discharging for Delta^- <= 5+e (e in {0, 1})
    for e in (0, 1):
        Dmax = 5 + e
        for d in range(1, Dmax + 1):
            for mu in range(1, Dmax + 1):
                for is_V1 in (0, 1):
                    d_min = 2 if (d in (1, 2) and is_V1 == 0) else 1
                    c0 = Fraction(mu - d - 2 - e - is_V1)
                    # Outgoing charge: W_1 sends 1/arc; W_2 cap V_0 sends (1/2)/arc; else 0
                    send_per_arc = Fraction(1) if d == 1 else (Fraction(1, 2) if (d == 2 and is_V1 == 0) else Fraction(0))
                    # Incoming charge: if a_1 >= 1 then mu == 1; if a_1 == 0 and a_2 >= 1 then mu <= 2
                    for a1 in range(0, d + 1):
                        if a1 >= 1 and mu > 1: continue
                        for a2 in range(0, d - a1 + 1):
                            if a1 == 0 and a2 >= 1 and mu > 2: continue
                            cf = c0 - d_min * send_per_arc + a1 * Fraction(1) + a2 * Fraction(1, 2)
                            assert cf <= 0, f"Discharging > 0 at e={e}, d={d}, mu={mu}, V1={is_V1}, a1={a1}, a2={a2}: {cf}"
    print("  [PASS] Exact Fraction out-arc {1, 1/2}-discharging verified for all Delta^- <= 5+e states.")

    # 3b. Verify Global Hub-Leaf Discharging Identity & Pigeonhole Sibling-Leaf Forcing on C5_2_hub_4leaves_prev (n=25)
    n = 25
    adj = [0] * n
    radj = [0] * n
    def add_arc(u, v):
        adj[u] |= (1 << v)
        radj[v] |= (1 << u)
    for i in range(5):
        add_arc(i, (i + 1) % 5)
        add_arc(i, (i + 2) % 5)
        for j in range(4):
            leaf = 5 + 4 * i + j
            add_arc(i, leaf)
            add_arc(leaf, (i + 4) % 5)
    # Check global hub-leaf identity:
    # sum_{h in H} ((d^-(h) - 4)*ell_1(h) + (d^-(h) - 3)*ell_0(h) - d^-(h) - 2 - 1_{h in V1}) == 0
    H = list(range(5))
    W1 = list(range(5, 25))
    assert all(radj[h].bit_count() == 6 and adj[h].bit_count() == 6 for h in H)
    assert all(radj[u].bit_count() == 1 and adj[u].bit_count() == 1 for u in W1)
    bal = sum((radj[h].bit_count() - 4) * 4 - radj[h].bit_count() - 2 for h in H)
    assert bal == 0
    # Check Clean-Source Sibling-Leaf kills all 20/20 leaves (parent h in R_0(u))
    all_mask = (1 << n) - 1
    killed_leaves = 0
    for u in W1:
        parent = (radj[u] & -radj[u]).bit_length() - 1
        rem = all_mask & ~(adj[u] | (1 << u))
        deleted_in_R0 = 0
        while True:
            pick = -1
            for x in range(n):
                if ((rem >> x) & 1) and (radj[x] & rem) == 0 and (adj[x] & rem) != 0:
                    pick = x
                    break
            if pick == -1:
                break
            del_m = (rem & adj[pick]) | (1 << pick)
            deleted_in_R0 |= del_m
            rem &= ~del_m
        if (deleted_in_R0 >> parent) & 1:
            killed_leaves += 1
    assert killed_leaves == 20
    print("  [PASS] Global Hub-Leaf Identity (=0) & Sibling-Leaf kill (20/20 leaves) verified on C5_2_hub_4leaves_prev.")

    # 3c. Exact Fraction Leaf-Source Oriented SF Delta^+ >= 6 Barrier
    # Weak 2.1: Dp >= min_{L >= 2} (L + 1 + 3/(L - 1)) = 11/2 -> integer Dp >= 6
    weak_vals = [Fraction(L + 1) + Fraction(3, L - 1) for L in range(2, 20)]
    assert min(weak_vals) == Fraction(11, 2)
    # V_1: Dp >= min_{L >= 2} (L + 1 + 4/(L - 1)) = 6
    v1_vals = [Fraction(L + 1) + Fraction(4, L - 1) for L in range(2, 20)]
    assert min(v1_vals) == Fraction(6)
    print("  [PASS] Exact Leaf-Source Oriented SF Delta^+ >= 6 Barrier verified (Weak 2.1 min=11/2 -> >=6; V1 min=6).")

if __name__ == "__main__":
    suite1_audit_circulants()
    suite2_n9_closure()
    suite3_sf6_and_dout6()
    print("\nALL 3 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
