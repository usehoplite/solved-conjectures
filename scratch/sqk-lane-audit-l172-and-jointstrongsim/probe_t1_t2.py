import itertools
import random
from fractions import Fraction

# ============================================================================
# PART 1: EXACT POSET AUDIT FOR LANE 172 (Lemmas B2, B3, B4, B5)
# ============================================================================

def build_poset(d, r, forbid_u_only=True):
    """
    Build poset P(d, r) of pairs (A, B) where:
      A subset W = {0..d-1}, A nonempty
      B subset {u} u (W \ A) u R, B nonempty
      if forbid_u_only: B != {u}
    Order: (A1, B1) <= (A2, B2) iff A1 subseteq A2 and B1 supseteq B2.
    (Because Dominated-Twin forbids s1 != s2 with N^-(s1) supseteq N^-(s2) and N^+(s1) subseteq N^+(s2),
     i.e., (A2, B2) <= (A1, B1). So valid S_u must be an ANTICHAIN in this poset!)
    Elements represented as (A_frozenset, B_frozenset) where W = 0..d-1, u = -1, R = d..d+r-1.
    """
    W = list(range(d))
    R = list(range(d, d + r))
    u = -1
    elems = []
    for a_mask in range(1, 1 << d):
        A = frozenset(i for i in W if (a_mask >> i) & 1)
        avail_B = [u] + [i for i in W if i not in A] + R
        m = len(avail_B)
        for b_mask in range(1, 1 << m):
            B = frozenset(avail_B[j] for j in range(m) if (b_mask >> j) & 1)
            if forbid_u_only and B == frozenset([u]):
                continue
            elems.append((A, B))
    return elems

def max_antichain_info(elems, target_size=None, max_u=None):
    """
    Compute exact maximum antichain size using Bron-Kerbosch / branch-and-bound on comparability graph.
    If max_u is given, restrict antichains to having at most max_u elements with u (-1) in B.
    """
    n = len(elems)
    # Build incomparability adjacency bitmasks
    incomp = [0] * n
    has_u = [(-1 in elems[i][1]) for i in range(n)]
    for i in range(n):
        Ai, Bi = elems[i]
        for j in range(i + 1, n):
            Aj, Bj = elems[j]
            le = Ai.issubset(Aj) and Bj.issubset(Bi)
            ge = Aj.issubset(Ai) and Bi.issubset(Bj)
            if not le and not ge:
                incomp[i] |= (1 << j)
                incomp[j] |= (1 << i)

    best = 0
    found_target = []

    def dfs(cand_mask, cur, u_cnt):
        nonlocal best
        c_size = len(cur)
        rem = cand_mask.bit_count()
        if target_size is None:
            if c_size + rem <= best:
                return
        else:
            if c_size + rem < target_size:
                return
        if c_size > best:
            best = c_size
        if target_size is not None and c_size == target_size:
            found_target.append(list(cur))
            return
        while cand_mask:
            lsb = cand_mask & -cand_mask
            v = lsb.bit_length() - 1
            cand_mask ^= lsb
            nu = u_cnt + (1 if has_u[v] else 0)
            if max_u is not None and nu > max_u:
                continue
            cur.append(v)
            dfs(cand_mask & incomp[v], cur, nu)
            cur.pop()

    dfs((1 << n) - 1, [], 0)
    return best, found_target

print("=== PART 1: POSET AUDIT ===")
for (d, r, forb) in [(1,0,False),(1,1,False),(1,2,False),(1,3,False),
                     (2,0,False),(2,0,True),(2,1,True),(3,0,True)]:
    elems = build_poset(d, r, forbid_u_only=forb)
    req = d + r + 3
    mac, _ = max_antichain_info(elems)
    print(f"d={d}, r={r}, forb_u={forb}: |P|={len(elems)}, req={req}, max_AC={mac}")

# Check B4: P_{!={u}}(2, 1)
p21 = build_poset(2, 1, True)
_, acs_21 = max_antichain_info(p21, target_size=6)
print(f"P_!={{u}}(2,1): |P|={len(p21)}, #size-6 ACs={len(acs_21)}")
for ac in acs_21:
    u_cnt = sum(1 for i in ac if -1 in p21[i][1])
    print("  AC:", [(sorted(p21[i][0]), sorted(p21[i][1])) for i in ac], "u_cnt=", u_cnt)
_, acs_21_u3 = max_antichain_info(p21, target_size=6, max_u=3)
print(f"  P_!={{u}}(2,1) with max_u<=3: #size-6 ACs={len(acs_21_u3)}")

# Check B5: P_{!={u}}(3, 0)
p30 = build_poset(3, 0, True)
_, acs_30_u1 = max_antichain_info(p30, target_size=6, max_u=1)
_, acs_30_u0 = max_antichain_info(p30, target_size=6, max_u=0)
print(f"P_!={{u}}(3,0): |P|={len(p30)}, #size-6 ACs (max_u<=1)={len(acs_30_u1)}, (max_u==0)={len(acs_30_u0)}")
for ac in acs_30_u0:
    print("  Unique AC (max_u=0):", [(sorted(p30[i][0]), sorted(p30[i][1])) for i in ac])

# ============================================================================
# PART 2: EXACT RATIONAL SIMPLEX FOR JointStrongSim & JointSim
# ============================================================================

def all_qks(n, adj):
    """Find all independent quasi-kernels of digraph (n, adj) where adj[u] is bitmask of N^+(u)."""
    full = (1 << n) - 1
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                undir[u] |= (1 << v)
                undir[v] |= (1 << u)
    qks = []
    def dfs(v, mask, forbid, cov1):
        if v == n:
            if mask == 0:
                return
            # Compute 2-reach
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                m ^= lsb
                cov2 |= adj[w]
            if cov2 == full:
                qks.append((mask, cov1))
            return
        # Option 1: skip v
        dfs(v + 1, mask, forbid, cov1)
        # Option 2: include v if not forbidden
        if not ((forbid >> v) & 1):
            dfs(v + 1, mask | (1 << v), forbid | undir[v] | (1 << v), cov1 | (1 << v) | adj[v])
    dfs(0, 0, 0, 0)
    return qks

def exact_simplex_feasibility(A_rows, b_rhs):
    """
    Exact Fraction two-phase simplex for:
      Find x >= 0 such that A x <= b_rhs, sum(x_j) == 1 (last row handled explicitly).
    Actually, let's solve the standard feasibility problem:
      Find x >= 0 (len m) such that:
        sum_{j=0}^{m-1} x_j = 1
        sum_{j=0}^{m-1} C[i][j] x_j >= 0   for i = 0..k-1
    We want to MAXIMIZE t such that:
        sum_j x_j = 1, x_j >= 0,
        sum_j C[i][j] x_j - t >= 0  for all i.
    Wait: even simpler, test if t* >= 0!
    Convert to standard LP with equality constraints:
      Variables: x_0..x_{m-1} >= 0, slacks s_0..s_{k-1} >= 0, and shift t = t_pos - t_neg (or t_min = -1 + tau, tau >= 0!).
      Since C[i][j] >= -1/2 always, t = -1 + tau with tau >= 0 is ALWAYS feasible with tau = 0!
      WAIT A SECOND! That avoids Phase 1 completely!!
      Check: if C[i][j] >= -1 for all i, j, then for ANY x in Delta_m, sum_j C[i][j] x_j >= -1!
      So putting t = -1 + tau (tau >= 0):
        sum_j x_j = 1
        sum_j C[i][j] x_j - tau - s_i = -1   (i.e. tau + s_i - sum_j C[i][j] x_j = 1)
      Wait: initial basic feasible solution: pick x_0 = 1, x_{j>0} = 0, tau = 0, s_i = 1 + C[i][0] >= 0!
      THAT'S A ZERO-PHASE-1 EXACT RATIONAL SIMPLEX!
      Maximize tau!
      - If max tau >= 1: feasible! Return ('FEASIBLE', x, tau - 1)
      - If max tau < 1: infeasible! The dual variables y_i >= 0 on the k constraints + y_eq on sum x_j = 1 satisfy:
          sum_i y_i = 1 (from reduced cost of tau = 0)
          sum_i y_i C[i][j] <= tau* - 1 < 0 for ALL j!!
        Wait: that IMMEDIATELY gives the exact rational Farkas dual certificate y_i >= 0!!
    """
    k = len(A_rows)
    m = len(A_rows[0])
    # Variables: 0..m-1 are x_j, m is tau, m+1..m+k are s_0..s_{k-1}
    # Constraints (k+1 equations):
    #   Row 0: sum_{j=0}^{m-1} x_j = 1
    #   Row 1+i: -sum_j C[i][j] x_j + tau + s_i = 1
    # Objective: maximize tau (so minimize -tau)
    # Initial basis: x_0 for Row 0, s_i for Row 1+i!
    # Eliminate x_0 from Row 1+i: Row 1+i += C[i][0] * Row 0
    #   => sum_{j=1}^{m-1} (C[i][0] - C[i][j]) x_j + tau + s_i = 1 + C[i][0]
    nv = m + 1 + k
    tab = [[Fraction(0)] * (nv + 1) for _ in range(k + 2)]
    # Row 0: sum x_j = 1
    for j in range(m):
        tab[0][j] = Fraction(1)
    tab[0][nv] = Fraction(1)
    basis = [0] + [m + 1 + i for i in range(k)]

    for i in range(k):
        c0 = A_rows[i][0]
        for j in range(1, m):
            tab[1 + i][j] = c0 - A_rows[i][j]
        tab[1 + i][m] = Fraction(1)  # tau
        tab[1 + i][m + 1 + i] = Fraction(1)  # s_i
        tab[1 + i][nv] = Fraction(1) + c0
        assert tab[1 + i][nv] >= 0

    # Objective row (row k+1): maximize tau => c_j = 0 except c_tau = +1
    # Tableau convention: z - c^T x = 0, so row k+1 has -1 at tau; enter col with most negative reduced cost (Bland's rule: first negative).
    tab[k + 1][m] = Fraction(-1)

    # Simplex iterations with Bland's rule
    while True:
        # Find entering variable (first col with negative reduced cost)
        enter = -1
        for j in range(nv):
            if tab[k + 1][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        # Ratio test (Bland's rule: smallest ratio, tie-break by smallest basis variable index)
        leave = -1
        best_ratio = None
        for i in range(k + 1):
            a_ie = tab[i][enter]
            if a_ie > 0:
                ratio = tab[i][nv] / a_ie
                if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    leave = i
                    best_ratio = ratio
        assert leave != -1, "Unbounded LP (impossible)"
        # Pivot on (leave, enter)
        piv = tab[leave][enter]
        row_l = tab[leave]
        for j in range(nv + 1):
            row_l[j] /= piv
        for i in range(k + 2):
            if i != leave and tab[i][enter] != 0:
                fac = tab[i][enter]
                row_i = tab[i]
                for j in range(nv + 1):
                    if row_l[j] != 0:
                        row_i[j] -= fac * row_l[j]
        basis[leave] = enter

    tau_opt = tab[k + 1][nv]
    x = [Fraction(0)] * m
    for i in range(k + 1):
        if basis[i] < m:
            x[basis[i]] = tab[i][nv]
    # Dual variables on rows 1..k are tab[k+1][m+1+i] >= 0!
    y = [tab[k + 1][m + 1 + i] for i in range(k)]
    return tau_opt - Fraction(1), x, y

def check_joint_strong_sim(n, adj):
    qks = all_qks(n, adj)
    m = len(qks)
    # 2n constraints:
    #   i = 0..n-1:  1/2 - 1_{v in Q} >= 0
    #   i = n..2n-1: 1_{v in N^+[Q]} - 1/2 >= 0
    C = []
    half = Fraction(1, 2)
    for v in range(n):
        C.append([half - (Fraction(1) if (qks[j][0] >> v) & 1 else Fraction(0)) for j in range(m)])
    for v in range(n):
        C.append([(Fraction(1) if (qks[j][1] >> v) & 1 else Fraction(0)) - half for j in range(m)])
    margin, mu, y = exact_simplex_feasibility(C, None)
    return margin, mu, y, qks

def make_circulant(n, jumps):
    adj = [0] * n
    for u in range(n):
        for s in jumps:
            adj[u] |= (1 << ((u + s) % n))
    return adj

def make_paley(p):
    qr = set((x * x) % p for x in range(1, p))
    return make_circulant(p, qr)

print("\n=== PART 2: EXACT JointStrongSim CHECKS ===")
tests = [
    ("C_3", 3, make_circulant(3, [1])),
    ("C_5", 5, make_circulant(5, [1])),
    ("P_7", 7, make_paley(7)),
    ("C_7(1,2)", 7, make_circulant(7, [1, 2])),
    ("C_11(1,2,4)", 11, make_circulant(11, [1, 2, 4])),
]
for name, n, adj in tests:
    margin, mu, y, qks = check_joint_strong_sim(n, adj)
    print(f"  {name}: n={n}, #QKs={len(qks)}, margin={margin} ({'PASS' if margin >= 0 else 'FAIL'})")

# Test random sink-free & general source-free digraphs n=5..9
rng = random.Random(42)
for n in [5, 6, 7, 8]:
    fails = 0
    min_m = Fraction(1)
    trials = 100 if n <= 7 else 40
    for _ in range(trials):
        # Generate random source-free oriented or general digraph
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    if not ((adj[v] >> u) & 1) or rng.random() < 0.2:
                        adj[u] |= (1 << v)
        # Ensure source-free
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                u = rng.choice([x for x in range(n) if x != v])
                adj[u] |= (1 << v)
        margin, _, _, _ = check_joint_strong_sim(n, adj)
        if margin < min_m:
            min_m = margin
        if margin < 0:
            fails += 1
    print(f"  Random n={n} ({trials} trials): fails={fails}, min_margin={min_m}")
