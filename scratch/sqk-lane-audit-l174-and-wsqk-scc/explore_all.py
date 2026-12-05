from fractions import Fraction
import random, itertools

def exact_lp_strong_wcsc(n, adj):
    """
    Test StrongWCSC(H): exists mu in Delta(T(H)) s.t.
    Pr[v in T] <= 1/2 AND Pr[v in N^+[T]] >= 1/2 for all v in V(H).
    We test by adding 3-vertex gadget {x, y, m} to make H*, and solving StrongSim(H*)!
    Actually directly on T(H):
    Constraints: sum_j x_j = 1, x_j >= 0,
      sum_j I[v in T_j] x_j <= 1/2,
      sum_j I[v in N^+[T_j]] x_j >= 1/2.
    Let's check feasibility via exact Phase I simplex!
    """
    indeg = [0]*n
    adj_mask = [0]*n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
            adj_mask[u] |= (1 << v)
    B0_mask = 0
    for v in range(n):
        if indeg[v] == 0:
            B0_mask |= (1 << v)
    target_mask = ((1 << n) - 1) ^ B0_mask

    reach2 = [0]*n
    for u in range(n):
        r2 = (1 << u) | adj_mask[u]
        for v in adj[u]:
            r2 |= adj_mask[v]
        reach2[u] = r2

    valid_T = []
    nplus_T = []
    for mask in range(1 << n):
        ok = True
        r = 0
        np = 0
        for u in range(n):
            if (mask >> u) & 1:
                if adj_mask[u] & mask:
                    ok = False
                    break
                r |= reach2[u]
                np |= (1 << u) | adj_mask[u]
        if ok and (r & target_mask) == target_mask:
            valid_T.append(mask)
            nplus_T.append(np)

    # Note: for StrongWCSC, we MUST NOT drop non-minimal T, because adding vertices can increase N^+[T]!
    m = len(valid_T)
    if m == 0:
        return False

    # Maximize t s.t.
    #   sum_j x_j = 1, x_j >= 0
    #   sum_j I[v in T_j] x_j <= 1 - t   (we want t >= 1/2)
    #   sum_j I[v in N^+[T_j]] x_j >= t  (we want t >= 1/2)
    # Actually simpler: check feasibility of:
    #   sum_j x_j = 1
    #   sum_j (1 - 2*I[v in T_j]) x_j >= 0
    #   sum_j (2*I[v in N^+[T_j]] - 1) x_j >= 0
    # Equivalent to: maximize gamma s.t.
    #   sum_j x_j = 1, x_j >= 0,
    #   sum_j (1 - 2*I[v in T_j]) x_j >= gamma,
    #   sum_j (2*I[v in N^+[T_j]] - 1) x_j >= gamma.
    # Or by minimax, feasible iff for all u, v >= 0 with sum(u)+sum(v) = 1,
    #   max_j [ sum_i u_i (1 - 2 I[i in T_j]) + sum_i v_i (2 I[i in N^+[T_j]] - 1) ] >= 0
    # Rewrite as: sum_i (2 u_i I[i in T_j] + 2 v_i (1 - I[i in N^+[T_j]])) <= sum_i (u_i + v_i)
    # i.e. min_{j} sum_i (u_i I[i in T_j] + v_i (1 - I[i in N^+[T_j]])) <= 1/2 sum_i (u_i + v_i)!
    # Let A_{r, j} for r = 0..n-1 be I[r in T_j], and for r = n..2n-1 be I[r-n not in N^+[T_j]].
    # Then StrongWCSC holds iff: max sum_j z_j s.t. A z <= 1, z >= 0 has opt >= 2!!
    # Wait: check! Dual of (max 1^T z s.t. A z <= 1, z >= 0) is (min 1^T y s.t. A^T y >= 1, y >= 0),
    # which is >= 2 iff for all y >= 0, min_j (A^T y)_j <= (1/2) 1^T y!
    # Wait: what if some column j has A_{r, j} = 0 for all r? That would mean T_j = empty AND N^+[T_j] = V, impossible for n >= 1!
    rows = 2 * n
    # Tableau: rows constraints, m vars + rows slacks
    T = [[Fraction(0)] * (m + rows + 1) for _ in range(rows + 1)]
    for i in range(n):
        for j in range(m):
            if (valid_T[j] >> i) & 1:
                T[i][j] = Fraction(1)
            if not ((nplus_T[j] >> i) & 1):
                T[n + i][j] = Fraction(1)
        T[i][m + i] = Fraction(1)
        T[i][m + rows] = Fraction(1)
        T[n + i][m + n + i] = Fraction(1)
        T[n + i][m + rows] = Fraction(1)
    for j in range(m):
        T[rows][j] = Fraction(-1)

    basis = [m + r for r in range(rows)]
    while True:
        enter = -1
        for col in range(m + rows):
            if T[rows][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        leave = -1
        min_ratio = None
        for r in range(rows):
            if T[r][enter] > 0:
                ratio = T[r][m + rows] / T[r][enter]
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[r] < basis[leave]):
                    min_ratio = ratio
                    leave = r
        if leave == -1:
            return Fraction(0)
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(rows + 1):
            if r != leave and T[r][enter] != 0:
                f = T[r][enter]
                T[r] = [T[r][c] - f * T[leave][c] for c in range(m + rows + 1)]
        basis[leave] = enter

    opt = T[rows][m + rows]
    return Fraction(1, 1) / opt

# Test StrongWCSC on all n=2, n=3, all oriented n=4, and random n=4,5,6!
for n in [2, 3]:
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
    worst = Fraction(0)
    for bits in range(1 << len(arcs)):
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(arcs):
            if (bits >> idx) & 1:
                adj[u].append(v)
        t = exact_lp_strong_wcsc(n, adj)
        if t > worst: worst = t
    print(f"StrongWCSC n={n} exhaustive: worst t* = {worst}")

n = 4
pairs = [(u, v) for u in range(n) for v in range(u+1, n)]
worst = Fraction(0)
for choice in itertools.product([0, 1, 2], repeat=len(pairs)):
    adj = [[] for _ in range(n)]
    for (u, v), c in zip(pairs, choice):
        if c == 1: adj[u].append(v)
        elif c == 2: adj[v].append(u)
    t = exact_lp_strong_wcsc(n, adj)
    if t > worst: worst = t
print(f"StrongWCSC n=4 oriented (729): worst t* = {worst}")

rng = random.Random(123)
for n in [4, 5, 6]:
    worst = Fraction(0)
    trials = 200 if n <= 5 else 80
    for trial in range(trials):
        adj = [[] for _ in range(n)]
        p = rng.choice([0.2, 0.4, 0.6])
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u].append(v)
        t = exact_lp_strong_wcsc(n, adj)
        if t > worst: worst = t
    print(f"StrongWCSC n={n} random ({trials}): worst t* = {worst}")
