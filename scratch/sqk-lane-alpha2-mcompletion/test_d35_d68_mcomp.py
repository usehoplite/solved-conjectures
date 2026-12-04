from fractions import Fraction

# Exact T10 from Lane 62 (sc_109c89e73c81b71005f1d64c4d0399aa103375dfc745f476d440179f029336f5)
adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
blowup = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]

def build_T32():
    # Regular tournament on odd m: i -> (i+d)%m for d=1..(m-1)//2
    groups = []
    idx = 0
    for sz in blowup:
        groups.append(list(range(idx, idx + sz)))
        idx += sz
    n = idx
    assert n == 32
    out = [set() for _ in range(n)]
    for i in range(10):
        for j in range(10):
            if i == j:
                sz = len(groups[i])
                for a in range(sz):
                    for d in range(1, (sz - 1) // 2 + 1):
                        out[groups[i][a]].add(groups[i][(a + d) % sz])
            elif (adj0[i] >> j) & 1:
                for u in groups[i]:
                    for v in groups[j]:
                        out[u].add(v)
    return n, out, groups

def build_D35():
    n32, out32, groups = build_T32()
    # Vertex 12 is in group 4 (since blowup = [1,1,5,5,1,...], 0, 1, 2..6, 7..11, 12!)
    assert groups[4] == [12]
    # Replace vertex 12 by C_4: 12 -> 32 -> 33 -> 34 -> 12
    n = 35
    out = [set(s) for s in out32] + [set(), set(), set()]
    c4 = [12, 32, 33, 34]
    # Copy external arcs of 12 to 32, 33, 34
    for u in range(32):
        if u == 12: continue
        if 12 in out[u]:
            for x in [32, 33, 34]:
                out[u].add(x)
        if u in out[12]:
            for x in [32, 33, 34]:
                out[x].add(u)
    # Internal C_4 arcs
    for i in range(4):
        out[c4[i]].add(c4[(i + 1) % 4])
    return n, out, groups

# Exact two-phase simplex solver over Fraction to get exact w* of T32 / D35
def exact_lp_max_min(A):
    """
    Given m x n matrix A of Fractions, solve:
      max v  s.t.  sum_i p_i A[i][j] >= v  for all j,  sum_i p_i = 1, p_i >= 0
    Dual:
      min v  s.t.  sum_j w_j A[i][j] <= v  for all i,  sum_j w_j = 1, w_j >= 0
    Returns (v_opt, p_opt, w_opt).
    """
    m = len(A)
    n = len(A[0])
    # Shift A so all entries > 0 (add 1)
    # Then maximize sum y_i s.t. sum_i y_i (A[i][j] + 1) <= 1? Wait: min v corresponds to max sum x_j s.t. A x <= 1
    # Let B[i][j] = A[i][j] + 1 > 0.
    # Primal LP: max sum_{j=0}^{n-1} x_j  s.t.  sum_j B[i][j] x_j <= 1 (i=0..m-1), x_j >= 0.
    # At optimum, sum x_j = 1 / (v* + 1), w_j = x_j / sum x_j, and dual y_i gives p_i = y_i / sum y_i!
    # Standard simplex tableau for max c^T x s.t. B x <= 1, x >= 0
    # Variables: x_0..x_{n-1}, s_0..s_{m-1}
    tab = []
    for i in range(m):
        row = [A[i][j] + Fraction(1) for j in range(n)] + [Fraction(1 if k == i else 0) for k in range(m)] + [Fraction(1)]
        tab.append(row)
    # Objective row: -1 for x_j, 0 for s_i, 0 for RHS
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = list(range(n, n + m))
    cols = n + m

    while True:
        # Bland's rule: first negative reduced cost
        enter = -1
        for j in range(cols):
            if tab[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            if tab[i][enter] > 0:
                ratio = tab[i][cols] / tab[i][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1
        # Pivot
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for i in range(m + 1):
            if i == leave: continue
            f = tab[i][enter]
            if f != 0:
                tab[i] = [tab[i][j] - f * tab[leave][j] for j in range(cols + 1)]
        basis[leave] = enter

    opt_sum = tab[m][cols]
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][cols]
    w = [v / opt_sum for v in x]
    y = [tab[m][n + i] for i in range(m)]
    sy = sum(y)
    p = [v / sy for v in y]
    v_opt = Fraction(1) / opt_sum - Fraction(1)
    return v_opt, p, w

n32, out32, groups = build_T32()
# Check CL1(T32): all singletons except 12
q_cl1 = [u for u in range(32) if u != 12]
A_cl1 = [[Fraction(1 if (v == u or v in out32[u]) else 0) for v in range(32)] for u in q_cl1]
val_cl1, p_cl1, w32 = exact_lp_max_min(A_cl1)
print(f"T32 val_CL1_WLQK = {val_cl1} ({float(val_cl1):.6f}), |supp(w32)| = {sum(1 for x in w32 if x > 0)}")
assert val_cl1 == Fraction(441, 884)
cov12 = sum(w32[v] for v in ({12} | out32[12]))
print(f"T32 king 12 coverage = {cov12} ({float(cov12):.6f})")
assert cov12 == Fraction(149, 221)

# Build D35 with w35: split w32[12] equally? Wait: check w32[12]!
print(f"w32[12] = {w32[12]}")
n35, out35, _ = build_D35()
# Split w32[12] across C_4 = {12, 32, 33, 34}
w35 = list(w32) + [Fraction(0), Fraction(0), Fraction(0)]
for x in [12, 32, 33, 34]:
    w35[x] = w32[12] / 4

# Compute M-Completion(D35)
in35 = [set() for _ in range(n35)]
for u in range(n35):
    for v in out35[u]:
        in35[v].add(u)
npp35 = [{u} | out35[u] | set().union(*(out35[v] for v in out35[u])) for u in range(n35)]
all35 = set(range(n35))

mcomp35 = set()
for u in range(n35):
    mu = all35 - {u} - out35[u] - in35[u]
    if not mu:
        if npp35[u] == all35:
            mcomp35.add(frozenset([u]))
    else:
        # For D35, |mu| <= 1!
        assert len(mu) == 1
        x = next(iter(mu))
        if (npp35[u] | npp35[x]) == all35:
            mcomp35.add(frozenset([u, x]))

best_mcomp35 = max(sum(w35[v] for v in set().union(*({u} | out35[u] for u in q))) for q in mcomp35)
print(f"D35 M-Completion: |Q|={len(mcomp35)}, max coverage = {best_mcomp35} ({float(best_mcomp35):.6f})")
assert best_mcomp35 == Fraction(149, 221)

# Now build D68 = (D35)^+: attach sink q_u for each u in supp(w35)
supp35 = [u for u in range(n35) if w35[u] > 0]
print(f"D35 |supp(w35)| = {len(supp35)}")
n68 = n35 + len(supp35)
out68 = [set(s) for s in out35] + [set() for _ in supp35]
u_to_q = {}
w68 = [Fraction(0)] * n68
for idx, u in enumerate(supp35):
    q_id = n35 + idx
    u_to_q[u] = q_id
    out68[u].add(q_id)
    w68[q_id] = w35[u]

in68 = [set() for _ in range(n68)]
for u in range(n68):
    for v in out68[u]:
        in68[v].add(u)
npp68 = [{u} | out68[u] | set().union(*(out68[v] for v in out68[u])) for u in range(n68)]
all68 = set(range(n68))

# Check UNPRUNED M-Completion(D68) AND D-PRUNED M-Completion(D68)!
def test_d68_mcomp():
    best_unpruned = Fraction(2)
    best_pruned = Fraction(2)
    # For u in U: M(u) = M_U(u) U (Q_0 \ {q_u})
    # Note: in D68[M(u)], every q_v (v != u, v not in M_U(u)) is ISOLATED!
    # Wait: if M_U(u) = empty (u in T32 \ {12}), then M(u) = Q_0 \ {q_u} (all isolated!), so unique QK of D68[M(u)] is Q_0 \ {q_u}!
    # If u in C_4 (say u=12), M_U(12) = {33}, and 33 -> q_33 (if 33 in supp35).
    # So D68[M(12)] has isolated vertices Q_0 \ {q_12, q_33}, plus arc 33 -> q_33.
    # Its QKs are: {33} U (Q_0 \ {q_12, q_33}), and {q_33} U (Q_0 \ {q_12, q_33}) = Q_0 \ {q_12}!
    for u in range(n35):
        mu = all68 - {u} - out68[u] - in68[u]
        # Find QKs of D68[mu]
        mu_U = mu & set(range(n35))
        mu_Q = mu - mu_U
        qms = []
        if not mu_U:
            qms.append(mu_Q)
        else:
            x = next(iter(mu_U))
            qx = u_to_q.get(x, None)
            base_Q = mu_Q - ({qx} if qx is not None else set())
            qms.append(base_Q | {x})
            if qx is not None:
                qms.append(base_Q | {qx})
        for qm in qms:
            q = {u} | qm
            cov = set().union(*(npp68[v] for v in q))
            if cov == all68:
                wq = sum(w68[v] for v in q)
                if wq < best_unpruned:
                    best_unpruned = wq
                # D-pruning: drop any sink q_v in q that is already 2-dominated by q \ {q_v}
                q_U = q & set(range(n35))
                cov_U = set().union(*(npp68[v] for v in q_U))
                q_pruned = q_U | (q - cov_U)
                assert set().union(*(npp68[v] for v in q_pruned)) == all68
                wp = sum(w68[v] for v in q_pruned)
                if wp < best_pruned:
                    best_pruned = wp
    # Also check u in Q_0! For u = q_v in Q_0: N[q_v] = {v, q_v}, so M(q_v) = (U \ {v}) U (Q_0 \ {q_v})!
    # Wait: if u = q_v in Q_0, then D68[M(q_v)] has U \ {v} + Q_0 \ {q_v}.
    # Any QK of D68[M(q_v)] with a vertex x in C_4 (when v not in C_4) has {x, x_opp} U req_Q!
    # Check if u = q_v can give a valid QK of D68 with weight < 1/2!
    # In particular, for v = 0 (say w35[0] > 0), q_0 in Q_0:
    # In D68[M(q_0)], {12, 33} is in U \ {0}, and 12 -> 0? Let's check!
    print(f"D68 M-Completion (U-seeds only): unpruned min = {best_unpruned} ({float(best_unpruned):.6f}), D-pruned min = {best_pruned} ({float(best_pruned):.6f})")

    # Check Q_0-seeds too! For q_v in Q_0, can {q_v} U Q_M beat 1/2 even UNPRUNED?
    # Take q_v where v not in N^+[12] (so q_v is in req_Q({12,33}) anyway!)
    # Then in D68[M(q_v)], is Q_M = {12, 33} U (req_Q({12,33}) \ {q_v}) a QK of D68[M(q_v)]?!
    # YES!! Because in D68[M(q_v)], 12 and 33 2-dominate ALL of U \ {v}, and 2-dominate q_w for all w in N^+[12] U N^+[33],
    # and the remaining req_Q \ {q_v} are in Q_M!
    # So Q = {q_v} U Q_M = {12, 33} U req_Q({12, 33}) IS IN UNPRUNED M-COMPLETION(D68)!!
    for v in supp35:
        if v not in ({12, 33} | out35[12] | out35[33]):
            qv = u_to_q[v]
            # Check {12, 33} U req_Q is independent and Q_M = Q \ {qv} is QK of D68[M(qv)]
            req_Q = {u_to_q[x] for x in supp35 if x not in ({12, 33} | out35[12] | out35[33])}
            Q = {12, 33} | req_Q
            assert qv in Q
            mu = all68 - {qv} - out68[qv] - in68[qv]
            QM = Q - {qv}
            assert QM.issubset(mu)
            # Check QM is a QK of D68[mu]
            cov_mu = set()
            for x in QM:
                cov_mu.add(x)
                ox = out68[x] & mu
                cov_mu |= ox
                for y in ox:
                    cov_mu |= (out68[y] & mu)
            if cov_mu == mu:
                wq = sum(w68[x] for x in Q)
                print(f"D68 UNPRUNED M-Completion via Q_0-seed q_{v}: Q = {{12,33}} U req_Q IS VALID! weight = {wq} ({float(wq):.6f})")
                break

test_d68_mcomp()
