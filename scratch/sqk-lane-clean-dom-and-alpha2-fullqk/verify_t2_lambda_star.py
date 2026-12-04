from fractions import Fraction
import random

def check_lambda_star(n, adj, non_adj, w):
    # w: list of Fraction >= 0, sum > 0
    W = sum(w)
    assert W > 0
    B = []
    for u in range(n):
        r = {u} | adj[u]
        for x in adj[u]:
            r |= adj[x]
        B.append(set(range(n)) - r)
    Sok = [u for u in range(n) if not B[u]]
    T = [u for u in range(n) if B[u]]
    M_QK = {u: [m for m in non_adj[u] if not (B[u] & B[m])] for u in T}

    # Check (H1): every non-edge {x, y} has B[x] cap B[y] = empty
    for x in range(n):
        for y in non_adj[x]:
            if y > x:
                assert not (B[x] & B[y]), f"H1 failed on ({x},{y})"
    # Check (H2): every u in T has M_QK[u] != empty
    for u in T:
        assert len(M_QK[u]) > 0, f"H2 failed on u={u}"

    # Build lambda*(w)
    lam = {} # frozenset(Q) -> Fraction weight
    for v in range(n):
        if w[v] == 0:
            continue
        Mv = sum(w[u] for u in non_adj[v])
        if Mv == 0:
            if not B[v]:
                Q = frozenset([v])
            else:
                Q = frozenset([v, M_QK[v][0]])
            lam[Q] = lam.get(Q, Fraction(0)) + w[v]
        else:
            for u in non_adj[v]:
                if w[u] > 0:
                    Q = frozenset([v, u])
                    lam[Q] = lam.get(Q, Fraction(0)) + (w[v] * w[u]) / Mv

    total_lam = sum(lam.values())
    assert total_lam == W, f"total_lam={total_lam} != W={W}"

    # Verify every Q in lam is a valid QK and compute exact expected coverage
    exp_cov = Fraction(0)
    best_cov = Fraction(0)
    for Q, wt in lam.items():
        # check independent
        ql = list(Q)
        if len(ql) == 2:
            assert ql[1] in non_adj[ql[0]], "Q not independent"
        # check QK
        r2 = set(Q)
        for q in Q:
            r2 |= adj[q]
            for x in adj[q]:
                r2 |= adj[x]
        assert len(r2) == n, f"Q={Q} not a QK!"
        cov_set = set(Q)
        for q in Q:
            cov_set |= adj[q]
        cov = sum(w[v] for v in cov_set)
        exp_cov += wt * cov
        if cov > best_cov:
            best_cov = cov

    exp_ratio = exp_cov / (W * W)
    lb = Fraction(1, 2) + sum(x * x for x in w) / (2 * W * W)
    assert exp_ratio >= lb, f"exp_ratio={exp_ratio} < lb={lb}"
    return exp_ratio, lb, best_cov / W

rng = random.Random(20261204)
tested = 0
min_gap = Fraction(10)
for trial in range(500):
    n = rng.choice([6, 8, 10, 14, 18])
    max_deg = rng.choice([3, 0]) # both Delta<=3 and unbounded!
    non_adj = [set() for _ in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if (max_deg == 0 or (len(non_adj[u]) < max_deg and len(non_adj[v]) < max_deg)) and not (non_adj[u] & non_adj[v]):
            if rng.random() < 0.7:
                non_adj[u].add(v); non_adj[v].add(u)
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if j in non_adj[i]: continue
            r = rng.randrange(10)
            if r < 4: adj[i].add(j)
            elif r < 8: adj[j].add(i)
            else: adj[i].add(j); adj[j].add(i) # include digons!
    # Check H1 and H2
    B = []
    for u in range(n):
        r = {u} | adj[u]
        for x in adj[u]: r |= adj[x]
        B.append(set(range(n)) - r)
    ok = True
    for x in range(n):
        for y in non_adj[x]:
            if y > x and (B[x] & B[y]): ok = False
    for u in range(n):
        if B[u] and not any(not (B[u] & B[m]) for m in non_adj[u]): ok = False
    if not ok:
        continue
    # Random non-negative integer weights (including zeros!)
    w = [Fraction(rng.choice([0, 0, 1, 2, 5, 13])) for _ in range(n)]
    if sum(w) == 0: w[0] = Fraction(1)
    exp_ratio, lb, best_ratio = check_lambda_star(n, adj, non_adj, w)
    min_gap = min(min_gap, exp_ratio - lb)
    tested += 1

print(f"VERIFIED {tested} exact Fraction instances (both Delta<=3 and unbounded, with digons & zero weights): min(exp_ratio - lb) = {float(min_gap):.6f} >= 0! ALL PASS!")
