import random
from fractions import Fraction
from math import gcd
from explore_t1_t2 import solve_lp_exact
from explore_b3 import get_kings_and_qks, check_jss

# 1. Check if (1)-(3) is EVER feasible for K2+K1 when c=0 is adjacent to ALL of X!
def test_123_c_adj_X(n, trials=300, seed=77):
    rng = random.Random(seed)
    feas = 0
    for t in range(trials):
        und = [[True]*n for _ in range(n)]
        for i in range(n): und[i][i] = False
        und[0][1] = und[1][0] = False
        und[0][2] = und[2][0] = False
        # randomly drop some edges NOT incident to 0 and not (1,2)
        for i in range(1, n):
            for j in range(i+1, n):
                if (i, j) == (1, 2): continue
                if rng.random() < 0.3:
                    und[i][j] = und[j][i] = False
        # repair alpha<=2
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]: continue
                for k in range(j+1, n):
                    if not und[i][k] and not und[j][k]:
                        cands = [e for e in [(i,j),(i,k),(j,k)] if e not in [(0,1),(0,2)]]
                        a, b = rng.choice(cands)
                        und[a][b] = und[b][a] = True
        adj = [0]*n
        adj[1] |= (1 << 2)
        for i in range(n):
            for j in range(i+1, n):
                if (i,j) == (1,2) or not und[i][j]: continue
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        # Solve LP for (1)-(3)
        c = [0]*n + [1]
        A_ub = [[1]*n + [0], [-1]*n + [0]]
        b_ub = [1, -1]
        for v in range(n):
            row = [Fraction(0)]*n + [Fraction(1)]
            cov = (1 << v) | adj[v]
            for j in range(n):
                if (cov >> j) & 1: row[j] += 1
            for j in range(n):
                if j == v or und[v][j]: continue
                if v >= 3 or j >= 3:
                    row[j] += Fraction(1, 2)
            A_ub.append(row); b_ub.append(Fraction(1, 2))
        st, val, x = solve_lp_exact(c, A_ub, b_ub)
        if st == 'optimal' and val > 0:
            feas += 1
            if feas <= 2:
                print(f"  (1)-(3) c-adj-X FEASIBLE! n={n} eps={val} w={x[:n]} adj={adj}")
    print(f"(1)-(3) with c adj to ALL X (n={n}): {feas}/{trials} feasible")

for n in [4, 5, 6, 7]:
    test_123_c_adj_X(n, 250, 50+n)

# 2. Find exact |B_P|=4, nP=9 (12/25) obstruction where EVERY b in B_P has an in-neighbor in K_P!
def eval_restricted_bp_lp_exact(b_cnt, nP, adj):
    # Must have every b < b_cnt with at least one in-neighbor in K_P = {b_cnt..nP-1}
    for b in range(b_cnt):
        if not any((adj[x] >> b) & 1 for x in range(b_cnt, nP)):
            return Fraction(1)
    qks = [(i,) for i in range(nP)]
    hits_vstar = [i < b_cnt for i in range(nP)]
    k = len(qks)
    c = [0]*k + [1]
    A_ub = [[1]*k + [0], [1 if h else 0 for h in hits_vstar] + [1]]
    b_ub = [1, 1]
    for v in range(nP):
        row = [0]*k + [1]
        for idx, Q in enumerate(qks):
            cov = (1 << Q[0]) | adj[Q[0]]
            if (cov >> v) & 1: row[idx] = -1
        A_ub.append(row); b_ub.append(0)
    st, val, sol = solve_lp_exact(c, A_ub, b_ub)
    return val

def search_bp4_real():
    rng = random.Random(2026)
    b_cnt, nP = 4, 9
    best_t = Fraction(1)
    best_adj = None
    for restart in range(40):
        adj = [0]*nP
        for i in range(nP):
            for j in range(i+1, nP):
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        # ensure every b has an in-neighbor in K_P
        for b in range(b_cnt):
            x = rng.randrange(b_cnt, nP)
            adj[b] &= ~(1 << x); adj[x] |= (1 << b)
        cur_t = eval_restricted_bp_lp_exact(b_cnt, nP, adj)
        for step in range(250):
            u = rng.randrange(nP)
            v = rng.randrange(nP)
            if u == v: continue
            if u > v: u, v = v, u
            old_u, old_v = adj[u], adj[v]
            if (adj[u] >> v) & 1:
                adj[u] ^= (1 << v); adj[v] |= (1 << u)
            else:
                adj[v] ^= (1 << u); adj[u] |= (1 << v)
            nxt_t = eval_restricted_bp_lp_exact(b_cnt, nP, adj)
            if nxt_t <= cur_t or rng.random() < 0.05:
                cur_t = nxt_t
                if cur_t < best_t:
                    best_t = cur_t
                    best_adj = adj[:]
                    print(f"  bp4 search restart={restart} step={step}: t={best_t}")
                    if best_t < Fraction(1, 2):
                        return best_t, best_adj
            else:
                adj[u], adj[v] = old_u, old_v
    return best_t, best_adj

best_t, best_adj = search_bp4_real()
print(f"Strict |B_P|=4 (N^-(b) cap K_P != empty), nP=9: t = {best_t}, adj = {best_adj}")

if best_t < Fraction(1, 2):
    nP, b_cnt = 9, 4
    c = [0]*(nP + 1) + [1]
    A_ub = [[1]*(nP + 1) + [0], [-1]*(nP + 1) + [0]]
    b_ub = [1, -1]
    for i in range(nP):
        row = [Fraction(-1, 2)]*nP + [Fraction(1, 2)] + [Fraction(1)]
        cov = (1 << i) | best_adj[i]
        for v in range(nP):
            if (cov >> v) & 1: row[v] += 1
        if i < b_cnt: row[nP] -= 1
        A_ub.append(row); b_ub.append(0)
    st, eps, sol = solve_lp_exact(c, A_ub, b_ub)
    w, m = sol[:nP], sol[nP]
    den = 1
    for val in w + [m]: den = den * val.denominator // gcd(den, val.denominator)
    wi = [int(v * den) for v in w]
    mi = int(m * den)
    print(f"Dual weights: w_P = {wi}, w(v*) = {mi}, sum_P={sum(wi)}, eps={eps}")

    # NOW embed into a REAL source-free alpha<=2 digraph D WITHOUT any extra king covering all of B_P!
    # Wait: how CAN v* be a king AND every b in B_P be a non-king (failing to 2-reach v*)?!
    # Since b in B_P is adjacent to EVERY x in K_P:
    # For b to NOT 2-reach v*: NO x in N^+(b) cap K_P can have x -> v*!
    # Check if there is a vertex x in K_P that beats ALL b in B_P:
    common_in = [x for x in range(b_cnt, nP) if all((best_adj[x] >> b) & 1 for b in range(b_cnt))]
    print(f"  Common in-neighbors in K_P to all B_P: {common_in}")
    for b in range(b_cnt):
        in_k = [x for x in range(b_cnt, nP) if (best_adj[x] >> b) & 1]
        print(f"  b={b}: N^-(b) cap K_P = {in_k}")
