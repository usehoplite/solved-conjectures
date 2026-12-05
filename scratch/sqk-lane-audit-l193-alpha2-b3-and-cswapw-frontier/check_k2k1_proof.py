import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact

# Test if inequalities (1), (2), (3) ALONE are infeasible for K2+K1 (c=0, Y={1,2}, 1->2):
# (1) for x >= 3: w(N^+[x]) + 1/2 w(V \ N[x]) < 1/2 w(V)
# (2) for c = 0:  w(N^+[0]) + 1/2 w(X \ N[0]) < 1/2 w(V)
# (3) for y in {1,2}: w(N^+[y]) + 1/2 w(X \ N[y]) < 1/2 w(V)
def test_123_infeasible(n=5, trials=300, seed=42):
    rng = random.Random(seed)
    feas = 0
    for t in range(trials):
        und = [[False]*n for _ in range(n)]
        und[1][2] = und[2][1] = True
        for i in range(n):
            for j in range(i+1, n):
                if (i,j) in [(0,1),(0,2),(1,2)]: continue
                if rng.random() < 0.70:
                    und[i][j] = und[j][i] = True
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
        # Solve LP: w >= 0, sum w = 1, max eps s.t. (1),(2),(3) <= 1/2 - eps
        c = [0]*n + [1]
        A_ub = [[1]*n + [0], [-1]*n + [0]]
        b_ub = [1, -1]
        for v in range(n):
            row = [Fraction(0)]*n + [Fraction(1)]
            cov = (1 << v) | adj[v]
            for j in range(n):
                if (cov >> j) & 1: row[j] += 1
            # add 1/2 for non-neighbors
            for j in range(n):
                if j == v or und[v][j]: continue
                if v >= 3:
                    row[j] += Fraction(1, 2)
                else:
                    if j >= 3:
                        row[j] += Fraction(1, 2)
            A_ub.append(row); b_ub.append(Fraction(1, 2))
        st, val, x = solve_lp_exact(c, A_ub, b_ub)
        if st == 'optimal' and val > 0:
            feas += 1
            if feas <= 2:
                print(f"  (1)-(3) FEASIBLE! n={n} eps={val} w={x[:n]} adj={adj}")
    print(f"(1)-(3) feasible count (n={n}): {feas}/{trials}")

test_123_infeasible(4, 200, 1)
test_123_infeasible(5, 300, 2)
test_123_infeasible(6, 300, 3)
