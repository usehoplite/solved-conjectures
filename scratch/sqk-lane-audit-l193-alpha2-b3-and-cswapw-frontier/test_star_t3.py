import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact

def test_star_transitive(k_y, n, trials=500, seed=555):
    rng = random.Random(seed)
    forb = {(0, i) for i in range(1, 1 + k_y)}
    min_t = Fraction(1)
    fails = 0
    for t in range(trials):
        und = [[False]*n for _ in range(n)]
        for i in range(1, 1 + k_y):
            for j in range(i+1, 1 + k_y):
                und[i][j] = und[j][i] = True
        for i in range(n):
            for j in range(i+1, n):
                if (i, j) in forb or (1 <= i < j <= k_y): continue
                if rng.random() < 0.70:
                    und[i][j] = und[j][i] = True
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]: continue
                for k in range(j+1, n):
                    if not und[i][k] and not und[j][k]:
                        cands = [e for e in [(i,j),(i,k),(j,k)] if e not in forb]
                        a, b = rng.choice(cands)
                        und[a][b] = und[b][a] = True
        adj = [0]*n
        # Transitive tournament on Y = {1..k_y}: i -> j for i < j
        for i in range(1, 1 + k_y):
            for j in range(i+1, 1 + k_y):
                adj[i] |= (1 << j)
        for i in range(n):
            for j in range(i+1, n):
                if (1 <= i < j <= k_y) or not und[i][j]: continue
                # adversarial bias: X -> 1, 2..k_y -> X
                p_ij = 0.5
                if i == 1 and j > k_y: p_ij = 0.1
                if 2 <= i <= k_y and j > k_y: p_ij = 0.9
                if rng.random() < p_ij: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        iss = []
        for i in range(n):
            iss.append((i,))
            for j in range(i+1, n):
                if not und[i][j] and (i, j) not in forb:
                    iss.append((i, j))
        k = len(iss)
        c = [0]*k + [1]
        A_ub = [[1]*k + [0]]
        b_ub = [1]
        for v in range(n):
            row = [0]*k + [1]
            for idx, I in enumerate(iss):
                cov = 0
                for u in I: cov |= (1 << u) | adj[u]
                if (cov >> v) & 1: row[idx] = -1
            A_ub.append(row); b_ub.append(0)
        st, val, _ = solve_lp_exact(c, A_ub, b_ub)
        if val < min_t: min_t = val
        if val < Fraction(1, 2):
            fails += 1
            if fails <= 2:
                print(f"  TRANSITIVE STAR FAIL k_y={k_y} n={n} t={val} adj={adj}")
    print(f"Transitive Star |Y|={k_y}, n={n}: fails={fails}/{trials}, min_t={min_t}")

test_star_transitive(2, 5, 400, 11)
test_star_transitive(2, 6, 400, 12)
test_star_transitive(3, 5, 400, 13)
test_star_transitive(3, 6, 400, 14)
