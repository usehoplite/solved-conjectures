import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact

# Part 1: Stress-test Abstract Forbidden-Star |Y|=2: c=0, Y={1,2} with 1->2, F={(0,1),(0,2)}
# Bias arcs: 0->X? No, to make 0 and 1 weak, give X arcs into 1 and 0, or make 0,1,2 weak!
def stress_test_k2k1_abstract(n, trials=1000, seed=777):
    rng = random.Random(seed)
    min_t = Fraction(1)
    fails = 0
    for t in range(trials):
        und = [[False]*n for _ in range(n)]
        und[1][2] = und[2][1] = True
        for i in range(n):
            for j in range(i+1, n):
                if (i, j) in [(0, 1), (0, 2), (1, 2)]: continue
                if rng.random() < 0.70:
                    und[i][j] = und[j][i] = True
        # repair alpha<=2 without adding (0,1) or (0,2)
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]: continue
                for k in range(j+1, n):
                    if not und[i][k] and not und[j][k]:
                        cands = [e for e in [(i,j),(i,k),(j,k)] if e not in [(0,1),(0,2)]]
                        a, b = rng.choice(cands)
                        und[a][b] = und[b][a] = True
        adj = [0]*n
        adj[1] |= (1 << 2) # 1->2 one-way
        for i in range(n):
            for j in range(i+1, n):
                if (i, j) == (1, 2) or not und[i][j]: continue
                # try biased orientations too
                p_ij = 0.5
                if i == 1 and j >= 3: p_ij = 0.2 # make y1 lose to X
                if i == 2 and j >= 3: p_ij = 0.8 # make y2 beat X
                if rng.random() < p_ij: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        iss = []
        for i in range(n):
            iss.append((i,))
            for j in range(i+1, n):
                if not und[i][j] and (i, j) not in [(0, 1), (0, 2)]:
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
            if fails <= 3:
                print(f"  K2+K1 ABSTRACT FAIL! n={n} t={val} adj={adj}")
    print(f"K2+K1 abstract n={n}: fails={fails}/{trials}, min_t={min_t}")

for n in [4, 5, 6]:
    stress_test_k2k1_abstract(n, trials=500, seed=100+n)

# Also test |Y|=3 (c=0, Y={1,2,3} semicomplete, F={(0,1),(0,2),(0,3)})
def stress_test_star3(n=5, trials=400, seed=333):
    rng = random.Random(seed)
    min_t = Fraction(1)
    fails = 0
    forb = {(0,1),(0,2),(0,3)}
    for t in range(trials):
        und = [[False]*n for _ in range(n)]
        for i in range(1, 4):
            for j in range(i+1, 4):
                und[i][j] = und[j][i] = True
        for i in range(n):
            for j in range(i+1, n):
                if (i, j) in forb or (1 <= i < j <= 3): continue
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
        # make Y={1,2,3} a C_3! 1->2->3->1
        adj[1] |= (1<<2); adj[2] |= (1<<3); adj[3] |= (1<<1)
        for i in range(n):
            for j in range(i+1, n):
                if (1 <= i < j <= 3) or not und[i][j]: continue
                if rng.random() < 0.5: adj[i] |= (1 << j)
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
                print(f"  STAR3 ABSTRACT FAIL! n={n} t={val} adj={adj}")
    print(f"Star |Y|=3 (C3) abstract n={n}: fails={fails}/{trials}, min_t={min_t}")

stress_test_star3(4, 200)
stress_test_star3(5, 300)
