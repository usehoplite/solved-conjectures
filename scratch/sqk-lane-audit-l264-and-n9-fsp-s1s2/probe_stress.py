import random
from fractions import Fraction
from probe_Htilde import get_Htilde_qks, is_Htilde_valid_sc
from probe_targets import solve_wlqk_lp

def stress_M1():
    rng = random.Random(777)
    for n_B in [3, 4, 5, 6]:
        min_t = Fraction(1)
        fails = 0
        worst = None
        tested = 0
        for _ in range(500):
            n_H = 1 + n_B + 1
            B = list(range(1, 1 + n_B))
            m = 1 + n_B
            adj_H = [0] * n_H
            adj_H[m] |= 1
            for i in range(n_B):
                for j in range(i + 1, n_B):
                    if rng.random() < 0.5:
                        adj_H[B[i]] |= (1 << B[j])
                    else:
                        adj_H[B[j]] |= (1 << B[i])
            has_B_minus = False
            for b in B:
                r = rng.random()
                if r < 0.25:
                    adj_H[b] |= (1 << m)
                    has_B_minus = True
                elif r < 0.65:
                    adj_H[m] |= (1 << b)
            a_to_M = 0 if has_B_minus else (1 << m)
            qks = get_Htilde_qks(n_B, 1, adj_H, a_to_M)
            t_opt, w = solve_wlqk_lp(n_H + 1, qks)
            tested += 1
            if t_opt < min_t:
                min_t = t_opt
                worst = (adj_H, a_to_M, t_opt, w)
            if t_opt < Fraction(1, 2):
                fails += 1
        print(f"Adversarial |M-|=1 (a_to_M=0 if B-!=empty), |B|={n_B}: tested={tested}, min_t={min_t}, fails={fails}")
        if fails > 0:
            print("  WORST:", worst)

def stress_M2_M3():
    rng = random.Random(888)
    for (n_B, n_M) in [(3, 2), (4, 2), (5, 2), (3, 3), (4, 3)]:
        min_t = Fraction(1)
        fails = 0
        worst = None
        tested = 0
        n_H = 1 + n_B + n_M
        B = list(range(1, 1 + n_B))
        M = list(range(1 + n_B, n_H))
        for _ in range(1000):
            adj_H = [0] * n_H
            for m in M:
                adj_H[m] |= 1
            for i in range(n_B):
                for j in range(i + 1, n_B):
                    if rng.random() < 0.5:
                        adj_H[B[i]] |= (1 << B[j])
                    else:
                        adj_H[B[j]] |= (1 << B[i])
            g = [0] * n_H
            for b in B:
                g[0] |= (1 << b)
                g[b] |= 1
            pairs = []
            for u in range(1, n_H):
                for v in range(u + 1, n_H):
                    if u in B and v in B:
                        continue
                    pairs.append((u, v))
            rng.shuffle(pairs)
            for u, v in pairs:
                if (g[u] & g[v]) == 0 and rng.random() < 0.25:
                    g[u] |= (1 << v)
                    g[v] |= (1 << u)
                else:
                    if rng.random() < 0.5:
                        adj_H[u] |= (1 << v)
                    else:
                        adj_H[v] |= (1 << u)
            # Try sparse a_to_M
            a_to_M = 0
            for m in M:
                if rng.random() < 0.2:
                    a_to_M |= (1 << m)
            if not is_Htilde_valid_sc(n_B, n_M, adj_H, a_to_M, min_indeg=2):
                continue
            qks = get_Htilde_qks(n_B, n_M, adj_H, a_to_M)
            t_opt, w = solve_wlqk_lp(n_H + 1, qks)
            tested += 1
            if t_opt < min_t:
                min_t = t_opt
                worst = (adj_H, a_to_M, t_opt, w)
            if t_opt < Fraction(1, 2):
                fails += 1
        print(f"Adversarial (|B|={n_B}, |M-|={n_M}, d->=2): tested={tested}, min_t={min_t}, fails={fails}")
        if fails > 0:
            adj_H, a_to_M, t_opt, w = worst
            print(f"  WORST: t={t_opt}, a_to_M={bin(a_to_M)}, adj_H={adj_H}, w={[str(x) for x in w]}")

stress_M1()
stress_M2_M3()
