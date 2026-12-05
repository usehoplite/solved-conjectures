from fractions import Fraction
import random
from test_bhit_lp import is_alpha_le_2, is_sc, solve_bhit_lp

rng = random.Random(202605)
for req_his in [False, True]:
    print(f"=== CO-BIPARTITE & GENERAL SC alpha<=2: require_his={req_his} ===")
    for n in [5, 6, 7, 8]:
        worst = Fraction(1)
        worst_info = None
        tested = 0
        for trial in range(1200):
            if tested >= (150 if n <= 7 else 60): break
            out = [0]*n
            if trial % 2 == 0:
                # Co-bipartite
                na = n // 2
                for i in range(na):
                    for j in range(i+1, na):
                        r = rng.random()
                        if r < 0.45: out[i] |= (1 << j)
                        elif r < 0.9: out[j] |= (1 << i)
                        else: out[i] |= (1 << j); out[j] |= (1 << i)
                for i in range(na, n):
                    for j in range(i+1, n):
                        r = rng.random()
                        if r < 0.45: out[i] |= (1 << j)
                        elif r < 0.9: out[j] |= (1 << i)
                        else: out[i] |= (1 << j); out[j] |= (1 << i)
                p = rng.choice([0.15, 0.25, 0.4])
                for i in range(na):
                    for j in range(na, n):
                        r = rng.random()
                        if r < p/2: out[i] |= (1 << j)
                        elif r < p: out[j] |= (1 << i)
            else:
                # Random tournament minus edges
                for i in range(n):
                    for j in range(i+1, n):
                        r = rng.random()
                        if r < 0.45: out[i] |= (1 << j)
                        elif r < 0.9: out[j] |= (1 << i)
                        else: out[i] |= (1 << j); out[j] |= (1 << i)
                for _ in range(rng.randint(1, n*2)):
                    i, j = rng.sample(range(n), 2)
                    oi, oj = out[i], out[j]
                    out[i] &= ~(1<<j); out[j] &= ~(1<<i)
                    if not is_alpha_le_2(n, out):
                        out[i], out[j] = oi, oj
            if not is_sc(n, out): continue
            tested += 1
            th, wit = solve_bhit_lp(n, out, require_his=req_his)
            if th < worst:
                worst = th
                worst_info = (out[:], wit)
        print(f"  n={n}: tested {tested}, min exact B(I*)_hit = {worst} ({float(worst):.6f})")
        if worst < Fraction(1, 2):
            out_b, (ss, bm, w_b) = worst_info
            arcs = [(u, v) for u in range(n) for v in range(n) if (out_b[u]>>v)&1]
            print(f"    BREAK! I*={bin(ss)}, B={bin(bm)}, w={[str(x) for x in w_b] if isinstance(w_b, list) else w_b}")
            print(f"    arcs={arcs}")
