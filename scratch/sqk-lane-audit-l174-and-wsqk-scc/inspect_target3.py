from fractions import Fraction
import random
from probe_target3_lp import is_alpha_le_2, is_sc, exact_his_wlqk_lp

# Find the exact n=6 and n=7,8 graphs with theta* < 2/3 by mutating graphs and calling exact LP!
rng = random.Random(179)

def find_min_theta(n, restarts=40, steps=120):
    best_theta = Fraction(1)
    best_out = None
    best_w = None
    for r in range(restarts):
        # Start from random sparse alpha<=2 SC digraph (co-bipartite or random)
        out = [0]*n
        na = n // 2
        for i in range(na):
            for j in range(i+1, na):
                if rng.random() < 0.5: out[i] |= (1 << j)
                else: out[j] |= (1 << i)
        for i in range(na, n):
            for j in range(i+1, n):
                if rng.random() < 0.5: out[i] |= (1 << j)
                else: out[j] |= (1 << i)
        for i in range(na):
            for j in range(na, n):
                x = rng.random()
                if x < 0.15: out[i] |= (1 << j)
                elif x < 0.30: out[j] |= (1 << i)
        if not is_sc(n, out):
            for i in range(n): out[i] |= (1 << ((i+1)%n))
        th, w = exact_his_wlqk_lp(n, out)
        if th is None or w is None: th = Fraction(1)
        cur = th
        for s in range(steps):
            cand = out[:]
            i, j = rng.sample(range(n), 2)
            op = rng.randint(0, 3)
            if op == 0: cand[i] ^= (1 << j)
            elif op == 1: cand[i] &= ~(1 << j); cand[j] &= ~(1 << i)
            elif op == 2: cand[i] |= (1 << j); cand[j] &= ~(1 << i)
            else: cand[i] |= (1 << j); cand[j] |= (1 << i)
            if not is_alpha_le_2(n, cand) or not is_sc(n, cand): continue
            nth, nw = exact_his_wlqk_lp(n, cand)
            if nth is None or nw is None: continue
            if nth <= cur or rng.random() < 0.05:
                out = cand
                cur = nth
                if nth < best_theta:
                    best_theta = nth
                    best_out = cand[:]
                    best_w = nw
    return best_theta, best_out, best_w

for n in [5, 6, 7, 8]:
    th, out, w = find_min_theta(n, restarts=25 if n <= 7 else 15, steps=80 if n <= 7 else 50)
    print(f"n={n}: exact min theta* = {th} ({float(th):.6f})")
    if out:
        arcs = [(u, v) for u in range(n) for v in range(n) if (out[u] >> v) & 1]
        print(f"  w = {[str(x) for x in w]}")
        # count QKs of size 1 and 2
        r2 = [0]*n
        for i in range(n):
            r = (1 << i) | out[i]
            for j in range(n):
                if (out[i] >> j) & 1: r |= out[j]
            r2[i] = r
        allm = (1 << n) - 1
        qk1 = [i for i in range(n) if r2[i] == allm]
        qk2 = [(i, j) for i in range(n) for j in range(i+1, n)
               if not ((out[i]>>j)&1) and not ((out[j]>>i)&1) and (r2[i]|r2[j]) == allm]
        print(f"  |QK1|={len(qk1)}, |QK2|={len(qk2)}, QK1={qk1}")
