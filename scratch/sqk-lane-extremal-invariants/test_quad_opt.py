import subprocess
import random
import math

SOLVER = "./scratch/sqk-lane-extremal-invariants/lqk_solver"

def get_maximal_covs(n, arcs):
    # Use lqk_solver? Actually small Python bitmask QK enumerator for exact covs
    out = [0]*n; adj = [0]*n; inm = [0]*n
    for u, v in arcs:
        out[u] |= (1 << v); inm[v] |= (1 << u)
        adj[u] |= (1 << v); adj[v] |= (1 << u)
    reach2 = [0]*n
    for i in range(n):
        r = (1 << i) | out[i]
        m = out[i]
        while m:
            u = (m & -m).bit_length() - 1; m &= m - 1
            r |= out[u]
        reach2[i] = r
    in2 = [0]*n
    for i in range(n):
        m = reach2[i]
        while m:
            v = (m & -m).bit_length() - 1; m &= m - 1
            in2[v] |= (1 << i)
    all_mask = (1 << n) - 1
    covs = set()
    def ext(c1, P, X):
        if P == 0 and X == 0:
            covs.add(c1); return
        if P == 0: return
        PX = P | X
        piv = (PX & -PX).bit_length() - 1
        cands = P & (adj[piv] | (1 << piv))
        while cands:
            v = (cands & -cands).bit_length() - 1; vb = 1 << v; cands &= ~vb
            na = ~adj[v] & ~vb
            ext(c1 | vb | out[v], P & na, X & na)
            P &= ~vb; X |= vb
    def dfs(c1, c2, P, X):
        if c2 == all_mask: ext(c1, P, X); return
        rem = all_mask & ~c2
        best_d = 1000; best_c = 0
        while rem:
            v = (rem & -rem).bit_length() - 1; rem &= rem - 1
            c = P & in2[v]
            if c == 0: return
            d = c.bit_count()
            if d < best_d:
                best_d = d; best_c = c
                if d == 1: break
        while best_c:
            u = (best_c & -best_c).bit_length() - 1; ub = 1 << u; best_c &= ~ub
            na = ~adj[u] & ~ub
            dfs(c1 | ub | out[u], c2 | reach2[u], P & na, X & na)
            P &= ~ub; X |= ub
    c1 = 0; c2 = 0; P0 = all_mask
    for v in range(n):
        if inm[v] == 0:
            b = 1 << v; c1 |= b | out[v]; c2 |= reach2[v]; P0 &= (~adj[v] & ~b)
    dfs(c1, c2, P0, 0)
    return list(covs)

def min_quad_margin(n, covs, rng, restarts=20, steps=150):
    """Minimize max_c f(c) - (0.5 + 0.5 * sum f_i^2) over f in Delta(V)."""
    best_margin = 1e9
    best_f = None
    def eval_f(f):
        best_c = 0.0
        for c in covs:
            s = 0.0
            m = c
            while m:
                i = (m & -m).bit_length() - 1; m &= m - 1
                s += f[i]
            if s > best_c: best_c = s
        rhs = 0.5 + 0.5 * sum(x*x for x in f)
        return best_c - rhs, best_c, rhs

    # Test uniform and sparse starts + subgradient/random hill-climbing
    starts = [[1.0/n]*n]
    for _ in range(restarts):
        if rng.random() < 0.5:
            w = [-math.log(rng.random() + 1e-12) for _ in range(n)]
        else:
            k = rng.randint(2, n)
            supp = rng.sample(range(n), k)
            w = [0.0]*n
            for i in supp: w[i] = rng.random() + 0.1
        s = sum(w)
        starts.append([x/s for x in w])

    for f0 in starts:
        f = list(f0)
        m, _, _ = eval_f(f)
        if m < best_margin: best_margin = m; best_f = list(f)
        step_sz = 0.15
        for it in range(steps):
            # Random perturbation on simplex
            i, j = rng.sample(range(n), 2)
            delta = min(f[i], step_sz * rng.random())
            if delta <= 1e-12: continue
            f[i] -= delta; f[j] += delta
            nm, _, _ = eval_f(f)
            if nm < m:
                m = nm
                if m < best_margin: best_margin = m; best_f = list(f)
            else:
                f[i] += delta; f[j] -= delta
            if it % 40 == 39: step_sz *= 0.6
    return best_margin, best_f

rng = random.Random(2026)
test_graphs = []
# C3, T5, T7, C5, Circ_16_[1,12,5,10], Girth4Circ_14_[1,2,3,4], T5 - e, T7 - e, random dense oriented
def circ(n, S): return [(i, (i+s)%n) for i in range(n) for s in S]
test_graphs.append(("C3", 3, circ(3, [1])))
test_graphs.append(("T5", 5, circ(5, [1, 2])))
test_graphs.append(("T7", 7, circ(7, [1, 2, 3])))
test_graphs.append(("C5", 5, circ(5, [1])))
test_graphs.append(("T5_minus_1arc", 5, circ(5, [1, 2])[1:]))
test_graphs.append(("T7_minus_1arc", 7, circ(7, [1, 2, 3])[1:]))
test_graphs.append(("Circ_16_[1,12,5,10]", 16, circ(16, [1, 12, 5, 10])))
test_graphs.append(("Girth4Circ_14", 14, circ(14, [1, 2, 3, 4])))

# 40 random oriented graphs on n=6, 7, 8, 9
for n in [6, 7, 8, 9]:
    for t in range(10):
        p = rng.uniform(0.4, 0.9)
        arcs = []
        for u in range(n):
            for v in range(u+1, n):
                if rng.random() < p:
                    arcs.append((u, v) if rng.random() < 0.5 else (v, u))
        test_graphs.append((f"Rand_{n}_{t}", n, arcs))

print("=== Stress-testing Quadratic LQK: max_Q f(N^+[Q]) >= 0.5 + 0.5*||f||_2^2 ===")
min_overall = 1e9
worst_name = ""
for name, n, arcs in test_graphs:
    covs = get_maximal_covs(n, arcs)
    margin, bf = min_quad_margin(n, covs, rng, restarts=15, steps=120)
    if margin < min_overall:
        min_overall = margin; worst_name = name
    if not name.startswith("Rand") or margin < 0.01:
        print(f"  {name:22s}: min_margin={margin:+.8f}  f={[round(x,3) for x in bf]}")
print(f"WORST OVERALL MARGIN across {len(test_graphs)} graphs: {min_overall:+.8f} ({worst_name})")
