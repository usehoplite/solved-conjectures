import subprocess
import random

SOLVER = "./scratch/sqk-lane-extremal-invariants/lqk_solver"

def all_qks(n, arcs):
    out = [0]*n
    adj = [0]*n
    inm = [0]*n
    for u, v in arcs:
        out[u] |= (1 << v)
        inm[v] |= (1 << u)
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    reach2 = [0]*n
    for i in range(n):
        r = (1 << i) | out[i]
        m = out[i]
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r |= out[u]
        reach2[i] = r
    all_mask = (1 << n) - 1
    covs = set()
    def dfs(Q, cov1, cov2, P):
        if cov2 == all_mask:
            covs.add(cov1)
        # Also extend
        while P:
            u = (P & -P).bit_length() - 1
            ub = 1 << u
            P &= ~ub
            dfs(Q | ub, cov1 | ub | out[u], cov2 | reach2[u], P & ~adj[u])
    dfs(0, 0, 0, all_mask)
    return covs

def check_pair_coverage(n, arcs):
    covs = all_qks(n, arcs)
    for u in range(n):
        for v in range(u+1, n):
            pair = (1 << u) | (1 << v)
            if not any((c & pair) == pair for c in covs):
                return False, (u, v)
    return True, None

def check_quad_lqk_random_f(n, arcs, covs, rng, trials=50):
    # Check if max_Q f(N^+[Q]) >= 0.5 + 0.5 * sum f_i^2
    # Also check sparse supports of size 2, 3, 4
    for u in range(n):
        for v in range(u+1, n):
            # f(u)=f(v)=0.5 -> rhs = 0.75
            pair = (1 << u) | (1 << v)
            if not any((c & pair) == pair for c in covs):
                return 0.5 - 0.75, f"pair({u},{v})"
    for _ in range(trials):
        # Dirichlet-like weights
        w = [-1.0 * (rng.random() + 1e-9) for _ in range(n)]
        import math
        w = [-math.log(rng.random() + 1e-12) for _ in range(n)]
        s = sum(w)
        f = [x / s for x in w]
        rhs = 0.5 + 0.5 * sum(x*x for x in f)
        best = 0.0
        for c in covs:
            val = 0.0
            m = c
            while m:
                i = (m & -m).bit_length() - 1
                m &= m - 1
                val += f[i]
            if val > best: best = val
        if best < rhs - 1e-9:
            return best - rhs, f
    return 0.0, None

rng = random.Random(42)
print("=== Testing Pair-Coverage & Quadratic LQK on random digraphs n=4..10 ===")
pair_fails = 0
quad_fails = 0
for n in [4, 5, 6, 7, 8, 9]:
    for trial in range(200):
        p = rng.uniform(0.25, 0.75)
        arcs = []
        for u in range(n):
            for v in range(u+1, n):
                if rng.random() < p:
                    if rng.random() < 0.5: arcs.append((u, v))
                    else: arcs.append((v, u))
        covs = all_qks(n, arcs)
        ok_p, witness = check_pair_coverage(n, arcs)
        if not ok_p:
            pair_fails += 1
            if pair_fails <= 3:
                print(f"PAIR COVERAGE FAIL! n={n} pair={witness} arcs={arcs}")
        gap, f_wit = check_quad_lqk_random_f(n, arcs, covs, rng, 30)
        if gap < -1e-7:
            quad_fails += 1
            if quad_fails <= 3:
                print(f"QUAD LQK FAIL! n={n} gap={gap:.6f} f={f_wit} arcs={arcs}")
print(f"Total Pair-Coverage fails: {pair_fails}, Total Quad-LQK fails: {quad_fails}")

# Also test Quad-LQK on optimal f* of our tightest graphs (Circ_16_[1,12,5,10], Girth4Circ_14, Lex_C5[C5], R34_8, etc.)
print("\n=== Checking Quad-LQK at optimal f* for tight non-tournaments ===")
for name, n, S in [
    ("Circ_16_[1,12,5,10]", 16, [1, 12, 5, 10]),
    ("Girth4Circ_14_[1,2,3,4]", 14, [1, 2, 3, 4]),
    ("Girth4Circ_17_[1,2,3,4,5]", 17, [1, 2, 3, 4, 5]),
]:
    # Uniform f = 1/n: rhs = 0.5 + 1/(2n)
    arcs = [(i, (i+s)%n) for i in range(n) for s in S]
    flat = " ".join(f"{u} {v}" for u, v in arcs)
    out = subprocess.run([SOLVER, "--stdin"], input=f"{n} {len(arcs)} {flat}\n", text=True, capture_output=True, check=True).stdout.strip()
    val = float(out.split()[0])
    rhs = 0.5 + 0.5 / n
    print(f"  {name:26s}: val={val:.6f} vs 0.5+1/(2n)={rhs:.6f}  (margin={val-rhs:+.6f})")

# Check exact counterexample to Quad-LQK? Try f supported on a C3 inside a graph, or C5, or general digraph with digons!
print("\n=== Testing Pair-Coverage & Quad-LQK on digraphs WITH DIGONS (n=4..8) ===")
digon_pf = 0
digon_qf = 0
for n in [4, 5, 6, 7]:
    for trial in range(200):
        p = rng.uniform(0.2, 0.6)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < p]
        covs = all_qks(n, arcs)
        ok_p, witness = check_pair_coverage(n, arcs)
        if not ok_p:
            digon_pf += 1
            if digon_pf <= 3:
                print(f"DIGON PAIR FAIL! n={n} pair={witness} arcs={arcs}")
        gap, f_wit = check_quad_lqk_random_f(n, arcs, covs, rng, 30)
        if gap < -1e-7:
            digon_qf += 1
            if digon_qf <= 3:
                print(f"DIGON QUAD FAIL! n={n} gap={gap:.6f} f={f_wit} arcs={arcs}")
print(f"Total Digon Pair fails: {digon_pf}, Total Digon Quad fails: {digon_qf}")
