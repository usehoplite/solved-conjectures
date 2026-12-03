from fractions import Fraction
import random
import sys
sys.path.insert(0, "scratch/sqk-lane-f1-repair")
from test_hv_barrier import exact_game_val, all_qks, cov_of, check_hv_barrier_vertex
from verify_barriers import make_circulant, inspect_hv_barrier, dual_mu_cert

print("=== 1. Searching for STRICT H_v barrier (val > 1/2) on C_15 and C_17 (oriented, d+ = (n-3)/2) ===")
rng = random.Random(777)
for n in [15, 17]:
    d = (n - 3) // 2
    best_val = Fraction(0)
    best_S = None
    # Generate random oriented d-regular circulants
    pairs = [(k, n - k) for k in range(1, (n + 1) // 2)]
    for t in range(300 if n == 15 else 100):
        chosen = rng.sample(pairs, d)
        S = sorted(p[rng.randint(0, 1)] for p in chosen)
        out_mask = make_circulant(n, S)
        val, nb, nq, _ = check_hv_barrier_vertex(n, out_mask, [1] * n, 0)
        if val > best_val:
            best_val = val
            best_S = (S, nb, nq)
        if val > Fraction(1, 2):
            print(f"  [STRICT > 1/2!] C_{n}({S}): val_H0(B_0) = {val} (|B_0|={nb}/{nq})")
            inspect_hv_barrier(n, S)
            break
    print(f"  n={n} (d+={d}): best_val={best_val}, best={best_S}")


def check_mv_barrier_all(n, out_mask, f):
    """Compute min_v val_{M(v)}(B_v^{M(v)}(D, f)), where Q in B_v^{M(v)} iff
    {v} U Q is NOT a QK of D OR f(N_D^+[{v} U Q]) < f(V)/2."""
    full = (1 << n) - 1
    in_mask = [0] * n
    r2 = [0] * n
    for u in range(n):
        m = out_mask[u]
        ru = (1 << u) | m
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            in_mask[w] |= 1 << u
            ru |= out_mask[w]
            m ^= lsb
        r2[u] = ru
    f_total = sum(f)
    min_val = Fraction(2)
    for v in range(n):
        mv = full & ~((1 << v) | out_mask[v] | in_mask[v])
        if mv == 0:
            # Only Q = empty; {v} is valid iff r2[v] == full and 2*f(N^+[v]) >= f_total
            c_full = (1 << v) | out_mask[v]
            f_cov = sum(f[u] for u in range(n) if (c_full >> u) & 1)
            val_v = Fraction(0) if (r2[v] == full and 2 * f_cov >= f_total) else Fraction(1)
            if val_v < min_val:
                min_val = val_v
            continue
        verts_mv = [u for u in range(n) if (mv >> u) & 1]
        qks = all_qks(n, out_mask, mv)
        bad_covs = []
        for q in qks:
            reach = r2[v]
            m = q
            while m:
                lsb = m & -m
                reach |= r2[lsb.bit_length() - 1]
                m ^= lsb
            is_qk = (reach == full)
            c_full = cov_of(out_mask, q | (1 << v))
            f_cov = sum(f[u] for u in range(n) if (c_full >> u) & 1)
            if (not is_qk) or (2 * f_cov < f_total):
                bad_covs.append(cov_of(out_mask, q) & mv)
        val_v, _ = exact_game_val(verts_mv, bad_covs)
        if val_v < min_val:
            min_val = val_v
            if min_val == 0:
                return Fraction(0)
    return min_val


print("\n=== 2. Testing M(v) black-box barrier on random digraphs with non-uniform weights f ===")
# Use adversarial weights f (the LP-optimal f for F1 or Q, and random sparse/dense weights!)
for n in [7, 8, 9, 10]:
    bar_cnt = 0
    max_min_val = Fraction(0)
    trials = 300 if n <= 9 else 150
    for t in range(trials):
        out_mask = [0] * n
        p = rng.uniform(0.25, 0.55)
        oriented = (t % 2 == 0)
        for u in range(n):
            for v in range(u + 1, n):
                if oriented:
                    x = rng.random()
                    if x < p * 0.5: out_mask[u] |= 1 << v
                    elif x < p: out_mask[v] |= 1 << u
                else:
                    if rng.random() < p: out_mask[u] |= 1 << v
                    if rng.random() < p: out_mask[v] |= 1 << u
        # Try both uniform weights and a random integer weight vector
        for f in [[1] * n, [rng.randint(0, 5) for _ in range(n)]]:
            if sum(f) == 0:
                continue
            mv_val = check_mv_barrier_all(n, out_mask, f)
            if mv_val > max_min_val:
                max_min_val = mv_val
            if mv_val >= Fraction(1, 2):
                bar_cnt += 1
                if bar_cnt <= 3:
                    arcs = [(u, v) for u in range(n) for v in range(n) if (out_mask[u] >> v) & 1]
                    print(f"  [M(v) BARRIER!] n={n}, min_v val={mv_val}, f={f}, arcs={arcs}")
    print(f"  n={n}: trials={trials*2}, M(v) barriers={bar_cnt}, max_min_val={max_min_val}")
