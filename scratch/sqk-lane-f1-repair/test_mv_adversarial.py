from fractions import Fraction
import random
import sys
sys.path.insert(0, "scratch/sqk-lane-f1-repair")
from test_hv_barrier import exact_game_val, all_qks, cov_of
from verify_barriers import make_circulant


def check_mv_barrier_all(n, out_mask, f):
    """Compute min_v val_{M(v)}(B_v^{M(v)}(D, f)), and return (min_val, best_v, per_v_vals)."""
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
    per_v = []
    for v in range(n):
        mv = full & ~((1 << v) | out_mask[v] | in_mask[v])
        if mv == 0:
            c_full = (1 << v) | out_mask[v]
            f_cov = sum(f[u] for u in range(n) if (c_full >> u) & 1)
            val_v = Fraction(0) if (r2[v] == full and 2 * f_cov >= f_total) else Fraction(1)
            per_v.append(val_v)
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
        per_v.append(val_v)
    min_val = min(per_v)
    best_v = per_v.index(min_val)
    return min_val, best_v, per_v


def test_graph(name, n, out_mask, f_list):
    for fname, f in f_list:
        mv_val, bv, per_v = check_mv_barrier_all(n, out_mask, f)
        if mv_val > 0:
            print(f"  [{name}, {fname}] min_v val_M(v)(B_v) = {mv_val} (best_v={bv}, max_v={max(per_v)})")
        if mv_val >= Fraction(1, 2):
            print(f"  >>> M(v) BARRIER FOUND! {name}, {fname}, val={mv_val}, per_v={per_v}")
            return True
    return False


print("=== 1. Testing M(v) barrier on C_n(S) with adversarial non-uniform weights ===")
rng = random.Random(2026)
for n, S in [(7, [1, 2]), (9, [1, 4]), (9, [1, 2]), (11, [1, 3, 4, 5]), (11, [1, 3, 5, 9]), (11, [1, 2, 4])]:
    om = make_circulant(n, S)
    # Try uniform, concentrated, 2-vertex, 3-vertex, and random weights
    f_list = [("uniform", [1] * n)]
    f_list.append(("e0", [1] + [0] * (n - 1)))
    for k in range(2, 6):
        for t in range(10):
            supp = rng.sample(range(n), k)
            f = [1 if i in supp else 0 for i in range(n)]
            f_list.append((f"supp{k}_{t}", f))
    for t in range(20):
        f = [rng.randint(0, 10) for _ in range(n)]
        if sum(f) > 0:
            f_list.append((f"rand_{t}", f))
    test_graph(f"C_{n}({S})", n, om, f_list)

print("\n=== 2. Testing M(v) barrier on random king-free digraphs with LP-optimal f* for F1 ===")
for n in [8, 9, 10]:
    max_mv = Fraction(0)
    tested = 0
    barriers = 0
    for t in range(2000):
        om = [0] * n
        p = rng.uniform(0.18, 0.42)
        oriented = (t % 2 == 0)
        for u in range(n):
            for v in range(u + 1, n):
                if oriented:
                    x = rng.random()
                    if x < p * 0.5: om[u] |= 1 << v
                    elif x < p: om[v] |= 1 << u
                else:
                    if rng.random() < p: om[u] |= 1 << v
                    if rng.random() < p: om[v] |= 1 << u
        # Check king-free and source-free
        full = (1 << n) - 1
        has_king = False
        in_m = [0] * n
        for u in range(n):
            m = om[u]
            ru = (1 << u) | m
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                in_m[w] |= 1 << u
                ru |= om[w]
                m ^= lsb
            if ru == full:
                has_king = True
                break
        if has_king or any(in_m[u] == 0 for u in range(n)):
            continue
        tested += 1
        # Compute LP-optimal weight f* for Q(D)
        q_covs = [cov_of(om, q) for q in all_qks(n, om, full)]
        vq, f_opt = exact_game_val(list(range(n)), q_covs)
        mv_val, bv, per_v = check_mv_barrier_all(n, om, f_opt)
        if mv_val > max_mv:
            max_mv = mv_val
            print(f"  n={n} new max_mv={max_mv} (val(Q)={vq}, best_v={bv})")
        if mv_val >= Fraction(1, 2):
            barriers += 1
            arcs = [(u, v) for u in range(n) for v in range(n) if (om[u] >> v) & 1]
            print(f"  >>> M(v) BARRIER! n={n}, min_v val={mv_val}, f_opt={f_opt}, arcs={arcs}")
            break
        if tested >= 120:
            break
    print(f"  n={n}: tested {tested} king-free source-free digraphs, barriers={barriers}, max_mv={max_mv}")
