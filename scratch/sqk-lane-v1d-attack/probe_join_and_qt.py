import random
from probe_v1d_fsqk import all_qks, is_source_free

rng = random.Random(2026)

# 1. Verify Two-King Theorem for N^-[t] in source-free semicomplete digraphs (incl. digons)
def is_out_king(n, out, u):
    full = (1 << n) - 1
    n2 = (1 << u) | out[u]
    m = out[u]
    while m:
        w = (m & -m).bit_length() - 1
        m &= m - 1
        n2 |= out[w]
    return n2 == full

sc_checked = 0
sc_fails = 0
for n in range(2, 11):
    for _ in range(300):
        out = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.2: out[u] |= (1 << v); out[v] |= (1 << u)
                elif r < 0.6: out[u] |= (1 << v)
                else: out[v] |= (1 << u)
        if not is_source_free(n, out): continue
        sc_checked += 1
        kings = [u for u in range(n) if is_out_king(n, out, u)]
        for t in range(n):
            in_closed = {t} | {u for u in range(n) if (out[u] >> t) & 1}
            k_in = [u for u in kings if u in in_closed]
            if len(k_in) < 2:
                sc_fails += 1
                print("TWO-KING FAIL!", n, out, t, k_in)
print(f"Two-King in N^-[t] (semicomplete n=2..10): checked={sc_checked}, fails={sc_fails}")

# 2. Check V1D-SQK on complete joins E_m v D2 (the hardest case for cographs!)
# Specifically check: does EVERY sf join E_m v D2 have a V1D-QK of size <= floor(n/2) for every t?
# Even stronger: for t in E_m (with m > n/2), does there ALWAYS exist a V1D-QK in D2 OR a V1D-QK in E_m of size <= floor(n/2)?
join_checked = 0
join_v1d_fails = 0
max_v1d_ratio = 0.0
hard_ex = None
for n in range(4, 11):
    for m in range(n // 2 + 1, n):
        k = n - m
        for _ in range(200):
            out = [0] * n
            # D1 = {0..m-1} is E_m (independent set)
            # D2 = {m..n-1} is arbitrary digraph on k vertices
            for u in range(m, n):
                for v in range(m, n):
                    if u != v and rng.random() < 0.45:
                        out[u] |= (1 << v)
            # Complete join between D1 and D2
            for u in range(m):
                for v in range(m, n):
                    r = rng.random()
                    if r < 0.1: out[u] |= (1 << v); out[v] |= (1 << u)
                    elif r < 0.55: out[u] |= (1 << v)
                    else: out[v] |= (1 << u)
            if not is_source_free(n, out): continue
            join_checked += 1
            qks = all_qks(n, out)
            for t in range(n):
                min_sz = min(bin(q).count("1") for (q, n1) in qks if (n1 >> t) & 1)
                if min_sz > n // 2:
                    join_v1d_fails += 1
                    print(f"JOIN V1D FAIL! n={n}, m={m}, t={t}, min_sz={min_sz}, out={out}")
                if min_sz / (n // 2) > max_v1d_ratio:
                    max_v1d_ratio = min_sz / (n // 2)
                    hard_ex = (n, m, t, min_sz, list(out))
print(f"Join E_m v D2 (n=4..10, m>n/2): checked={join_checked}, V1D fails={join_v1d_fails}, max_ratio={max_v1d_ratio:.3f}")
if hard_ex: print("  hardest E_m v D2:", hard_ex[:4])
