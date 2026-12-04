import random
from probe_v1d_fsqk import all_qks, is_source_free

rng = random.Random(202604)

# Test Case 1: V2_dom != empty, t in V2 \ V2_dom:
# Does there ALWAYS exist a V1D-QK of (D, t) completely inside V2?
c1_tested = 0
c1_no_in_v2 = 0
c1_v1d_fail = 0
for n in range(4, 11):
    for n2 in range(2, n // 2 + 1):
        n1 = n - n2
        for _ in range(150):
            out = [0] * n
            # Random D1 on 0..n1-1, random D2 on n1..n-1
            for u in range(n1):
                for v in range(n1):
                    if u != v and rng.random() < 0.35: out[u] |= (1 << v)
            for u in range(n1, n):
                for v in range(n1, n):
                    if u != v and rng.random() < 0.45: out[u] |= (1 << v)
            # Complete join, forcing vertex n-1 in V2_dom
            for u in range(n1):
                out[n - 1] |= (1 << u) # n-1 -> all V1, no arc from V1 to n-1
                for v in range(n1, n - 1):
                    r = rng.random()
                    if r < 0.1: out[u] |= (1 << v); out[v] |= (1 << u)
                    elif r < 0.55: out[u] |= (1 << v)
                    else: out[v] |= (1 << u)
            if not is_source_free(n, out): continue
            qks = all_qks(n, out)
            v2_mask = ((1 << n2) - 1) << n1
            for t in range(n1, n - 1):
                c1_tested += 1
                v1d_qks = [q for (q, n1m) in qks if (n1m >> t) & 1]
                in_v2 = [q for q in v1d_qks if (q & ~v2_mask) == 0]
                if not in_v2:
                    c1_no_in_v2 += 1
                    print(f"NO V1D-QK IN V2 (Case 1)! n={n}, n2={n2}, t={t}, out={out}")
                min_sz = min(bin(q).count("1") for q in v1d_qks)
                if min_sz > n // 2:
                    c1_v1d_fail += 1
print(f"Case 1 (V2_dom != empty, t in V2\\V2_dom): tested={c1_tested}, no_in_V2={c1_no_in_v2}, V1D_fail={c1_v1d_fail}")

# Test Case 2: V2_dom == empty (every v in V2 has in-neighbor in V1), general D1 v D2
c2_tested = 0
c2_v1d_fail = 0
for n in range(4, 11):
    for n2 in range(1, n // 2 + 1):
        n1 = n - n2
        for _ in range(150):
            out = [0] * n
            for u in range(n1):
                for v in range(n1):
                    if u != v and rng.random() < 0.35: out[u] |= (1 << v)
            for u in range(n1, n):
                for v in range(n1, n):
                    if u != v and rng.random() < 0.45: out[u] |= (1 << v)
            for u in range(n1):
                for v in range(n1, n):
                    r = rng.random()
                    if r < 0.1: out[u] |= (1 << v); out[v] |= (1 << u)
                    elif r < 0.55: out[u] |= (1 << v)
                    else: out[v] |= (1 << u)
            if not is_source_free(n, out): continue
            qks = all_qks(n, out)
            for t in range(n):
                c2_tested += 1
                min_sz = min(bin(q).count("1") for (q, n1m) in qks if (n1m >> t) & 1)
                if min_sz > n // 2:
                    c2_v1d_fail += 1
                    print(f"GENERAL JOIN V1D FAIL! n={n}, n2={n2}, t={t}, min_sz={min_sz}, out={out}")
print(f"General join D1 v D2 (n=4..10): tested={c2_tested}, V1D_fail={c2_v1d_fail}")
