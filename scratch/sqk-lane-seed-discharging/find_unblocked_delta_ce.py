from itertools import combinations
from test_unblocked_circulant import compute_deficits

def find_circulant():
    for m in range(7, 24):
        half = (m - 1) // 2
        # pairs {j, m-j}
        pairs = [(j, m - j) for j in range(1, half + 1)]
        # Try subsets S containing 1 of size d = 3..6
        cands = [j for j in range(2, m) if j != m - 1]
        for d in range(3, min(7, half + 1)):
            # Build oriented S containing 1
            # Use recursive choice over pairs[1:]
            found = None
            def dfs(idx, S):
                nonlocal found
                if found is not None:
                    return
                if len(S) == d:
                    # Check unblocked: -S subseteq S + S (mod m)
                    S2 = {(a + b) % m for a in S for b in S}
                    negS = {(-a) % m for a in S}
                    if not negS.issubset(S2):
                        return
                    X0 = {0} | S | negS
                    iso_cnt = sum(1 for y in S if y != 1 and (y - 1) % m in X0)
                    coeff = d - 2 - iso_cnt
                    if coeff > 0:
                        found = (sorted(S), coeff, iso_cnt)
                    return
                if idx == len(pairs):
                    return
                if len(S) + (len(pairs) - idx) < d:
                    return
                a, b = pairs[idx]
                dfs(idx + 1, S)
                dfs(idx + 1, S | {a})
                dfs(idx + 1, S | {b})
            dfs(1, {1})
            if found is not None:
                S, coeff, iso_cnt = found
                print(f"FOUND! m={m} d={d} S={S} iso_cnt={iso_cnt} r_coeff=+{coeff}")
                # Test actual deficits for small r
                for r in range(3, 15):
                    n = m * (1 + r)
                    out = [0] * n
                    inn = [0] * n
                    for i in range(m):
                        for j in S:
                            out[i] |= (1 << ((i + j) % m))
                            inn[(i + j) % m] |= (1 << i)
                        for t in range(r):
                            b = m + i * r + t
                            out[i] |= (1 << b)
                            inn[b] |= (1 << i)
                            out[b] |= (1 << ((i - 1) % m))
                            inn[(i - 1) % m] |= (1 << b)
                    da = compute_deficits(n, out, inn, 0)
                    db = compute_deficits(n, out, inn, m)
                    thr = 1 - (n % 2)
                    if min(da[0], db[0]) > thr:
                        print(f"  EXACT UNBLOCKED 1-STEP CE! m={m} r={r} n={n} thr={thr} "
                              f"A:(d={da[0]},d*={da[1]},X={da[2]},U={da[3]},A={da[4]},I={da[5]}) "
                              f"B:(d={db[0]},d*={db[1]})")
                        return

find_circulant()
