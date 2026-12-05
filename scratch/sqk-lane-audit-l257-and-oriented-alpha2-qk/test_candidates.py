import random
from fractions import Fraction
from probe_init import decode_adj, closed_out, two_out, all_qks, exact_simplex_min_max_cov
from diag_alpha2_mminus import non_neighbors, weighted_king, king_pair, is_qk, is_sc, random_oriented_alpha2_sc, cl_recursive

def build_petersen():
    g = [set() for _ in range(10)]
    for i in range(5):
        for u, v in [(i, (i+1)%5), (i, 5+i), (5+i, 5+(i+2)%5)]:
            g[u].add(v); g[v].add(u)
    return g

def build_grotzsch():
    g = [set() for _ in range(11)]
    for i in range(5):
        for u, v in [(i, (i+1)%5), (5+i, (i+1)%5), (5+i, (i+4)%5), (10, 5+i)]:
            g[u].add(v); g[v].add(u)
    return g

def orient_gbar(gbar, rng):
    n = len(gbar)
    for _ in range(200):
        out = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u+1, n):
                if v in gbar[u]: continue
                if rng.getrandbits(1): out[u].add(v)
                else: out[v].add(u)
        if is_sc(n, out):
            return out
    return None

def test_graph(name, n, out, w, counters):
    counters["tested"] += 1
    # 1. cl_min_out
    q1 = cl_recursive(range(n), out, w, "min_out")
    c1 = sum(w[x] for x in closed_out(out, q1))
    if c1 < Fraction(1, 2):
        counters["cl_min_out_fail"] += 1
        if counters["cl_min_out_fail"] <= 3:
            print(f"  [FAIL cl_min_out] {name} cov={c1} Q={sorted(q1)} w={[str(x) for x in w]}")
    if c1 < counters["cl_min_out_min"]:
        counters["cl_min_out_min"] = c1

    # 2. cl_min_out_pure
    q2 = cl_recursive(range(n), out, w, "min_out_pure")
    c2 = sum(w[x] for x in closed_out(out, q2))
    if c2 < Fraction(1, 2):
        counters["cl_min_out_pure_fail"] += 1
        if counters["cl_min_out_pure_fail"] <= 3:
            print(f"  [FAIL cl_min_out_pure] {name} cov={c2} Q={sorted(q2)} w={[str(x) for x in w]}")
    if c2 < counters["cl_min_out_pure_min"]:
        counters["cl_min_out_pure_min"] = c2

    # 3. cand1: max cov over QKs of form king_pair(v, w)
    best_kp = Fraction(0)
    for v in range(n):
        kp = king_pair(n, out, v, w)
        if is_qk(n, out, kp):
            cov = sum(w[x] for x in closed_out(out, kp))
            if cov > best_kp:
                best_kp = cov
    if best_kp < Fraction(1, 2):
        counters["cand1_fail"] += 1
        if counters["cand1_fail"] <= 3:
            print(f"  [FAIL cand1] {name} cov={best_kp} w={[str(x) for x in w]}")
    if best_kp < counters["cand1_min"]:
        counters["cand1_min"] = best_kp

    # 4. cand_unweighted_kp: max cov over QKs of form {v, k} where k is ANY king of N_Gbar(v)
    best_ukp = Fraction(0)
    for v in range(n):
        nb = non_neighbors(n, out, v)
        if not nb:
            if is_qk(n, out, (v,)):
                best_ukp = max(best_ukp, sum(w[x] for x in closed_out(out, (v,))))
        else:
            for k in nb:
                # check if k is king of nb
                k1 = (out[k] & nb) | {k}
                k2 = set(k1)
                for y in k1: k2 |= (out[y] & nb)
                if len(k2) == len(nb) and is_qk(n, out, (v, k)):
                    best_ukp = max(best_ukp, sum(w[x] for x in closed_out(out, (v, k))))
    if best_ukp < Fraction(1, 2):
        counters["cand_ukp_fail"] += 1
    if best_ukp < counters["cand_ukp_min"]:
        counters["cand_ukp_min"] = best_ukp

counters = {
    "tested": 0,
    "cl_min_out_fail": 0, "cl_min_out_min": Fraction(1),
    "cl_min_out_pure_fail": 0, "cl_min_out_pure_min": Fraction(1),
    "cand1_fail": 0, "cand1_min": Fraction(1),
    "cand_ukp_fail": 0, "cand_ukp_min": Fraction(1),
}

rng = random.Random(999)

# Test D6*, D8, and the SA worst-case graphs from hunt_alpha2_oriented!
hard_graphs = [
    ("D6*", [14,20,8,2,45,1]),
    ("D8", [60,52,8,2,108,78,143,49]),
    ("SA_6", [18,8,33,32,4,16]),
    ("SA_7", [36,81,66,2,44,6,57]),
    ("SA_8", [170,16,32,82,165,64,23,78]),
    ("SA_9", [464,97,25,80,32,321,132,38,150]),
    ("SA_10", [14,256,26,160,514,656,178,769,112,328]),
]

for name, adj in hard_graphs:
    n, out = decode_adj(adj)
    qks = all_qks(n, out)
    t_cov, w_cov = exact_simplex_min_max_cov(n, out, qks, phi=False)
    print(f"{name}: exact QK LP t*={t_cov}")
    test_graph(name + "_worst_w", n, out, w_cov, counters)
    # Also 30 random adversarial weights
    for r in range(30):
        k = rng.randint(2, n)
        supp = rng.sample(range(n), k)
        raw = [0]*n
        for v in supp: raw[v] = rng.randint(1, 50)
        s = sum(raw)
        w = [Fraction(x, s) for x in raw]
        test_graph(f"{name}_r{r}", n, out, w, counters)

# Test Petersen & Grotzsch orientations with worst-case LP weights
for gname, gbar in [("Petersen", build_petersen()), ("Grotzsch", build_grotzsch())]:
    for t in range(10):
        out = orient_gbar(gbar, rng)
        if out is None: continue
        n = len(gbar)
        qks = all_qks(n, out)
        t_cov, w_cov = exact_simplex_min_max_cov(n, out, qks, phi=False)
        test_graph(f"{gname}_{t}_worst", n, out, w_cov, counters)

# Test pure tournaments with adversarial weights (check if cl_min_out fails even on tournaments!)
for n in [5, 6, 7, 8, 9]:
    for t in range(40):
        out = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u+1, n):
                if rng.getrandbits(1): out[u].add(v)
                else: out[v].add(u)
        k = rng.randint(3, n)
        supp = rng.sample(range(n), k)
        raw = [0]*n
        for v in supp: raw[v] = rng.randint(1, 100)
        s = sum(raw)
        w = [Fraction(x, s) for x in raw]
        test_graph(f"T{n}_{t}", n, out, w, counters)

print("Summary:", {k: (str(v) if isinstance(v, Fraction) else v) for k, v in counters.items()})
