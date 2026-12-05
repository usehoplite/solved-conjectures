import random
from fractions import Fraction

def decode_adj(adj):
    n = len(adj)
    out = [set() for _ in range(n)]
    for u, mask in enumerate(adj):
        for v in range(n):
            if (mask >> v) & 1:
                out[u].add(v)
    return n, out

def closed_out(out, S):
    res = set(S)
    for u in S:
        res |= out[u]
    return res

def two_out(out, S):
    one = closed_out(out, S)
    res = set(one)
    for u in one:
        res |= out[u]
    return res

def non_neighbors(n, out, u):
    return {v for v in range(n) if v != u and v not in out[u] and u not in out[v]}

def weighted_king(out, subset, w):
    # lexicographic max of (w(N^+_sub[v]), |N^+_sub[v]|)
    sub = set(subset)
    best = None
    best_key = None
    for v in sub:
        cov = (out[v] & sub) | {v}
        key = (sum(w[x] for x in cov), len(cov))
        if best_key is None or key > best_key:
            best_key = key
            best = v
    return best

def king_pair(n, out, u, w):
    nb = non_neighbors(n, out, u)
    if not nb:
        return (u,)
    k = weighted_king(out, nb, w)
    return tuple(sorted((u, k)))

def is_qk(n, out, S):
    return len(two_out(out, S)) == n

def is_sc(n, out):
    for s in range(n):
        seen = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in out[u]:
                if v not in seen:
                    seen.add(v); q.append(v)
        if len(seen) < n:
            return False
    return True

def random_oriented_alpha2_sc(n, rng, dens=0.8):
    for _ in range(500):
        g = [set() for _ in range(n)]
        edges = [(i, j) for i in range(n) for j in range(i+1, n)]
        rng.shuffle(edges)
        for u, v in edges:
            if not (g[u] & g[v]) and rng.random() <= dens:
                g[u].add(v); g[v].add(u)
        out = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u+1, n):
                if v in g[u]:
                    continue
                if rng.getrandbits(1):
                    out[u].add(v)
                else:
                    out[v].add(u)
        if is_sc(n, out):
            return out
    return None

def best_is(n, out, w):
    best = None
    best_key = None
    cands = [(u,) for u in range(n)] + [
        (u, v) for u in range(n) for v in range(u+1, n)
        if v not in out[u] and u not in out[v]
    ]
    for S in cands:
        c1 = closed_out(out, S)
        key = (sum(w[x] for x in c1), len(c1))
        if best_key is None or key > best_key:
            best_key = key
            best = S
    return best

# Test candidate constructive algorithms on oriented SC alpha<=2 with adversarial/random weights:
# Candidate 1: Among all v in V, take king_pair(v, w). Check if ANY of these is a QK with cov >= 1/2!
# Candidate 2: Recursive Chvatal-Lovasz picking x = argmin_{v} w(N^+(v))!
# Candidate 3: Recursive Chvatal-Lovasz picking x = argmax_{v} w(N^+[v])!
# Candidate 4: Weighted-max-king-pair: pick v maximizing w(N^+[king_pair(v)]), if not QK recurse on U!

def cl_recursive(verts, out, w, mode="min_out"):
    verts = set(verts)
    if not verts:
        return set()
    if len(verts) == 1:
        return set(verts)
    if mode == "min_out":
        # minimize w(N^+_verts(x)) - w(x) (or w(N^+_verts(x)))
        x = min(verts, key=lambda v: (sum(w[y] for y in (out[v] & verts)) - w[v], len(out[v] & verts)))
    elif mode == "min_out_pure":
        x = min(verts, key=lambda v: (sum(w[y] for y in (out[v] & verts)), -w[v]))
    elif mode == "max_w":
        x = max(verts, key=lambda v: (w[v], -len(out[v] & verts)))
    elif mode == "max_cov":
        x = max(verts, key=lambda v: (sum(w[y] for y in ((out[v] & verts) | {v})), len(out[v] & verts)))
    H = verts - ((out[x] & verts) | {x})
    QH = cl_recursive(H, out, w, mode)
    if any(x in out[q] for q in QH):
        return QH
    return QH | {x}

rng = random.Random(20261205)
stats = {
    "total": 0, "S_non_qk": 0, "M_minus_nonempty": 0,
    "cand1_fail": 0,
    "cl_min_out_fail": 0,
    "cl_min_out_pure_fail": 0,
    "cl_max_w_fail": 0,
    "cl_max_cov_fail": 0,
    "cand1_min": Fraction(1),
    "cl_min_out_min": Fraction(1),
    "cl_min_out_pure_min": Fraction(1),
    "cl_max_w_min": Fraction(1),
}

for trial in range(400):
    n = rng.choice([6, 7, 8, 9, 10, 11])
    out = random_oriented_alpha2_sc(n, rng, dens=rng.choice([0.5, 0.8, 1.0]))
    if out is None:
        continue
    # Try 3 weight vectors: uniform, random sparse, random dirichlet-like
    ws = [
        [Fraction(1, n) for _ in range(n)],
        None,
        None,
    ]
    # sparse on 3-5 vertices
    k_supp = rng.randint(3, min(5, n))
    supp = rng.sample(range(n), k_supp)
    raw = [0] * n
    for v in supp:
        raw[v] = rng.randint(1, 20)
    s_raw = sum(raw)
    ws[1] = [Fraction(x, s_raw) for x in raw]
    raw2 = [rng.randint(0, 30) for _ in range(n)]
    if sum(raw2) == 0: raw2[0] = 1
    s_raw2 = sum(raw2)
    ws[2] = [Fraction(x, s_raw2) for x in raw2]

    for w in ws:
        stats["total"] += 1
        S = best_is(n, out, w)
        if not is_qk(n, out, S):
            stats["S_non_qk"] += 1
            U = set(range(n)) - two_out(out, S)
            u_star = weighted_king(out, U, w)
            A = closed_out(out, S)
            M = two_out(out, S) - A
            M_minus = {m for m in M if u_star in out[m]}
            if M_minus:
                stats["M_minus_nonempty"] += 1

        # Candidate 1: best QK among {king_pair(v, w) : v in V}
        best_c1 = Fraction(0)
        for v in range(n):
            kp = king_pair(n, out, v, w)
            if is_qk(n, out, kp):
                cov = sum(w[x] for x in closed_out(out, kp))
                if cov > best_c1:
                    best_c1 = cov
        if best_c1 < Fraction(1, 2):
            stats["cand1_fail"] += 1
        if best_c1 < stats["cand1_min"]:
            stats["cand1_min"] = best_c1

        for mode, fkey, mkey in [
            ("min_out", "cl_min_out_fail", "cl_min_out_min"),
            ("min_out_pure", "cl_min_out_pure_fail", "cl_min_out_pure_min"),
            ("max_w", "cl_max_w_fail", "cl_max_w_min"),
        ]:
            Q = cl_recursive(range(n), out, w, mode)
            assert is_qk(n, out, Q)
            cov = sum(w[x] for x in closed_out(out, Q))
            if cov < Fraction(1, 2):
                stats[fkey] += 1
            if cov < stats[mkey]:
                stats[mkey] = cov

        Q4 = cl_recursive(range(n), out, w, "max_cov")
        if sum(w[x] for x in closed_out(out, Q4)) < Fraction(1, 2):
            stats["cl_max_cov_fail"] += 1

print("Stats:", {k: (str(v) if isinstance(v, Fraction) else v) for k, v in stats.items()})
