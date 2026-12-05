import random
from fractions import Fraction
from probe_init import closed_out, two_out, all_qks
from diag_alpha2_mminus import non_neighbors, weighted_king, is_qk, is_sc, best_is

def gen_delta3_sc(n, rng):
    for _ in range(300):
        g = [set() for _ in range(n)]
        # Force N_Gbar(0) = {1,2,3}
        for b in [1, 2, 3]:
            g[0].add(b); g[b].add(0)
        edges = [(i, j) for i in range(1, n) for j in range(i+1, n)
                 if not (i <= 3 and j <= 3)]
        rng.shuffle(edges)
        dens = rng.choice([0.5, 0.8, 1.0])
        for u, v in edges:
            if len(g[u]) < 3 and len(g[v]) < 3 and not (g[u] & g[v]) and rng.random() <= dens:
                g[u].add(v); g[v].add(u)
        out = [set() for _ in range(n)]
        out[1].add(2); out[2].add(3); out[3].add(1)
        for u in range(n):
            for v in range(u+1, n):
                if v in g[u] or (1 <= u <= 3 and 1 <= v <= 3):
                    continue
                if rng.getrandbits(1): out[u].add(v)
                else: out[v].add(u)
        if is_sc(n, out):
            return out
    return None

rng = random.Random(2026)
non_qk = 0
p3_ok = 0
p3_no_qk = 0
p3_low_cov = 0
p3_min_cov = Fraction(1)

for trial in range(4000):
    n = rng.choice([6, 7, 8, 9, 10, 11])
    out = gen_delta3_sc(n, rng)
    if out is None: continue
    # Try 3 adversarial weights: heavy on {1,2,3}, heavy on {1,2,3} + N^-(0), sparse
    ws = []
    w1 = [0]*n; w1[1]=w1[2]=w1[3]=10
    for v in range(4, n):
        if 0 in out[v]: w1[v] = rng.randint(1, 15)
    s1 = sum(w1); ws.append([Fraction(x, s1) for x in w1])
    w2 = [rng.randint(0, 20) for _ in range(n)]
    w2[1] += 20; w2[2] += 20; w2[3] += 20
    s2 = sum(w2); ws.append([Fraction(x, s2) for x in w2])
    ws.append([Fraction(1, n)]*n)

    for w in ws:
        S = best_is(n, out, w)
        if is_qk(n, out, S): continue
        non_qk += 1
        U = set(range(n)) - two_out(out, S)
        u_star = weighted_king(out, U, w)
        B = sorted(non_neighbors(n, out, u_star))
        assert len(B) == 3
        qk_covs = []
        for b in B:
            if is_qk(n, out, (u_star, b)):
                qk_covs.append(sum(w[x] for x in closed_out(out, (u_star, b))))
        if not qk_covs:
            p3_no_qk += 1
            if p3_no_qk <= 2:
                adj = [sum(1 << v for v in out[u]) for u in range(n)]
                print(f"[NO QK in P1..P3] n={n} S={S} u*={u_star} B={B} adj={adj}")
        else:
            mx = max(qk_covs)
            if mx < p3_min_cov: p3_min_cov = mx
            if mx >= Fraction(1, 2): p3_ok += 1
            else:
                p3_low_cov += 1
                if p3_low_cov <= 2:
                    adj = [sum(1 << v for v in out[u]) for u in range(n)]
                    print(f"[LOW COV in P1..P3] n={n} mx={mx} S={S} u*={u_star} B={B} adj={adj}")

print(f"Delta(Gbar)<=3: non_qk={non_qk}, p3_ok={p3_ok}, p3_no_qk={p3_no_qk}, p3_low_cov={p3_low_cov}, min_cov={p3_min_cov}")
