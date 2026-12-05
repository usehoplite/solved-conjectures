import random
from fractions import Fraction

def make_graph(n, edges):
    out_mask = [0] * n
    in_mask = [0] * n
    for u, v in edges:
        if u != v:
            out_mask[u] |= (1 << v)
            in_mask[v] |= (1 << u)
    return out_mask, in_mask

def all_qks(n, out_mask, in_mask):
    full = (1 << n) - 1
    qks = []
    def bt(idx, cur_mask, forbidden_mask):
        if idx == n:
            n1 = cur_mask
            m = cur_mask
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                n1 |= out_mask[u]
                m ^= lb
            n2 = n1
            m = n1
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                n2 |= out_mask[u]
                m ^= lb
            if n2 == full:
                qks.append((cur_mask, n1))
            return
        bt(idx + 1, cur_mask, forbidden_mask)
        if not (forbidden_mask & (1 << idx)):
            bt(idx + 1, cur_mask | (1 << idx), forbidden_mask | out_mask[idx] | in_mask[idx] | (1 << idx))
    bt(0, 0, 0)
    return qks

def solve_fsp_mw(n, qks, iters=1500):
    m = len(qks)
    if m == 0:
        return -999.0, None
    sizes = [n - 2 * q.bit_count() for q, _ in qks]
    n1s = [n1 for _, n1 in qks]
    w = [1.0] * (n + 1)
    p_sum = [0.0] * m
    best_min = -1e9
    best_p = None
    scale = max(1.0, float(n))
    for t in range(1, iters + 1):
        w_sum_cov = sum(w[:n])
        wn = w[n]
        best_i = 0
        best_val = -1e18
        for i in range(m):
            val = wn * (sizes[i] / scale) - w_sum_cov
            mask = n1s[i]
            while mask:
                lb = mask & -mask
                v = lb.bit_length() - 1
                val += 2.0 * w[v]
                mask ^= lb
            if val > best_val:
                best_val = val
                best_i = i
        p_sum[best_i] += 1.0
        step = 0.35 / (t ** 0.5)
        w[n] *= pow(2.718281828, -step * (sizes[best_i] / scale))
        mask = n1s[best_i]
        for v in range(n):
            val_v = 1.0 if (mask & (1 << v)) else -1.0
            w[v] *= pow(2.718281828, -step * val_v)
        sw = sum(w)
        w = [x / sw for x in w]
        if t % 300 == 0 or t == iters:
            inv_t = 1.0 / t
            e_sz = sum(p_sum[i] * sizes[i] for i in range(m)) * inv_t / scale
            min_cov_s = min(2.0 * sum(p_sum[i] for i in range(m) if (n1s[i] & (1 << v))) * inv_t - 1.0 for v in range(n))
            cm = min(e_sz, min_cov_s)
            if cm > best_min:
                best_min = cm
                best_p = [x * inv_t for x in p_sum]
    return best_min, best_p

def check_alpha2_random(trials=150):
    rng = random.Random(777)
    min_margin = 999.0
    min_cov_overall = 999.0
    for t in range(trials):
        n = rng.randint(6, 11)
        k = rng.randint(2, n - 2)
        edges = []
        for grp in (range(0, k), range(k, n)):
            g = list(grp)
            for i in range(len(g)):
                for j in range(i + 1, len(g)):
                    r = rng.random()
                    if r < 0.45:
                        edges.append((g[i], g[j]))
                    elif r < 0.90:
                        edges.append((g[j], g[i]))
                    else:
                        edges.append((g[i], g[j]))
                        edges.append((g[j], g[i]))
        for u in range(0, k):
            for v in range(k, n):
                if rng.random() < 0.25:
                    edges.append((u, v))
                if rng.random() < 0.25:
                    edges.append((v, u))
        out_m, in_m = make_graph(n, edges)
        for v in range(n):
            if in_m[v] == 0:
                u = rng.choice([x for x in range(n) if x != v])
                out_m[u] |= 1 << v
                in_m[v] |= 1 << u
        qks = all_qks(n, out_m, in_m)
        m, p = solve_fsp_mw(n, qks, 1200)
        mc = min(sum(p[i] for i in range(len(qks)) if qks[i][1] & (1 << v)) for v in range(n))
        min_margin = min(min_margin, m)
        min_cov_overall = min(min_cov_overall, mc)
    print(f"alpha<=2 ({trials} trials, n=6..11): min_margin={min_margin:+.4f}, min_cov={min_cov_overall:.4f}")

def check_single_vertex_plus_twokp_with_sources(trials=150):
    rng = random.Random(888)
    min_margin = 999.0
    no_d2 = 0
    no_sp = 0
    for t in range(trials):
        n = rng.randint(6, 11)
        a_sz = rng.randint(2, n - 3)
        A = list(range(1, 1 + a_sz))
        B = list(range(1 + a_sz, n))
        num_src = rng.randint(1, min(3, n - 3))
        S0 = set(rng.sample(range(1, n), num_src))
        edges = []
        for grp in (A, B):
            for i in range(len(grp)):
                for j in range(i + 1, len(grp)):
                    u, v = grp[i], grp[j]
                    if v not in S0 and rng.random() < 0.6:
                        edges.append((u, v))
        for u in A:
            for v in B:
                if v not in S0 and rng.random() < 0.45:
                    edges.append((u, v))
                if u not in S0 and rng.random() < 0.45:
                    edges.append((v, u))
        for s in S0:
            edges.append((0, s))
        for u in range(1, n):
            if u not in S0 and rng.random() < 0.3:
                edges.append((0, u))
            if rng.random() < 0.35:
                edges.append((u, 0))
        out_m, in_m = make_graph(n, edges)
        if in_m[0] == 0:
            u = rng.choice(range(1, n))
            out_m[u] |= 1 << 0
            in_m[0] |= 1 << u
        for v in range(1, n):
            if in_m[v] == 0:
                out_m[0] |= 1 << v
                in_m[v] |= 1 << 0
        qks = all_qks(n, out_m, in_m)
        d2 = any((qks[i][0] & qks[j][0]) == 0 for i in range(len(qks)) for j in range(i+1, len(qks)))
        sp = any((qks[i][0] & qks[j][0]) == 0 and (qks[i][1] | qks[j][1]) == (1 << n) - 1
                 for i in range(len(qks)) for j in range(i+1, len(qks)))
        if not d2: no_d2 += 1
        if not sp: no_sp += 1
        m, _ = solve_fsp_mw(n, qks, 1200)
        min_margin = min(min_margin, m)
    print(f"{{v}}+Two-KP(src!=empty) ({trials} trials, n=6..11): no_SP={no_sp}, no_D2={no_d2}, min_FSP_margin={min_margin:+.4f}")

check_alpha2_random()
check_single_vertex_plus_twokp_with_sources()
