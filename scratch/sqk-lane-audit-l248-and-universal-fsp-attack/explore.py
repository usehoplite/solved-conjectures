import random
from fractions import Fraction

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

def solve_fsp_mw(n, qks, iters=2000):
    m = len(qks)
    if m == 0:
        return -999.0, None, None
    sizes = [n - 2 * q.bit_count() for q, _ in qks]
    n1s = [n1 for _, n1 in qks]
    w = [1.0] * (n + 1)
    p_sum = [0.0] * m
    eta = 0.25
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
                lb = mask & -m if False else mask & -mask
                v = lb.bit_length() - 1
                val += 2.0 * w[v]
                mask ^= lb
            if val > best_val:
                best_val = val
                best_i = i
        p_sum[best_i] += 1.0
        step = eta / (1.0 + 0.002 * t)
        w[n] *= pow(2.718281828, -step * (sizes[best_i] / scale))
        mask = n1s[best_i]
        for v in range(n):
            val_v = 1.0 if (mask & (1 << v)) else -1.0
            w[v] *= pow(2.718281828, -step * val_v)
        sw = sum(w)
        w = [x / sw for x in w]
        if t % 200 == 0 or t == iters:
            inv_t = 1.0 / t
            e_size_slack = sum(p_sum[i] * sizes[i] for i in range(m)) * inv_t
            min_cov_slack = 1e9
            for v in range(n):
                bit = 1 << v
                cov = sum(p_sum[i] for i in range(m) if (n1s[i] & bit)) * inv_t
                if 2.0 * cov - 1.0 < min_cov_slack:
                    min_cov_slack = 2.0 * cov - 1.0
            cur_min = min(e_size_slack / scale, min_cov_slack)
            if cur_min > best_min:
                best_min = cur_min
                best_p = [x * inv_t for x in p_sum]
    return best_min, best_p, w

def make_graph(n, edges):
    out_mask = [0] * n
    in_mask = [0] * n
    for u, v in edges:
        if u != v:
            out_mask[u] |= (1 << v)
            in_mask[v] |= (1 << u)
    return out_mask, in_mask

def test_graph(name, n, edges):
    out_mask, in_mask = make_graph(n, edges)
    assert all(in_mask[v] != 0 for v in range(n)), f"{name} not SF"
    qks = all_qks(n, out_mask, in_mask)
    d2 = any((qks[i][0] & qks[j][0]) == 0 for i in range(len(qks)) for j in range(i+1, len(qks)))
    sp = any((qks[i][0] & qks[j][0]) == 0 and (qks[i][1] | qks[j][1]) == (1 << n) - 1
             for i in range(len(qks)) for j in range(i+1, len(qks)))
    margin, p, w = solve_fsp_mw(n, qks, iters=3000)
    e_size = sum(p[i] * qks[i][0].bit_count() for i in range(len(qks)))
    min_cov = min(sum(p[i] for i in range(len(qks)) if qks[i][1] & (1 << v)) for v in range(n))
    print(f"{name:22s}: n={n:2d} |QKs|={len(qks):4d} SP={str(sp):5s} D2={str(d2):5s} E|Q|={e_size:.4f}/{n/2:.1f} min_cov={min_cov:.4f} margin={margin:+.4f}")

e_p7 = [(i, (i+d)%7) for i in range(7) for d in (1,2,4)]
test_graph("Paley_P7", 7, e_p7)

e_c3c3 = []
for b in range(3):
    for i in range(3):
        e_c3c3.append((3*b + i, 3*b + (i+1)%3))
    nb = (b + 1) % 3
    for i in range(3):
        for j in range(3):
            e_c3c3.append((3*b + i, 3*nb + j))
test_graph("C3[C3,C3,C3]", 9, e_c3c3)

e_c2p7 = [(0,1),(1,0)] + [(2+i, 2+(i+d)%7) for i in range(7) for d in (1,2,4)]
for i in range(2):
    for j in range(7):
        e_c2p7.append((i, 2+j))
for j in range(7):
    e_c2p7.append((2+j, 9))
e_c2p7.append((9, 0))
test_graph("C2->(P7+v)", 10, e_c2p7)

e_d15 = [(i, (i+d)%7) for i in range(7) for d in (1,2,4)]
for i in range(7):
    e_d15.append((i, i+7))
    e_d15.append((i+7, 14))
e_d15.append((14, 0))
for i in range(1, 7):
    e_d15.append((i, 14))
test_graph("D15_SC", 15, e_d15)

e_t9 = [(i, (i+d)%9) for i in range(9) for d in (1,2,3,4)]
test_graph("Circulant_T9", 9, e_t9)
e_t11_p = [(i, (i+d)%11) for i in range(11) for d in (1,3,4,5,9)]
test_graph("Paley_T11", 11, e_t11_p)
e_t11_c = [(i, (i+d)%11) for i in range(11) for d in (1,2,3,4,5)]
test_graph("Circulant_T11", 11, e_t11_c)

def blowup(outer_n, outer_edges, parts):
    offs = []
    tot = 0
    for k, _ in parts:
        offs.append(tot)
        tot += k
    edges = []
    for idx, (k, pe) in enumerate(parts):
        o = offs[idx]
        for u, v in pe:
            edges.append((o + u, o + v))
    for a, b in outer_edges:
        oa, ka = offs[a], parts[a][0]
        ob, kb = offs[b], parts[b][0]
        for u in range(ka):
            for v in range(kb):
                edges.append((oa + u, ob + v))
    return tot, edges

c3_e = [(0,1),(1,2),(2,0)]
tot, ed = blowup(3, c3_e, [(7, e_p7), (3, c3_e), (3, c3_e)])
test_graph("C3[P7,C3,C3]", tot, ed)
tot, ed = blowup(3, c3_e, [(7, e_p7), (1, []), (1, [])])
test_graph("C3[P7,1,1]", tot, ed)
tot, ed = blowup(7, e_p7, [(3, c3_e)] + [(1, [])]*6)
test_graph("P7[C3,1..1]", tot, ed)

rng = random.Random(42)
min_m = 999.0
for trial in range(100):
    n = rng.randint(7, 11)
    p_edge = rng.uniform(0.15, 0.5)
    edges = []
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p_edge:
                edges.append((u, v))
    out_m, in_m = make_graph(n, edges)
    for v in range(n):
        if in_m[v] == 0:
            u = rng.choice([x for x in range(n) if x != v])
            edges.append((u, v))
            out_m[u] |= (1 << v)
            in_m[v] |= (1 << u)
    qks = all_qks(n, out_m, in_m)
    margin, _, _ = solve_fsp_mw(n, qks, iters=1000)
    if margin < min_m:
        min_m = margin
print(f"100 random SF digraphs (n=7..11): min FSP margin = {min_m:+.4f}")
