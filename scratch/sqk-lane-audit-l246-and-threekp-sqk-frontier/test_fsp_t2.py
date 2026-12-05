import random
from fractions import Fraction

def all_qks(n, adj):
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    all_mask = (1 << n) - 1
    qks = []
    def dfs(idx, cur, blocked):
        if idx == n:
            n1 = cur
            m = cur
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                n1 |= adj[v]
                m ^= lb
            n2 = n1
            m = n1 & ~cur
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                n2 |= adj[v]
                m ^= lb
            if n2 == all_mask:
                qks.append(cur)
            return
        dfs(idx + 1, cur, blocked)
        if not ((blocked >> idx) & 1):
            dfs(idx + 1, cur | (1 << idx), blocked | adj[idx] | in_adj[idx] | (1 << idx))
    dfs(0, 0, 0)
    return qks

def check_d15_sc():
    n = 15
    adj = [0] * n
    for i in range(7):
        for d in (1, 2, 4):
            adj[i] |= 1 << ((i + d) % 7)
        adj[i] |= 1 << (i + 7)
        adj[i + 7] |= 1 << 14
    adj[14] |= 1 << 0
    for i in range(1, 7):
        adj[i] |= 1 << 14

    for u in range(n):
        for v in range(n):
            assert not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1)), f"digon {u},{v}"
    for start in range(n):
        vis = 1 << start
        stack = [start]
        while stack:
            u = stack.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                stack.append(v)
                nxt ^= lb
        assert vis == (1 << n) - 1, f"Not SC from {start}"

    I = {0, 8, 9, 10, 11, 12, 13}
    U = {1, 2, 3, 7, 14}
    T = {4, 5, 6}
    assert len(I | U | T) == 15 and len(I) + len(U) + len(T) == 15
    for u in I:
        for v in I:
            assert not ((adj[u] >> v) & 1), "I not independent"
    def is_acyclic(S):
        S = list(S)
        indeg = {v: 0 for v in S}
        for u in S:
            for v in S:
                if (adj[u] >> v) & 1:
                    indeg[v] += 1
        q = [v for v in S if indeg[v] == 0]
        seen = 0
        while q:
            u = q.pop()
            seen += 1
            for v in S:
                if (adj[u] >> v) & 1:
                    indeg[v] -= 1
                    if indeg[v] == 0:
                        q.append(v)
        return seen == len(S)
    assert is_acyclic(U) and is_acyclic(T)

    qks = all_qks(n, adj)
    d2 = sum(1 for i in range(len(qks)) for j in range(i + 1, len(qks)) if (qks[i] & qks[j]) == 0)
    min_qk = min(bin(q).count('1') for q in qks)
    min_qks = [q for q in qks if bin(q).count('1') == 4]
    assert len(min_qks) == 7
    exp_size = sum(Fraction(bin(q).count('1'), 7) for q in min_qks)
    min_cov = min(
        sum(Fraction(1, 7) for q in min_qks if ((q >> v) & 1) or any(((adj[u] >> v) & 1) for u in range(n) if (q >> u) & 1))
        for v in range(n)
    )
    print(f"D15_SC: oriented=True SC=True (1,2)-dicol=True qks={len(qks)} d2_pairs={d2} min_qk={min_qk} FSP_E={exp_size} FSP_min_cov={min_cov}")
    assert d2 == 0 and exp_size <= Fraction(15, 2) and min_cov >= Fraction(1, 2)

def find_fsp_witness(n, adj, qks):
    m = len(qks)
    sizes = [bin(q).count('1') for q in qks]
    covs = []
    for q in qks:
        c = q
        tmp = q
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            c |= adj[v]
            tmp ^= lb
        covs.append(c)

    all_mask = (1 << n) - 1
    for i in range(m):
        for j in range(i + 1, m):
            if (qks[i] & qks[j]) == 0 and (covs[i] | covs[j]) == all_mask:
                return [(qks[i], Fraction(1, 2)), (qks[j], Fraction(1, 2))]

    small = [i for i in range(m) if 2 * sizes[i] <= n]
    if small:
        ok = True
        for v in range(n):
            cnt = sum(1 for i in small if (covs[i] >> v) & 1)
            if 2 * cnt < len(small):
                ok = False
                break
        if ok:
            return [(qks[i], Fraction(1, len(small))) for i in small]

    weights = [1.0] * (n + 1)
    counts = [0] * m
    total = 0
    cov_sum = [0] * n
    size_sum = 0
    for step in range(1, 600):
        best_i = 0
        best_score = -1e18
        for i in range(m):
            sc = weights[n] * (n - 2 * sizes[i])
            c = covs[i]
            for v in range(n):
                sc += weights[v] * (1.0 if ((c >> v) & 1) else -1.0)
            if sc > best_score:
                best_score = sc
                best_i = i
        counts[best_i] += 1
        total += 1
        size_sum += sizes[best_i]
        c = covs[best_i]
        for v in range(n):
            if (c >> v) & 1:
                cov_sum[v] += 1
        if 2 * size_sum <= n * total and all(2 * cov_sum[v] >= total for v in range(n)):
            return [(qks[i], Fraction(counts[i], total)) for i in range(m) if counts[i] > 0]
        eta = 0.25
        for v in range(n):
            margin = (1.0 if ((c >> v) & 1) else -1.0)
            weights[v] *= (2.718281828 ** (-eta * margin))
        weights[n] *= (2.718281828 ** (-eta * (n - 2 * sizes[best_i]) / max(1, n)))
        s = sum(weights)
        weights = [w / s for w in weights]
    return None

def test_500_non_sf_H():
    rng = random.Random(20261205)
    tested = 0
    fsp_pass = 0
    fsp_fail = 0
    d2_fail = 0
    for trial in range(5000):
        if tested >= 520:
            break
        n = rng.randint(7, 12)
        a = rng.randint(1, n // 2)
        b = rng.randint(a + 1, n - 1)
        adj = [0] * n
        p = rng.uniform(0.2, 0.65)
        for u in range(n):
            for v in range(n):
                if u == v: continue
                if u < a and v < a: continue
                if a <= u < b and a <= v < b and u > v: continue
                if u >= b and v >= b and u > v: continue
                if rng.random() < p:
                    adj[u] |= (1 << v)
        in_deg = [sum((adj[u] >> v) & 1 for u in range(n)) for v in range(n)]
        if any(d == 0 for d in in_deg):
            continue
        has_src_H = False
        for v in range(a, n):
            if all(not ((adj[u] >> v) & 1) for u in range(a, n)):
                has_src_H = True
                break
        if not has_src_H:
            continue
        tested += 1
        qks = all_qks(n, adj)
        if not any((qks[i] & qks[j]) == 0 for i in range(len(qks)) for j in range(i + 1, len(qks))):
            d2_fail += 1
        wit = find_fsp_witness(n, adj, qks)
        if wit is not None:
            assert sum(w for _, w in wit) == 1
            assert sum(w * bin(q).count('1') for q, w in wit) <= Fraction(n, 2)
            for v in range(n):
                prob = sum(w for q, w in wit if ((q >> v) & 1) or any(((adj[u] >> v) & 1) for u in range(n) if (q >> u) & 1))
                assert prob >= Fraction(1, 2)
            fsp_pass += 1
        else:
            fsp_fail += 1
    print(f"(1,2)-dicol SF with src(H)!=empty: tested={tested} FSP_pass={fsp_pass} FSP_fail={fsp_fail} d2_fail={d2_fail}")

if __name__ == "__main__":
    check_d15_sc()
    test_500_non_sf_H()
