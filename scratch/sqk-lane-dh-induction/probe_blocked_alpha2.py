#!/usr/bin/env python3
"""
Probe blocked alpha(D)<=2 digraphs with exact Fraction FH LP (primal + dual)
and exact DH solver to discover the universal proof mechanism.
"""
from fractions import Fraction
import random

def all_qks(n, out):
    all_mask = (1 << n) - 1
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_m[v] |= (1 << u)
    npp = [0] * n
    for v in range(n):
        s = out[v] | (1 << v)
        tmp = out[v]
        while tmp:
            w = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            s |= out[w]
        npp[v] = s

    qks = []
    def dfs(idx, q, forb, n2):
        if n2 == all_mask:
            qks.append(q)
        for v in range(idx, n):
            if (forb >> v) & 1:
                continue
            dfs(v + 1, q | (1 << v), forb | out[v] | in_m[v] | (1 << v), n2 | npp[v])
    dfs(0, 0, 0, 0)
    return qks

def closed_out(out, S):
    res = S
    tmp = S
    while tmp:
        v = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        res |= out[v]
    return res

def maximal_qk_covs(n, out):
    qks = all_qks(n, out)
    cov_to_q = {}
    for q in qks:
        c = closed_out(out, q)
        if c not in cov_to_q:
            cov_to_q[c] = q
    covs = sorted(cov_to_q.keys(), key=lambda m: (-m.bit_count(), -m))
    max_covs = []
    for m in covs:
        if not any((m & mm) == m for mm in max_covs):
            max_covs.append(m)
    return max_covs, cov_to_q

def exact_fh_lp(n, max_covs):
    dom = [[i for i, m in enumerate(max_covs) if (m >> x) & 1] for x in range(n)]
    assert all(len(d) > 0 for d in dom)

    var_names = [('t',)]
    mu_col = {}
    for x in range(n):
        for cid in dom[x]:
            mu_col[(x, cid)] = len(var_names)
            var_names.append(('mu', x, cid))
    pairs = [(x, y) for x in range(n) for y in range(x + 1, n)]
    P = len(pairs)
    slack_col = {}
    for pid, (x, y) in enumerate(pairs):
        slack_col[(x, y)] = len(var_names)
        var_names.append(('s', x, y))

    num_vars = len(var_names)
    num_rows = n + P
    T = [[Fraction(0) for _ in range(num_vars + 1)] for _ in range(num_rows + 1)]
    basis = [0] * num_rows

    for x in range(n):
        for cid in dom[x]:
            T[x][mu_col[(x, cid)]] = Fraction(1)
        T[x][num_vars] = Fraction(1)
        basis[x] = mu_col[(x, dom[x][0])]

    for pid, (x, y) in enumerate(pairs):
        r = n + pid
        T[r][0] = Fraction(1)
        T[r][slack_col[(x, y)]] = Fraction(1)
        for cid in dom[x]:
            if (max_covs[cid] >> y) & 1:
                T[r][mu_col[(x, cid)]] -= Fraction(1)
        for cid in dom[y]:
            if (max_covs[cid] >> x) & 1:
                T[r][mu_col[(y, cid)]] -= Fraction(1)
        basis[r] = slack_col[(x, y)]

    for pid, (x, y) in enumerate(pairs):
        r = n + pid
        for u in (x, y):
            bcol = basis[u]
            coeff = T[r][bcol]
            if coeff != 0:
                for j in range(num_vars + 1):
                    T[r][j] -= coeff * T[u][j]

    T[num_rows][0] = Fraction(-1)

    while True:
        enter = -1
        for j in range(num_vars):
            if T[num_rows][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(num_rows):
            a = T[r][enter]
            if a > 0:
                ratio = T[r][num_vars] / a
                if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP!"
        piv = T[leave][enter]
        row_l = T[leave]
        for j in range(num_vars + 1):
            row_l[j] /= piv
        for r in range(num_rows + 1):
            if r == leave:
                continue
            f = T[r][enter]
            if f != 0:
                row_r = T[r]
                for j in range(num_vars + 1):
                    row_r[j] -= f * row_l[j]
        basis[leave] = enter

    val = T[num_rows][num_vars]
    sol = [Fraction(0)] * num_vars
    for r in range(num_rows):
        sol[basis[r]] = T[r][num_vars]
    mu = {}
    for x in range(n):
        mu[x] = {}
        for cid in dom[x]:
            v = sol[mu_col[(x, cid)]]
            if v > 0:
                mu[x][max_covs[cid]] = v
    for x in range(n):
        assert sum(mu[x].values()) == 1
    min_pair = min(
        sum(v for m, v in mu[x].items() if (m >> y) & 1) +
        sum(v for m, v in mu[y].items() if (m >> x) & 1)
        for x, y in pairs
    )
    assert min_pair == val
    return val, mu

def is_alpha_le2(n, out):
    all_mask = (1 << n) - 1
    adj = [out[i] for i in range(n)]
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                adj[v] |= (1 << u)
    for i in range(n):
        ni = adj[i] | (1 << i)
        mi = all_mask & ~ni
        while mi:
            j = (mi & -mi).bit_length() - 1
            mi &= mi - 1
            if j <= i: continue
            nj = adj[j] | (1 << j)
            if (all_mask & ~(ni | nj)) != 0:
                return False
    return True

def blocked_info(n, out):
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_m[v] |= (1 << u)
    npp = [0] * n
    for v in range(n):
        s = out[v] | (1 << v)
        tmp = out[v]
        while tmp:
            w = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            s |= out[w]
        npp[v] = s
    blockers = [in_m[v] & ~npp[v] for v in range(n)]
    return blockers

def random_blocked_alpha2(n, rng):
    for _ in range(5000):
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    out[i] |= (1 << j)
                else:
                    out[j] |= (1 << i)
        for _ in range(n * 2):
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v: continue
            hu, hv = (out[u] >> v) & 1, (out[v] >> u) & 1
            out[u] &= ~(1 << v); out[v] &= ~(1 << u)
            if not is_alpha_le2(n, out):
                if hu: out[u] |= (1 << v)
                if hv: out[v] |= (1 << u)
        in_m = [0] * n
        for u in range(n):
            for v in range(n):
                if (out[u] >> v) & 1:
                    in_m[v] |= (1 << u)
        if any(in_m[v] == 0 for v in range(n)):
            continue
        indom = False
        for w in range(n):
            for v in range(n):
                if ((out[w] >> v) & 1) and ((in_m[w] & ~in_m[v]) == 0):
                    indom = True
                    break
            if indom: break
        if indom: continue
        bl = blocked_info(n, out)
        if any(b != 0 for b in bl):
            return out, bl
    return None, None

def main():
    rng = random.Random(2026)
    print("=== Probing blocked source-free in-dom-free alpha<=2 digraphs ===")
    outside_qk_cnt = 0
    all_blocked_cnt = 0
    for n in (6, 7, 8, 9):
        min_val = Fraction(999)
        found = 0
        for _ in range(25):
            out, bl = random_blocked_alpha2(n, rng)
            if out is None:
                continue
            found += 1
            qks = all_qks(n, out)
            union_q = 0
            for q in qks:
                union_q |= q
            outside = [v for v in range(n) if not ((union_q >> v) & 1)]
            if outside:
                outside_qk_cnt += 1
            if all(b != 0 for b in bl):
                all_blocked_cnt += 1
            max_covs, cov_to_q = maximal_qk_covs(n, out)
            val, mu = exact_fh_lp(n, max_covs)
            if val < min_val:
                min_val = val
            if outside and found <= 5:
                print(f"  n={n} outside_QK={outside} blocked={[v for v in range(n) if bl[v]]} val_FH={val}")
                for v in outside:
                    qs = [(bin(cov_to_q[m]), str(p)) for m, p in mu[v].items()]
                    print(f"    mu[{v}] uses QKs: {qs}")
        print(f"n={n}: found={found}, min exact val_FH={min_val}")
    print(f"Total with vertex outside union(Q(D)): {outside_qk_cnt}, all-blocked: {all_blocked_cnt}")

if __name__ == "__main__":
    main()
