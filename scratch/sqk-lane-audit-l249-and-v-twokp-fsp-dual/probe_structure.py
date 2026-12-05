import random
from fractions import Fraction
from explore import all_qks, is_sf, solve_fsp_exact, make_v_plus_twokp

def has_strong_p(n, adj, qks=None):
    if qks is None:
        qks = all_qks(n, adj)
    full = (1 << n) - 1
    cov1 = []
    sizes = []
    for q in qks:
        c = q
        tmp = q
        sz = 0
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            c |= adj[u]
            sz += 1
            tmp ^= lsb
        cov1.append(c)
        sizes.append(sz)
    m = len(qks)
    for i in range(m):
        for j in range(i, m):
            if sizes[i] + sizes[j] <= n and (cov1[i] | cov1[j]) == full:
                return True, (qks[i], qks[j])
    return False, None

def is_okp_mask(n, adj, mask):
    verts = [i for i in range(n) if (mask >> i) & 1]
    k = len(verts)
    if k <= 2:
        return True
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if (adj[u] >> v) & 1:
                sub_adj[i] |= (1 << j)
    sub_both = [0] * k
    for i in range(k):
        for j in range(k):
            if ((sub_adj[i] >> j) & 1) or ((sub_adj[j] >> i) & 1):
                sub_both[i] |= (1 << j)
        sub_both[i] |= (1 << i)
    indep = [0]
    for i in range(k):
        new_ind = []
        for s in indep:
            if (s & sub_both[i]) == 0:
                new_ind.append(s | (1 << i))
        indep.extend(new_ind)
    has_kern = [False] * (1 << k)
    for K in indep:
        if K == 0:
            continue
        dom = K
        tmp = K
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            dom |= sub_adj[u]
            tmp ^= lsb
        extra = dom & ~K
        s = extra
        while True:
            has_kern[K | s] = True
            if s == 0:
                break
            s = (s - 1) & extra
    return all(has_kern[1:])

def is_two_kp(n, adj):
    full = (1 << n) - 1
    # Fix vertex 0 in part A to halve search
    okp_cache = {}
    def okp(m):
        if m not in okp_cache:
            okp_cache[m] = is_okp_mask(n, adj, m)
        return okp_cache[m]
    for mask in range(1, 1 << (n - 1)):
        a = (mask << 1) | 1
        b = full ^ a
        if okp(a) and okp(b):
            return True, (a, b)
    # Also check a = 1, b = full ^ 1 (already covered when mask=0)
    if okp(1) and okp(full ^ 1):
        return True, (1, full ^ 1)
    return False, None

def probe_n7_non_twokp():
    print("=== Probing random n=7 SF digraphs (delta^-, delta^+ >= 2) for non-Two-KP and non-Strong-P ===")
    rng = random.Random(777)
    non_2kp = 0
    non_sp = 0
    non_semi_non_sp = 0
    min_t = Fraction(1)
    for trial in range(500):
        adj = [0] * 7
        p = rng.uniform(0.3, 0.65)
        ori = rng.random() < 0.6
        for i in range(7):
            for j in range(i + 1, 7):
                if ori:
                    r = rng.random()
                    if r < p:
                        adj[i] |= (1 << j)
                    elif r < 2 * p:
                        adj[j] |= (1 << i)
                else:
                    if rng.random() < p:
                        adj[i] |= (1 << j)
                    if rng.random() < p:
                        adj[j] |= (1 << i)
        # Check delta^-, delta^+ >= 2
        in_d = [0] * 7
        out_d = [bin(adj[i]).count('1') for i in range(7)]
        for u in range(7):
            for v in range(7):
                if (adj[u] >> v) & 1:
                    in_d[v] += 1
        if min(in_d) < 2 or min(out_d) < 2:
            continue
        twokp, _ = is_two_kp(7, adj)
        if not twokp:
            non_2kp += 1
            sp, _ = has_strong_p(7, adj)
            if not sp:
                non_sp += 1
                # Check if semicomplete
                semi = all(((adj[i] >> j) & 1) or ((adj[j] >> i) & 1) for i in range(7) for j in range(i+1, 7))
                if not semi:
                    non_semi_non_sp += 1
                    t, sol = solve_fsp_exact(7, adj)
                    if t < min_t:
                        min_t = t
                    if non_semi_non_sp <= 3:
                        print(f"  Non-semi non-SP n=7! t_opt={t}, |supp|={len(sol)}, adj={adj}")
    print(f"Summary: non_2kp={non_2kp}, non_sp={non_sp}, non_semi_non_sp={non_semi_non_sp}, min_t={min_t}")

def probe_d0_non_sp():
    print("\n=== Searching for non-Strong-P D_0 = {v} u H* (n=7,8,9) ===")
    rng = random.Random(2027)
    non_sp_cnt = 0
    min_t = Fraction(1)
    for n in [7, 8, 9]:
        for _ in range(120):
            adj = make_v_plus_twokp(n, rng, require_H_sf=True)
            if adj is None:
                continue
            sp, _ = has_strong_p(n, adj)
            if not sp:
                non_sp_cnt += 1
                t, sol = solve_fsp_exact(n, adj)
                if t < min_t:
                    min_t = t
                if non_sp_cnt <= 5:
                    semi = all(((adj[i] >> j) & 1) or ((adj[j] >> i) & 1) for i in range(n) for j in range(i+1, n))
                    print(f"  Non-SP D_0 (n={n}, semi={semi}): t_opt={t}, |supp|={len(sol)}, qks={[bin(q) for q in sol]}")
    print(f"Total non-SP D_0 found out of 360: {non_sp_cnt}, min_t={min_t}")

if __name__ == '__main__':
    probe_n7_non_twokp()
    probe_d0_non_sp()
