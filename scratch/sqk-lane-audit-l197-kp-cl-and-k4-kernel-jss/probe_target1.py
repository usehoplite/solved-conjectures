import random
from fractions import Fraction

def is_indep(adj, S):
    for u in S:
        for v in S:
            if u != v and (adj[u] >> v) & 1:
                return False
    return True

def n_plus_closed(adj, S):
    m = 0
    for u in S:
        m |= (1 << u) | adj[u]
    return m

def is_qk(adj, n, S):
    if not is_indep(adj, S):
        return False
    m1 = n_plus_closed(adj, S)
    m2 = m1
    for u in range(n):
        if (m1 >> u) & 1:
            m2 |= adj[u]
    return m2 == (1 << n) - 1

def all_qks(adj, n):
    res = []
    def bt(idx, cur):
        if idx == n:
            if is_qk(adj, n, cur):
                res.append(tuple(cur))
            return
        bt(idx + 1, cur)
        ok = True
        for u in cur:
            if ((adj[u] >> idx) & 1) or ((adj[idx] >> u) & 1):
                ok = False
                break
        if ok:
            bt(idx + 1, cur + [idx])
    bt(0, [])
    return res

def find_cl_qk(adj, verts):
    if not verts:
        return []
    v = verts[0]
    rest = [u for u in verts[1:] if not ((adj[v] >> u) & 1)]
    Q = find_cl_qk(adj, rest)
    if any((adj[q] >> v) & 1 for q in Q):
        return Q
    return Q + [v]

def find_out_kernel(adj, verts):
    k = len(verts)
    if k == 0:
        return []
    vset = 0
    for u in verts:
        vset |= (1 << u)
    for mask in range(1, 1 << k):
        S = [verts[i] for i in range(k) if (mask >> i) & 1]
        if not is_indep(adj, S):
            continue
        cov = 0
        for u in S:
            cov |= (1 << u) | adj[u]
        if (cov & vset) == vset:
            return S
    return None

def is_1okp(adj, verts):
    k = len(verts)
    for mask in range(1, 1 << k):
        sub = [verts[i] for i in range(k) if (mask >> i) & 1]
        if find_out_kernel(adj, sub) is None:
            return False
    return True

def kp_cl(adj, n, H, subverts=None):
    if subverts is None:
        subverts = list(range(n))
    vset = set(subverts)
    Hset = set(H)
    assert Hset <= vset
    nh_closed = set(H)
    for h in H:
        for u in subverts:
            if (adj[h] >> u) & 1:
                nh_closed.add(u)
    S = [u for u in subverts if u not in nh_closed]
    QS = find_cl_qk(adj, S)
    nplus_QS = set()
    for q in QS:
        for u in subverts:
            if (adj[q] >> u) & 1:
                nplus_QS.add(u)
    Hp = [h for h in H if h not in nplus_QS]
    KHp = find_out_kernel(adj, Hp)
    assert KHp is not None, "H is not 1-OKP!"
    Q = QS + KHp
    assert is_indep(adj, Q)
    nh_only = nh_closed - Hset
    assert not (set(Q) & nh_only)
    m1 = 0
    for q in Q:
        m1 |= (1 << q) | adj[q]
    m2 = m1
    for u in subverts:
        if (m1 >> u) & 1:
            m2 |= adj[u]
    for u in subverts:
        assert (m2 >> u) & 1
    for h in H:
        assert (m1 >> h) & 1
    return Q

def solve_k3_strong_p(adj, n, K):
    A = [[u for u in range(n) if (adj[u] >> k) & 1] for k in K]
    for Ai in A:
        assert len(Ai) > 0, "Not source-free!"
    for i in range(3):
        for j in range(i+1, 3):
            inter = set(A[i]) & set(A[j])
            if inter:
                a = next(iter(inter))
                l = 3 - i - j
                H = list({a, A[l][0]})
                Q2 = kp_cl(adj, n, H)
                return K, Q2, "overlap"
    for a1 in A[0]:
        for a2 in A[1]:
            for a3 in A[2]:
                H = [a1, a2, a3]
                if is_1okp(adj, H):
                    Q2 = kp_cl(adj, n, H)
                    return K, Q2, "1okp_triple"
    if (adj[A[0][0]] >> A[1][0]) & 1:
        order = [0, 1, 2]
    else:
        order = [0, 2, 1]
    K_ord = [K[i] for i in order]
    A_ord = [A[i] for i in order]
    for i in range(3):
        ni = (i + 1) % 3
        for u in A_ord[i]:
            for v in A_ord[ni]:
                assert ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1)

    def build_Q_single(ell):
        k_l = K_ord[ell]
        i1 = (ell + 1) % 3
        i2 = (ell + 2) % 3
        np_kl = set(u for u in range(n) if u == k_l or ((adj[k_l] >> u) & 1))
        a1_out = [a for a in A_ord[i1] if a not in np_kl]
        a2_out = [a for a in A_ord[i2] if a not in np_kl]
        if a1_out and a2_out:
            V3 = [u for u in range(n) if u not in np_kl]
            Qp = kp_cl(adj, n, [a1_out[0], a2_out[0]], V3)
            return [k_l] + Qp
        elif not a1_out and not a2_out:
            npp = set(np_kl)
            for u in list(np_kl):
                for v in range(n):
                    if (adj[u] >> v) & 1:
                        npp.add(v)
            W3 = [u for u in range(n) if u not in npp]
            Qp = find_cl_qk(adj, W3)
            return [k_l] + Qp
        elif not a1_out and a2_out:
            V3p = [u for u in range(n) if u not in np_kl and u != K_ord[i1]]
            Qp = kp_cl(adj, n, [a2_out[0]], V3p)
            return [k_l] + Qp
        else:
            ban = np_kl | {K_ord[i2]} | set(A_ord[ell])
            V3pp = [u for u in range(n) if u not in ban]
            Qp = kp_cl(adj, n, [a1_out[0]], V3pp)
            return [k_l] + Qp

    def try_build_Q_pair(i):
        i1 = i
        i2 = (i + 1) % 3
        i3 = (i + 2) % 3
        pair_K = {K_ord[i1], K_ord[i2]}
        np_pair = set(pair_K)
        for k in pair_K:
            for u in range(n):
                if (adj[k] >> u) & 1:
                    np_pair.add(u)
        a1_in = any(a in np_pair for a in A_ord[i1])
        a2_all_in = all(a in np_pair for a in A_ord[i2])
        a3_in = any(a in np_pair for a in A_ord[i3])
        a3_out = [a for a in A_ord[i3] if a not in np_pair]
        if a2_all_in:
            if a3_out:
                V12 = [u for u in range(n) if u not in np_pair]
                Qp = kp_cl(adj, n, [a3_out[0]], V12)
                return list(pair_K) + Qp
            else:
                npp = set(np_pair)
                for u in list(np_pair):
                    for v in range(n):
                        if (adj[u] >> v) & 1:
                            npp.add(v)
                W12 = [u for u in range(n) if u not in npp]
                Qp = find_cl_qk(adj, W12)
                return list(pair_K) + Qp
        elif a1_in and a3_in:
            npp = set(np_pair)
            for u in list(np_pair):
                for v in range(n):
                    if (adj[u] >> v) & 1:
                        npp.add(v)
            W12 = [u for u in range(n) if u not in npp]
            Qp = find_cl_qk(adj, W12)
            return list(pair_K) + Qp
        return None

    for i in range(3):
        Q1 = try_build_Q_pair(i)
        if Q1 is not None:
            Q2 = build_Q_single((i + 2) % 3)
            return Q1, Q2, "kernel_split"
    raise RuntimeError("Failed to find kernel split!")

rng = random.Random(200)
for trial in range(1200):
    n = rng.randint(4, 12)
    p = rng.choice([0.15, 0.3, 0.5, 0.7])
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p:
                adj[u] |= (1 << v)
    if trial % 4 == 0:
        adj[0] = 0
    if trial % 4 == 1:
        for u in range(n):
            adj[u] &= ~(1 << (n-1))
    if trial % 4 == 2 and n >= 4:
        mid = n // 2
        for u in range(mid):
            for v in range(mid, n):
                adj[u] &= ~(1 << v)
                adj[v] &= ~(1 << u)
    h_size = rng.randint(1, min(5, n))
    cand = rng.sample(range(n), h_size)
    while cand and not is_1okp(adj, cand):
        cand.pop()
    kp_cl(adj, n, cand)
print("Target 1.1 KP-CL: 1200/1200 PASS")

counts = {"overlap": 0, "1okp_triple": 0, "kernel_split": 0}
for trial in range(1500):
    forced = (trial >= 750)
    n = rng.randint(6, 13)
    K = [0, 1, 2]
    adj = [0] * n
    if not forced:
        for u in range(3, n):
            k_in = rng.sample(K, rng.randint(1, 3))
            for k in k_in:
                adj[k] |= (1 << u)
            for k in K:
                if rng.random() < 0.35:
                    adj[u] |= (1 << k)
            for v in range(3, n):
                if u != v and rng.random() < 0.4:
                    adj[u] |= (1 << v)
        for k in K:
            if not any((adj[u] >> k) & 1 for u in range(3, n)):
                u = rng.randint(3, n - 1)
                adj[u] |= (1 << k)
    else:
        s0 = rng.randint(1, max(1, (n - 3) // 3))
        s1 = rng.randint(1, max(1, (n - 3 - s0) // 2))
        s2 = rng.randint(1, max(1, n - 3 - s0 - s1))
        A0 = list(range(3, 3 + s0))
        A1 = list(range(3 + s0, 3 + s0 + s1))
        A2 = list(range(3 + s0 + s1, 3 + s0 + s1 + s2))
        R = list(range(3 + s0 + s1 + s2, n))
        As = [A0, A1, A2]
        for i in range(3):
            for u in As[i]:
                adj[u] |= (1 << i)
                for v in As[(i + 1) % 3]:
                    adj[u] |= (1 << v)
                for v in As[i]:
                    if u != v and rng.random() < 0.4:
                        adj[u] |= (1 << v)
                k_in = rng.sample(K, rng.randint(1, 3))
                for k in k_in:
                    adj[k] |= (1 << u)
        for x in R:
            k_in = rng.sample(K, rng.randint(1, 3))
            for k in k_in:
                adj[k] |= (1 << x)
            if trial % 5 != 0:
                for y in range(3, n):
                    if x != y and rng.random() < 0.45:
                        adj[x] |= (1 << y)
                    if x != y and rng.random() < 0.45:
                        adj[y] |= (1 << x)
    Q1, Q2, mode = solve_k3_strong_p(adj, n, K)
    assert is_qk(adj, n, Q1), f"Q1 not QK in trial {trial}"
    assert is_qk(adj, n, Q2), f"Q2 not QK in trial {trial}"
    assert not (set(Q1) & set(Q2)), f"Not disjoint in trial {trial}"
    assert (n_plus_closed(adj, Q1) | n_plus_closed(adj, Q2)) == (1 << n) - 1, f"Not covering in trial {trial}"
    counts[mode] += 1

print(f"Target 1.2 Universal |K|=3 Strong P: 1500/1500 PASS ({counts})")

d4 = [0]*4
for u, v in [(0,1), (1,2), (2,3), (3,0), (3,1)]:
    d4[u] |= (1 << v)
print("D4 QKs:", all_qks(d4, 4))
for v in range(4):
    sub = [u for u in range(4) if u != v]
    print(f"  D4 - {{{v}}} 1-OKP? {is_1okp(d4, sub)}")
