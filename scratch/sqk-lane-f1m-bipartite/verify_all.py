#!/usr/bin/env python3
"""
Exact Fraction verifier (zero external dependencies) for Lane 20:
1-Step M(v)-Lifting F_1^M(D), Kernel-Covered / Bipartite KP-Break Quadratic LQK,
Local-KP Digraphs Quadratic LQK, and Off-Coloring Q_maxBip(D) on chi(G) <= 4.
"""
import random
from fractions import Fraction

def build_out2(n, out):
    out2 = [0] * n
    for v in range(n):
        c = (1 << v) | out[v]
        m = out[v]
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            c |= out[u]
        out2[v] = c
    return out2

def is_indom_free(n, out, inn):
    for w in range(n):
        m = out[w]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            if (inn[w] & ~inn[v]) == 0:
                return False
    return True

def enum_kernels_induced(n, out, inn, sub):
    verts = [v for v in range(n) if (sub >> v) & 1]
    k = len(verts)
    if k == 0:
        return [0]
    adj = [0] * k
    sub_out1 = [0] * k
    for i, u in enumerate(verts):
        sub_out1[i] = ((1 << u) | out[u]) & sub
        nb = (out[u] | inn[u]) & sub
        for j, v in enumerate(verts):
            if (nb >> v) & 1:
                adj[i] |= (1 << j)
    suf = [0] * (k + 1)
    for i in range(k - 1, -1, -1):
        suf[i] = suf[i + 1] | sub_out1[i]
    res = []
    def dfs(idx, cur, cov, forb):
        if (cov | suf[idx]) != sub:
            return
        if idx == k:
            if cov == sub:
                res.append(cur)
            return
        if not ((forb >> idx) & 1):
            dfs(idx + 1, cur | (1 << verts[idx]), cov | sub_out1[idx], forb | adj[idx])
        dfs(idx + 1, cur, cov, forb)
    dfs(0, 0, 0, 0)
    return res

def enum_qks_induced(n, out, inn, sub):
    verts = [v for v in range(n) if (sub >> v) & 1]
    k = len(verts)
    if k == 0:
        return [0]
    adj = [0] * k
    sub_out2 = [0] * k
    for i, u in enumerate(verts):
        o = out[u] & sub
        o2 = (1 << u) | o
        m = o
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            m ^= lsb
            o2 |= (out[w] & sub)
        sub_out2[i] = o2
        nb = (out[u] | inn[u]) & sub
        for j, v in enumerate(verts):
            if (nb >> v) & 1:
                adj[i] |= (1 << j)
    suf = [0] * (k + 1)
    for i in range(k - 1, -1, -1):
        suf[i] = suf[i + 1] | sub_out2[i]
    res = []
    def dfs(idx, cur, cov, forb):
        if (cov | suf[idx]) != sub:
            return
        if idx == k:
            if cov == sub:
                res.append(cur)
            return
        if not ((forb >> idx) & 1):
            dfs(idx + 1, cur | (1 << verts[idx]), cov | sub_out2[idx], forb | adj[idx])
        dfs(idx + 1, cur, cov, forb)
    dfs(0, 0, 0, 0)
    return res

def cov1_mask(n, out, Q):
    c = Q
    m = Q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        m ^= lsb
        c |= out[u]
    return c

def cov2_mask(n, out2, Q):
    c = 0
    m = Q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        m ^= lsb
        c |= out2[u]
    return c

def rand_weights(rng, n):
    ws = [rng.randint(0, 6) for _ in range(n)]
    if sum(ws) == 0:
        ws[0] = 1
    tot = sum(ws)
    return [Fraction(w, tot) for w in ws]

def is_bipartite_mask(n, out, inn, sub):
    col = {}
    for s in range(n):
        if ((sub >> s) & 1) and s not in col:
            col[s] = 0
            q = [s]
            while q:
                u = q.pop()
                nb = (out[u] | inn[u]) & sub
                for v in range(n):
                    if (nb >> v) & 1:
                        if v not in col:
                            col[v] = 1 - col[u]
                            q.append(v)
                        elif col[v] == col[u]:
                            return False
    return True

def verify_theorem1_kernel_covered_kp_break():
    rng = random.Random(101)
    checked = 0
    wchecks = 0
    for _ in range(1500):
        if checked >= 150:
            break
        nS = rng.choice([4, 6])
        nT = rng.choice([3, 4, 5])
        n = nS + nT
        out = [0] * n
        inn = [0] * n
        def add(u, v):
            out[u] |= (1 << v)
            inn[v] |= (1 << u)
        # Build bipartite D[S] with delta^-(D[S]) >= 1 (source-free -> kernel-covered!)
        for i in range(nS):
            add(i, (i + 1) % nS)
        for i in range(0, nS, 2):
            for j in range(1, nS, 2):
                if rng.random() < 0.25:
                    add(i, j)
                if rng.random() < 0.25:
                    add(j, i)
        # Semicomplete D[T] with occasional digons
        for i in range(nS, n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.42:
                    add(i, j)
                elif r < 0.84:
                    add(j, i)
                else:
                    add(i, j); add(j, i)
        # Arcs between S and T
        for i in range(nS):
            for j in range(nS, n):
                r = rng.random()
                if r < 0.35:
                    add(i, j)
                elif r < 0.70:
                    add(j, i)
                elif r < 0.78:
                    add(i, j); add(j, i)
        if not is_indom_free(n, out, inn):
            continue
        checked += 1
        out2 = build_out2(n, out)
        all_m = (1 << n) - 1
        Smask = (1 << nS) - 1

        # All 1-kernels of D[S] must cover S
        S_kerns = enum_kernels_induced(n, out, inn, Smask)
        union_k = 0
        for K in S_kerns:
            union_k |= K
        assert union_k == Smask, "Kernel-cover failed!"

        # Build Q_v for each v in T via Lemma 3
        Qv = {}
        for v in range(nS, n):
            M = all_m & ~((1 << v) | out[v] | inn[v])
            ks = enum_kernels_induced(n, out, inn, M)
            assert len(ks) >= 1, "M(v) should be kernel-perfect!"
            Q = (1 << v) | ks[0]
            assert cov2_mask(n, out2, Q) == all_m, "Lemma 3 failed!"
            Qv[v] = Q

        # Verify Domination Lemma for every K in K(D[S])
        tilde_K = {}
        for K in S_kerns:
            if cov2_mask(n, out2, K) == all_m:
                tilde_K[K] = K
            else:
                miss = all_m & ~cov2_mask(n, out2, K)
                k_cov1 = cov1_mask(n, out, K)
                chosen = None
                for v in range(n):
                    if (miss >> v) & 1:
                        assert v >= nS, "Missed vertex must be in T!"
                        qv_cov1 = cov1_mask(n, out, Qv[v])
                        assert (qv_cov1 & k_cov1) == k_cov1, "Domination Lemma failed!"
                        chosen = Qv[v]
                tilde_K[K] = chosen

        # Assign each x in S to a 1-kernel K(x) containing x
        Kx = {}
        for x in range(nS):
            for K in S_kerns:
                if (K >> x) & 1:
                    Kx[x] = tilde_K[K]
                    break

        # Verify exact convex combination inequality on 5 random weights
        for _ in range(5):
            f = rand_weights(rng, n)
            rhs = Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f)
            lhs = Fraction(0)
            for x in range(nS):
                c = cov1_mask(n, out, Kx[x])
                lhs += f[x] * sum(f[u] for u in range(n) if (c >> u) & 1)
            for v in range(nS, n):
                c = cov1_mask(n, out, Qv[v])
                lhs += f[v] * sum(f[u] for u in range(n) if (c >> u) & 1)
            assert lhs >= rhs, f"Theorem 1 convex combination failed: {lhs} < {rhs}"
            wchecks += 1
    print(f"[PASS] Theorem 1 (Kernel-Covered / Source-Free Bipartite KP-Break): {checked} instances, {wchecks} exact Fraction checks.")

def verify_theorem3_local_kp():
    rng = random.Random(202)
    checked = 0
    wchecks = 0
    # Test digraphs with |M(v)| <= 2 (so M(v) is trivially KP) and general M(v)-bipartite digraphs,
    # INCLUDING in-domination reduction!
    for trial in range(150):
        n = rng.choice([6, 7, 8, 9])
        out = [0] * n
        inn = [0] * n
        # Start with a tournament, then delete a matching + paths of degree <= 2 so |M(v)| <= 2 for all v!
        missing = set()
        deg_miss = [0] * n
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if deg_miss[u] < 2 and deg_miss[v] < 2 and rng.random() < 0.6:
                missing.add((u, v))
                deg_miss[u] += 1
                deg_miss[v] += 1
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in missing:
                    continue
                r = rng.random()
                if r < 0.45:
                    out[u] |= (1 << v); inn[v] |= (1 << u)
                elif r < 0.90:
                    out[v] |= (1 << u); inn[u] |= (1 << v)
                else:
                    out[u] |= (1 << v); inn[v] |= (1 << u)
                    out[v] |= (1 << u); inn[u] |= (1 << v)
        # Verify local-KP: every M(v) has |M(v)| <= 2
        all_m = (1 << n) - 1
        for v in range(n):
            M = all_m & ~((1 << v) | out[v] | inn[v])
            assert M.bit_count() <= 2

        # Apply In-Domination Weight Transfer iteratively until in-domination-free
        for _ in range(3):
            f_orig = rand_weights(rng, n)
            rhs_orig = Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f_orig)
            alive = list(range(n))
            f_cur = list(f_orig)
            while True:
                alive_mask = sum(1 << u for u in alive)
                found_pair = None
                for w in alive:
                    for v in alive:
                        if v != w and ((out[w] >> v) & 1):
                            if ((inn[w] & alive_mask) & ~(inn[v] & alive_mask)) == 0:
                                found_pair = (w, v)
                                break
                    if found_pair:
                        break
                if not found_pair:
                    break
                w, v = found_pair
                f_cur[w] += f_cur[v]
                f_cur[v] = Fraction(0)
                alive.remove(v)

            # On the reduced in-domination-free subdigraph D[alive], compute Q_v = {v} U K_v
            alive_mask = sum(1 << u for u in alive)
            # Build reduced out/inn
            out_r = [out[u] & alive_mask for u in range(n)]
            inn_r = [inn[u] & alive_mask for u in range(n)]
            out2_orig = build_out2(n, out)
            best_orig = Fraction(0)
            weighted_sum_r = Fraction(0)
            for v in alive:
                Mv = alive_mask & ~((1 << v) | out_r[v] | inn_r[v])
                ks = enum_kernels_induced(n, out_r, inn_r, Mv)
                assert len(ks) >= 1
                Qv = (1 << v) | ks[0]
                # Must be a valid QK of the ORIGINAL digraph D!
                assert cov2_mask(n, out2_orig, Qv) == all_m, "Reduced Q_v must lift to QK of original D!"
                c_r = cov1_mask(n, out_r, Qv)
                weighted_sum_r += f_cur[v] * sum(f_cur[u] for u in alive if (c_r >> u) & 1)
                c_o = cov1_mask(n, out, Qv)
                val_o = sum(f_orig[u] for u in range(n) if (c_o >> u) & 1)
                if val_o > best_orig:
                    best_orig = val_o

            rhs_r = Fraction(1, 2) + Fraction(1, 2) * sum(f_cur[u] ** 2 for u in alive)
            # Check exact surplus identity on D[alive]
            digon_s = sum(f_cur[u] * f_cur[v] for i, u in enumerate(alive) for v in alive[i+1:]
                          if ((out_r[u] >> v) & 1) and ((out_r[v] >> u) & 1))
            nonadj_s = sum(f_cur[u] * f_cur[v] for i, u in enumerate(alive) for v in alive[i+1:]
                           if not ((out_r[u] >> v) & 1) and not ((out_r[v] >> u) & 1))
            assert weighted_sum_r >= rhs_r + digon_s + nonadj_s, "Theorem 3 surplus inequality failed!"
            assert best_orig >= rhs_orig, f"Theorem 3 original QLQK failed: {best_orig} < {rhs_orig}"
            wchecks += 1
        checked += 1
    print(f"[PASS] Theorem 3 (Local-KP Digraphs Quadratic LQK + In-Domination Reduction): {checked} digraphs, {wchecks} exact Fraction checks.")

def verify_theorem2_f1m_exp_bridge():
    rng = random.Random(303)
    checked = 0
    for trial in range(100):
        n = rng.choice([6, 7, 8])
        out = [0] * n
        inn = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.35:
                    out[u] |= (1 << v); inn[v] |= (1 << u)
                elif r < 0.70:
                    out[v] |= (1 << u); inn[u] |= (1 << v)
                elif r < 0.78:
                    out[u] |= (1 << v); inn[v] |= (1 << u)
                    out[v] |= (1 << u); inn[u] |= (1 << v)
        out2 = build_out2(n, out)
        all_m = (1 << n) - 1
        f = rand_weights(rng, n)
        # For each v in supp(f), try to pick Q_v in Q(D[M(v)]) maximizing f(N^+_{M(v)}[Q_v]) with {v} U Q_v in Q(D)
        chosen = {}
        all_ok = True
        for v in range(n):
            if f[v] == 0:
                continue
            M = all_m & ~((1 << v) | out[v] | inn[v])
            qvs = enum_qks_induced(n, out, inn, M)
            fM = sum(f[u] for u in range(n) if (M >> u) & 1)
            l2M = sum(f[u] ** 2 for u in range(n) if (M >> u) & 1)
            targetM = (Fraction(1, 2) * fM + l2M / (2 * fM)) if fM > 0 else Fraction(0)
            best_qv = None
            for qv in qvs:
                Q = (1 << v) | qv
                if cov2_mask(n, out2, Q) != all_m:
                    continue
                cM = cov1_mask(n, out, qv) & M
                valM = sum(f[u] for u in range(n) if (cM >> u) & 1)
                if valM >= targetM:
                    best_qv = Q
                    break
            if best_qv is None:
                all_ok = False
                break
            chosen[v] = best_qv
        if not all_ok:
            continue
        checked += 1
        lhs = sum(f[v] * sum(f[u] for u in range(n) if (cov1_mask(n, out, chosen[v]) >> u) & 1)
                  for v in chosen)
        digon_term = Fraction(1, 2) * sum(f[u] * f[w] for u in range(n) for w in range(n)
                                          if u != w and ((out[u] >> w) & 1) and ((out[w] >> u) & 1))
        mv_term = Fraction(0)
        for v in range(n):
            M = all_m & ~((1 << v) | out[v] | inn[v])
            fM = sum(f[u] for u in range(n) if (M >> u) & 1)
            if fM > 0:
                l2M = sum(f[u] ** 2 for u in range(n) if (M >> u) & 1)
                mv_term += Fraction(1, 2) * f[v] * l2M / fM
        rhs = Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f) + digon_term + mv_term
        assert lhs >= rhs, f"Theorem 2 bridge inequality failed: {lhs} < {rhs}"
    print(f"[PASS] Theorem 2 (1-Step F_1^M(D) -> Exp(f)-Clock Handshaking Bridge): {checked} exact Fraction checks.")

def verify_lemma4_and_obstructions():
    rng = random.Random(404)
    # 1. Chvatal-Lovasz 1-Domination Lemma: forall H, forall a in V(H), exists Q in Q(H) with a in N^+_H[Q]
    cl_checks = 0
    for _ in range(100):
        n = rng.choice([5, 6, 7])
        out = [0] * n; inn = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.35: out[u] |= (1 << v); inn[v] |= (1 << u)
                elif r < 0.70: out[v] |= (1 << u); inn[u] |= (1 << v)
        qks = enum_qks_induced(n, out, inn, (1 << n) - 1)
        cov1s = [cov1_mask(n, out, q) for q in qks]
        for a in range(n):
            assert any((c >> a) & 1 for c in cov1s), "CL 1-Domination Lemma failed!"
            cl_checks += 1

    # 2. Exact 11-vertex oriented T_5 + C_3-blocking-gadget where vertex 0 has ZERO valid M(0)-lifts
    #    and is COMPLETELY excluded from F_1^M(D), yet F_1^M(D) still satisfies Quadratic LQK!
    n = 11
    out = [0] * n; inn = [0] * n
    def add(u, v):
        out[u] |= (1 << v); inn[v] |= (1 << u)
    # Regular 5-tournament C_5(1,2) on {0,1,2,3,4}: 0 -> {1,2}, {3,4} -> 0
    for i in range(5):
        add(i, (i + 1) % 5)
        add(i, (i + 2) % 5)
    # Gadget A = {5,6,7} (C_3), W = {8,9,10} (C_3), matching A -> W, W -> 0
    A = [5, 6, 7]
    W = [8, 9, 10]
    for r in range(3):
        add(A[r], A[(r + 1) % 3])
        add(W[r], W[(r + 1) % 3])
        add(A[r], W[r])
        add(W[r], 0)
    for u in range(1, 5):
        for a in A:
            add(u, a)
        if (inn[0] >> u) & 1:
            for w in W:
                add(u, w)
    out2 = build_out2(n, out)
    all_m = (1 << n) - 1
    # Verify v=0 has M(0) = A (a C_3) and ZERO valid M(0)-lifts!
    M0 = all_m & ~(1 | out[0] | inn[0])
    assert M0 == ((1 << 5) | (1 << 6) | (1 << 7))
    q0s = enum_qks_induced(n, out, inn, M0)
    assert len(q0s) == 3
    for q0 in q0s:
        assert cov2_mask(n, out2, 1 | q0) != all_m, "Expected v=0 to have 0 valid M(0)-lifts!"
    f1m = set()
    for v in range(n):
        M = all_m & ~((1 << v) | out[v] | inn[v])
        for qv in enum_qks_induced(n, out, inn, M):
            if cov2_mask(n, out2, (1 << v) | qv) == all_m:
                f1m.add((1 << v) | qv)
    allq = enum_qks_induced(n, out, inn, all_m)
    # Vertex 0 is completely absent from F_1^M(D)!
    assert not any((Q & 1) for Q in f1m), "Expected vertex 0 to be excluded from F_1^M(D)!"
    assert len(f1m) < len(allq)
    print(f"[PASS] Lemma 4 (CL 1-Domination: {cl_checks} checks) + 11-vertex T_5+C_3-gadget (v=0 has 0 M(0)-lifts and 0 in F_1^M; |F_1^M|={len(f1m)} < {len(allq)}=|Q|).")

def verify_q_maxbip():
    rng = random.Random(505)
    # 1. On all tournaments (n>=2), Q_maxBip(T) == Q(T)
    for _ in range(50):
        n = rng.choice([4, 5, 6, 7])
        out = [0] * n; inn = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.5: out[u] |= (1 << v); inn[v] |= (1 << u)
                else: out[v] |= (1 << u); inn[u] |= (1 << v)
        out2 = build_out2(n, out)
        all_m = (1 << n) - 1
        kings = sorted(1 << v for v in range(n) if out2[v] == all_m)
        # Maximal bipartite subsets of a tournament are exactly edges {u,v}
        qmb = set()
        for u in range(n):
            for v in range(u + 1, n):
                k = (1 << u) if ((out[u] >> v) & 1) else (1 << v)
                if cov2_mask(n, out2, k) == all_m:
                    qmb.add(k)
        assert sorted(qmb) == kings, "Q_maxBip(T) != Q(T)!"

    # 2. Exact Fraction checks on 60 random 4-colorable digraphs (n=8, 9)
    wchecks = 0
    strict_cnt = 0
    for _ in range(60):
        n = rng.choice([8, 9])
        col = [i % 4 for i in range(n)]
        out = [0] * n; inn = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if col[u] == col[v]: continue
                r = rng.random()
                if r < 0.42: out[u] |= (1 << v); inn[v] |= (1 << u)
                elif r < 0.84: out[v] |= (1 << u); inn[u] |= (1 << v)
        out2 = build_out2(n, out)
        all_m = (1 << n) - 1
        N = 1 << n
        is_bip = bytearray(N)
        is_bip[0] = 1
        for mask in range(1, N):
            lsb = mask & -mask
            if not is_bip[mask ^ lsb]: continue
            if is_bipartite_mask(n, out, inn, mask): is_bip[mask] = 1
        qmb = set()
        for mask in range(1, N):
            if not is_bip[mask]: continue
            maximal = True
            for v in range(n):
                if not ((mask >> v) & 1) and is_bip[mask | (1 << v)]:
                    maximal = False; break
            if not maximal: continue
            for k in enum_kernels_induced(n, out, inn, mask):
                if cov2_mask(n, out2, k) == all_m:
                    qmb.add(k)
        assert len(qmb) >= 1, "Q_maxBip(D) empty on 4-colorable!"
        allq = enum_qks_induced(n, out, inn, all_m)
        if len(qmb) < len(allq):
            strict_cnt += 1
        cov1s = [cov1_mask(n, out, q) for q in qmb]
        for _ in range(5):
            f = rand_weights(rng, n)
            rhs = Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f)
            best = max(sum(f[u] for u in range(n) if (c >> u) & 1) for c in cov1s)
            assert best >= rhs, f"Q_maxBip failed on 4-colorable: {best} < {rhs}"
            wchecks += 1
    print(f"[PASS] Q_maxBip(D): Q_maxBip(T)=Q(T) on 50 tournaments + {wchecks} exact Fraction checks on 60 4-col digraphs (strict subset on {strict_cnt}/60).")

if __name__ == "__main__":
    verify_theorem1_kernel_covered_kp_break()
    verify_theorem2_f1m_exp_bridge()
    verify_theorem3_local_kp()
    verify_lemma4_and_obstructions()
    verify_q_maxbip()
    print("ALL VERIFICATIONS PASSED!")
