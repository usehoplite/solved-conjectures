import random
from fractions import Fraction

def build_out2(n, out):
    out2 = [0]*n
    for v in range(n):
        c = (1 << v) | out[v]
        for u in range(n):
            if (out[v] >> u) & 1:
                c |= out[u]
        out2[v] = c
    return out2

def is_indom_free(n, out, inn):
    for w in range(n):
        for v in range(n):
            if (out[w] >> v) & 1:
                if (inn[w] & ~inn[v]) == 0:
                    return False
    return True

def find_one_kernel_bipartite(n, out, inn, sub):
    # Richardson / greedy peeling of sources in sub, then remaining has delta^- >= 1 so either color class works!
    rem = sub
    K = 0
    while rem:
        # find sources in rem
        srcs = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if (inn[u] & rem) == 0:
                srcs |= (1 << u)
        if srcs:
            K |= srcs
            # remove srcs and their out-neighbors in rem
            to_rem = srcs
            m = srcs
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                m ^= lsb
                to_rem |= (out[u] & rem)
            rem &= ~to_rem
        else:
            # delta^-(D[rem]) >= 1 and bipartite -> 2-color rem and take color 0!
            col = {}
            for s in range(n):
                if ((rem >> s) & 1) and s not in col:
                    col[s] = 0
                    q = [s]
                    while q:
                        u = q.pop()
                        nb = (out[u] | inn[u]) & rem
                        for v in range(n):
                            if ((nb >> v) & 1) and v not in col:
                                col[v] = 1 - col[u]
                                q.append(v)
            for v, c in col.items():
                if c == 0:
                    K |= (1 << v)
            break
    return K

def verify_source_free_theorem(trials=200):
    rng = random.Random(42)
    checked = 0
    for _ in range(trials * 5):
        if checked >= trials:
            break
        nS = rng.choice([4, 6])
        nT = rng.choice([3, 4, 5])
        n = nS + nT
        out = [0]*n; inn = [0]*n
        def add(u, v):
            out[u] |= (1 << v); inn[v] |= (1 << u)
        # Ensure delta^-(D[S]) >= 1 by planting a cycle C_{nS}
        for i in range(nS):
            add(i, (i+1) % nS)
        for i in range(0, nS, 2):
            for j in range(1, nS, 2):
                if rng.random() < 0.25: add(i, j)
                if rng.random() < 0.25: add(j, i)
        for i in range(nS, n):
            for j in range(i+1, n):
                r = rng.random()
                if r < 0.4: add(i, j)
                elif r < 0.8: add(j, i)
                else: add(i, j); add(j, i)
        for i in range(nS):
            for j in range(nS, n):
                r = rng.random()
                if r < 0.35: add(i, j)
                elif r < 0.70: add(j, i)
                elif r < 0.78: add(i, j); add(j, i)
        if not is_indom_free(n, out, inn):
            continue
        checked += 1
        out2 = build_out2(n, out)
        all_m = (1 << n) - 1
        A = sum(1 << i for i in range(0, nS, 2))
        B = sum(1 << i for i in range(1, nS, 2))
        # Build Q_v for each v in T
        Qv = {}
        for v in range(nS, n):
            M = all_m & ~((1 << v) | out[v] | inn[v])
            Kv = find_one_kernel_bipartite(n, out, inn, M)
            Q = (1 << v) | Kv
            # Verify Q is a QK of D
            cov2 = 0
            for u in range(n):
                if (Q >> u) & 1: cov2 |= out2[u]
            assert cov2 == all_m, "Lemma 3 failed!"
            Qv[v] = Q
        # Verify tilde_Q_A and tilde_Q_B property!
        for name, side in [("A", A), ("B", B)]:
            cov2 = 0
            cov1 = side
            for u in range(n):
                if (side >> u) & 1:
                    cov2 |= out2[u]
                    cov1 |= out[u]
            if cov2 != all_m:
                miss = all_m & ~cov2
                # Every missed vertex must be in T and its Q_v must satisfy N^+[Q_v] >= N^+[side]
                for v in range(n):
                    if (miss >> v) & 1:
                        assert v >= nS, "Missed vertex in S!"
                        qv_cov1 = Qv[v]
                        for u in range(n):
                            if (Qv[v] >> u) & 1: qv_cov1 |= out[u]
                        assert (qv_cov1 & cov1) == cov1, "Domination claim failed!"
        # Check exact Fraction Quadratic LQK for 5 random weights
        fam = set(Qv.values())
        for side in [A, B]:
            cov2 = 0
            for u in range(n):
                if (side >> u) & 1: cov2 |= out2[u]
            if cov2 == all_m: fam.add(side)
        for _ in range(5):
            ws = [rng.randint(0, 5) for _ in range(n)]
            if sum(ws) == 0: ws[0] = 1
            tot = sum(ws)
            f = [Fraction(w, tot) for w in ws]
            rhs = Fraction(1, 2) + Fraction(1, 2) * sum(x*x for x in f)
            best = Fraction(0)
            for Q in fam:
                c = Q
                for u in range(n):
                    if (Q >> u) & 1: c |= out[u]
                val = sum(f[u] for u in range(n) if (c >> u) & 1)
                if val > best: best = val
            assert best >= rhs, f"QLQK failed: {best} < {rhs}"
    print(f"Verified Source-Free Bipartite KP-Break Theorem on {checked} in-domination-free instances ({checked*5} exact Fraction checks): ALL PASSED!")

verify_source_free_theorem(200)
