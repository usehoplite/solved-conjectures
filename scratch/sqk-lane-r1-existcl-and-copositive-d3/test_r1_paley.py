from fractions import Fraction

def build_r1_refutation(p, w_mode="uniform"):
    qr = {(x * x) % p for x in range(1, p)}
    C_out = [set() for _ in range(p)]
    for i in range(p):
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                C_out[i].add(j)

    Np0 = {0} | C_out[0]
    killers = []  # (v, u, S)
    for v in sorted(Np0):
        Hc = set(range(p)) - ({v} | C_out[v])
        for u in sorted(Hc):
            S = {0, v, u} | (C_out[u] & Hc)
            killers.append((v, u, S))

    m = len(killers)
    n = p + m
    out = [set() for _ in range(n)]
    # Arcs inside C
    for i in range(p):
        for j in C_out[i]:
            out[i].add(j)
    # Arcs between Z and C
    for idx, (v, u, S) in enumerate(killers):
        z = p + idx
        for c in range(p):
            if c in S:
                out[z].add(c)
            else:
                out[c].add(z)
    # Required arcs inside Z
    req = [set() for _ in range(m)]
    for i in range(m):
        vi, ui, Si = killers[i]
        for j in range(m):
            if i == j: continue
            vj, uj, Sj = killers[j]
            if (vi in Sj) and (ui not in Sj):
                req[i].add(j)
    for i in range(m):
        for j in req[i]:
            assert i not in req[j], f"Mutual conflict between {i} and {j}!"
    for i in range(m):
        for j in range(i + 1, m):
            if j in req[i]:
                out[p + i].add(p + j)
            elif i in req[j]:
                out[p + j].add(p + i)
            else:
                out[p + i].add(p + j)

    # Verify strict tournament
    for i in range(n):
        assert i not in out[i]
        for j in range(i + 1, n):
            assert (j in out[i]) ^ (i in out[j])

    if w_mode == "uniform":
        w = [1] * p + [0] * m
    elif w_mode == "unique_kstar":
        # Make 0 the UNIQUE maximizer of w(N^+[u])!
        w = [11 if i in C_out[0] else 10 for i in range(p)] + [0] * m
    elif w_mode == "strictly_positive":
        w = [1100 if i in C_out[0] else 1000 for i in range(p)] + [1] * m

    W = sum(w)
    covD = [Fraction(w[u] + sum(w[x] for x in out[u]), W) for u in range(n)]
    max_cov = max(covD)
    kstars = [u for u in range(n) if covD[u] == max_cov]

    best_lift = []
    for v in range(n):
        H = [u for u in range(n) if u != v and u not in out[v]]
        Hset = set(H)
        WH = sum(w[u] for u in H)
        bl = Fraction(0)
        for q in H:
            oq = out[q] & Hset
            r2 = {q} | oq
            for z in oq:
                r2 |= (out[z] & Hset)
            if r2 == Hset:
                cH = w[q] + sum(w[u] for u in oq)
                if 2 * cH >= WH:
                    if covD[q] > bl:
                        bl = covD[q]
        best_lift.append(bl)

    r1_per_k = {k: max(best_lift[v] for v in ({k} | out[k])) for k in kstars}
    r1 = min(r1_per_k.values())
    exist_cl = max(best_lift)
    print(f"p={p}, n={n}, mode={w_mode}: kstars={kstars}, R1={r1} ({float(r1):.5f}), Exist-CL={exist_cl} ({float(exist_cl):.5f})")
    return n, r1, exist_cl, kstars

for mode in ["uniform", "unique_kstar", "strictly_positive"]:
    build_r1_refutation(11, mode)
