def compute_deficits(n, out, inn, v):
    ALL = (1 << n) - 1
    o1 = out[v]
    r2 = (1 << v) | o1
    m = o1
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        r2 |= out[u]
    X = (1 << v) | o1 | inn[v]
    J = ALL & ~X
    U = 0
    m = J
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if (inn[u] & J) == 0 and not ((r2 >> u) & 1):
            U |= (1 << u)
    A = 0
    m = U
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        A |= (out[u] & J)
    F = J & ~(U | A)
    I = 0
    m = F
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if ((out[u] | inn[u]) & F) == 0:
            I |= (1 << u)
    delta = 2 - X.bit_count() + U.bit_count() - A.bit_count() - I.bit_count()
    p_cnt = 1 + U.bit_count()
    H = F & ~I
    while H:
        rem = True
        while rem and H:
            rem = False
            hm = H
            while hm:
                u = (hm & -hm).bit_length() - 1
                hm &= hm - 1
                if ((out[u] | inn[u]) & H) == 0:
                    H &= ~(1 << u)
                    rem = True
        if not H:
            break
        best_b, best_deg = -1, -1
        hm = H
        while hm:
            u = (hm & -hm).bit_length() - 1
            hm &= hm - 1
            if (inn[u] & H) == 0:
                deg = (out[u] & H).bit_count()
                if deg > best_deg:
                    best_deg = deg
                    best_b = u
        if best_b == -1:
            break
        p_cnt += 1
        H &= ~((1 << best_b) | (out[best_b] & H))
    delta_star = 2 * p_cnt - (n - H.bit_count())
    return delta, delta_star, X.bit_count(), U.bit_count(), A.bit_count(), I.bit_count()

def test_UA(m, jumps, r, back_step):
    n = m * (1 + r)
    out = [0] * n
    inn = [0] * n
    def add(u, v):
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    for i in range(m):
        for j in jumps:
            add(i, (i + j) % m)
        for t in range(r):
            b = m + i * r + t
            add(i, b)
            add(b, (i - back_step) % m)
    unblk = True
    for v in range(n):
        o1 = out[v]
        r2 = (1 << v) | o1
        mm = o1
        while mm:
            u = (mm & -mm).bit_length() - 1
            mm &= mm - 1
            r2 |= out[u]
        if inn[v] & ~r2:
            unblk = False
            break
    da = compute_deficits(n, out, inn, 0)
    db = compute_deficits(n, out, inn, m)
    print(f"m={m} jumps={jumps} r={r} back={back_step} n={n} unblk={unblk} "
          f"A:(d={da[0]},d*={da[1]},X={da[2]},U={da[3]},A={da[4]},I={da[5]}) "
          f"B:(d={db[0]},d*={db[1]})")

for m, jumps in [(7, [1,2,4]), (9, [1,2,4]), (11, [1,2,3,5]), (13, [1,2,3,6]), (15, [1,2,3,7])]:
    for r in [6, 8, 12]:
        test_UA(m, jumps, r, 1)
