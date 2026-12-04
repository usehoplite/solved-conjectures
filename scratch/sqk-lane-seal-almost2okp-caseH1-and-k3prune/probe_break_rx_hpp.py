from audit_lane157 import ok_acyclic, Np_set, is_qk, is_source_free, two_set_2okp, peel_sf

def build_H1b_sf_ori(k=10, p_half=9):
    """
    Sink-free, strictly oriented Almost-2-OKP in Case H1b breaking BOTH peel_Rx and peel_H++ (both orders)!
    Vertices:
      x = 0
      a = 1 (in I_H, A1), b = 2 (in P_H, A2): x->a->b->x
      S0 = [3 .. 3+k-1] (in A1): x->s->b
      c = 3+k (in R_sf(H), A1): b->c, c->z1 (so c is not a sink, and in R_x, b->c is peeled!)
      Cycle 1 (4-cycle so swap A1<->A2 keeps y1 in Q1 or Q2):
        Wait: use two 3-cycles + extra vertex, or 4-cycles:
        Let's test with two 4-cycles:
        C1: y1 -> v1 -> w1 -> z1 -> y1, with A1={y1, w1}, A2={v1, z1}
        C2: y2 -> v2 -> w2 -> z2 -> y2, with A1={v2, z2}, A2={y2, w2}
        Wait: in C1, Q1={v1, z1} (in A2) and Q2={y1, w1} (in A1) (swapping A1<->A2 swaps Q1<->Q2)!
        So x->y1 hits Q2, and x->y2 hits Q1!
        Even better: on BOTH orders (A1,A2) and (A2,A1), Q1 hits {y1,y2} AND Q2 hits {y1,y2}!!
      U1 (size p_half): y1 -> u -> c (and u in A1? Wait: if y1 in A1 and u in A2, y1->u makes u in N^+(A1),
        and if w1->u? No, we want U1 in Q1 and U2 in Q2!).
        Check: in two_set_2okp(A1, A2):
        If u in U1 has ONLY in-neighbor y1 (y1 in A1), and u in A2, and u->c (c in A1):
        - u in N^+(A1), so u in tA2.
        - Is u in Wp = tA2 \ N^+(K_U)? K_U is in U = tA1 \ N^+(tA2). Since z1->y1 (z1 in tA2), y1 not in U!
        - So K_U = empty! Thus Wp = tA2, and K_Wp = OK(tA2) picks ALL of U1 (since U1 has no arcs inside A2)!!
        - Symmetrically, for u in U2: ONLY in-neighbor y2 (y2 in A2), u in A1, u->c (c in A2? No, c in A1? Wait: u->c inside A1 is fine, acyclic since u < c!).
          Then u in N^+(A2), so u not in U! So u in B1 = tA1 \ K_U!
          Is u in N^+(K_Y0)? Y0 = (tA2 \ K_Wp) \ N^+(B1) = empty (since K_Wp = OK(tA2) covers tA2 and v1,z1,y2,w2)!
          So Q2 = OK(B1) picks ALL of U2 (since U2 has no in-neighbors in B1)!!
    Let's test this exact construction!
    """
    idx = 0
    x = idx; idx += 1
    a = idx; idx += 1
    b = idx; idx += 1
    S0 = list(range(idx, idx + k)); idx += k
    # C1: y1, v1, w1, z1
    y1, v1, w1, z1 = idx, idx+1, idx+2, idx+3; idx += 4
    # C2: y2, v2, w2, z2
    y2, v2, w2, z2 = idx, idx+1, idx+2, idx+3; idx += 4
    U1 = list(range(idx, idx + p_half)); idx += p_half
    U2 = list(range(idx, idx + p_half)); idx += p_half
    c = idx; idx += 1
    n = idx
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)

    # x -> a -> b -> x
    add(x, a); add(a, b); add(b, x)
    for s in S0:
        add(x, s); add(s, b)
    # b -> c -> y1 (Wait: if c->y1, then in R_x, c is deleted by b->c!)
    add(b, c); add(c, v1) # c in A1, v1 in A2
    # C1: y1 -> v1 -> w1 -> z1 -> y1
    add(y1, v1); add(v1, w1); add(w1, z1); add(z1, y1)
    # C2: y2 -> v2 -> w2 -> z2 -> y2
    add(y2, v2); add(v2, w2); add(w2, z2); add(z2, y2)
    # x -> y1, x -> y2
    add(x, y1); add(x, y2)
    # U1: y1 -> u -> c
    for u in U1:
        add(y1, u); add(u, c)
    # U2: y2 -> u -> c
    for u in U2:
        add(y2, u); add(u, c)

    A1_list = [a] + S0 + [y1, w1, v2, z2] + U2 + [c]
    A2_list = [b] + [v1, z1, y2, w2] + U1
    A1 = sum(1 << u for u in A1_list)
    A2 = sum(1 << u for u in A2_list)
    return n, out, x, A1, A2

def test_instance(k, p_half):
    n, out, x, A1, A2 = build_H1b_sf_ori(k, p_half)
    allV = (1 << n) - 1
    H = allV & ~(1 << x)
    assert is_source_free(n, out, allV), "not source-free"
    # check sink-free and strictly oriented
    for u in range(n):
        assert out[u] != 0, f"sink {u}"
        for v in range(u+1, n):
            assert not (((out[u] >> v) & 1) and ((out[v] >> u) & 1)), f"digon {u}-{v}"
    ok_acyclic(n, out, A1)
    ok_acyclic(n, out, A2)

    # peel_Rx (both orders)
    xm = 1 << x
    Rx = allV & ~(xm | out[x])
    Ix, Px, Sisox, Rsfx = peel_sf(n, out, Rx)
    in_Rx = 0
    for u in range(n):
        if (Rx >> u) & 1: in_Rx |= (out[u] & Rx)
    Ux = Sisox & (Rx & ~in_Rx)
    Nmx = sum((1 << u) for u in range(n) if (out[u] >> x) & 1)
    rx_sizes = []
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, out, Rsfx, a1, a2)
        for B in (Ix | Q1, Ix | Q2):
            K = (B | Ux) if (B & Nmx) else (B | xm)
            assert is_qk(n, out, K, allV)
            rx_sizes.append(K.bit_count())

    # peel_H++ (both orders)
    IH, PH, SisoH, RsfH = peel_sf(n, out, H)
    in_H = 0
    for u in range(n):
        if (H >> u) & 1: in_H |= (out[u] & H)
    S0 = SisoH & (H & ~in_H)
    assert (Nmx & PH) != 0 and (Nmx & (IH | SisoH)) == 0, "Not Case H1b"
    hpp_sizes = []
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, out, RsfH, a1, a2)
        for B in (IH | Q1, IH | Q2):
            if is_qk(n, out, B, allV): hpp_sizes.append(B.bit_count())
            if is_qk(n, out, B | S0, allV): hpp_sizes.append((B | S0).bit_count())
            if (B & Nmx) == 0:
                K = (B & ~out[x]) | xm
                r1 = K | Np_set(out, K, allV)
                r2 = r1 | Np_set(out, r1, allV)
                Usw = (SisoH & ~S0) & ~r2
                if is_qk(n, out, K | Usw, allV):
                    hpp_sizes.append((K | Usw).bit_count())
    print(f"k={k}, p_half={p_half} -> n={n} (half={n//2}): peel_Rx={min(rx_sizes)} {rx_sizes}, peel_H++={min(hpp_sizes)} {hpp_sizes}")

for k, ph in [(8, 7), (9, 8), (10, 8), (11, 9), (12, 10)]:
    test_instance(k, ph)

def build_H1b_C3(k, p_half):
    idx = 0
    x = idx; idx += 1
    a = idx; idx += 1
    b = idx; idx += 1
    S0 = list(range(idx, idx + k)); idx += k
    w1, y1, v1 = idx, idx+1, idx+2; idx += 3
    w2, y2, v2 = idx, idx+1, idx+2; idx += 3
    U1 = list(range(idx, idx + p_half)); idx += p_half
    U2 = list(range(idx, idx + p_half)); idx += p_half
    c = idx; idx += 1
    n = idx
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)

    add(x, a); add(a, b); add(b, x)
    for s in S0: add(x, s); add(s, b)
    add(b, c); add(c, v1)
    add(w1, y1); add(y1, v1); add(v1, w1)
    add(w2, y2); add(y2, v2); add(v2, w2)
    add(x, y1); add(x, v2)
    for u in U1: add(y1, u); add(u, c)
    for u in U2: add(v2, u); add(u, c)

    A1 = sum(1 << u for u in ([a] + S0 + [w1, y1, w2, y2] + U2 + [c]))
    A2 = sum(1 << u for u in ([b] + [v1, v2] + U1))
    return n, out, x, A1, A2

print("--- C3-based Case H1b ---")
for k, ph in [(5, 5), (6, 5), (6, 6), (7, 6), (8, 7), (9, 8)]:
    n, out, x, A1, A2 = build_H1b_C3(k, ph)
    allV = (1 << n) - 1; H = allV & ~(1 << x); xm = 1 << x
    assert is_source_free(n, out, allV)
    for u in range(n):
        assert out[u] != 0
        for v in range(u+1, n):
            assert not (((out[u] >> v) & 1) and ((out[v] >> u) & 1))
    ok_acyclic(n, out, A1); ok_acyclic(n, out, A2)
    Rx = allV & ~(xm | out[x])
    Ix, Px, Sisox, Rsfx = peel_sf(n, out, Rx)
    in_Rx = 0
    for u in range(n):
        if (Rx >> u) & 1: in_Rx |= (out[u] & Rx)
    Ux = Sisox & (Rx & ~in_Rx)
    Nmx = sum((1 << u) for u in range(n) if (out[u] >> x) & 1)
    rx_sizes = []
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, out, Rsfx, a1, a2)
        for B in (Ix | Q1, Ix | Q2):
            K = (B | Ux) if (B & Nmx) else (B | xm)
            assert is_qk(n, out, K, allV)
            rx_sizes.append(K.bit_count())
    IH, PH, SisoH, RsfH = peel_sf(n, out, H)
    in_H = 0
    for u in range(n):
        if (H >> u) & 1: in_H |= (out[u] & H)
    S0 = SisoH & (H & ~in_H)
    hpp_sizes = []
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, out, RsfH, a1, a2)
        for B in (IH | Q1, IH | Q2):
            if is_qk(n, out, B, allV): hpp_sizes.append(B.bit_count())
            if is_qk(n, out, B | S0, allV): hpp_sizes.append((B | S0).bit_count())
            if (B & Nmx) == 0:
                K = (B & ~out[x]) | xm
                r1 = K | Np_set(out, K, allV)
                r2 = r1 | Np_set(out, r1, allV)
                Usw = (SisoH & ~S0) & ~r2
                if is_qk(n, out, K | Usw, allV):
                    hpp_sizes.append((K | Usw).bit_count())
    print(f"C3 k={k}, ph={ph} -> n={n} (half={n//2}): peel_Rx={min(rx_sizes)} {rx_sizes}, peel_H++={min(hpp_sizes)} {hpp_sizes}")

def build_H1b_FULL_BREAK(k, p_half):
    """Sink-free, strictly oriented Case H1b Almost-2-OKP breaking BOTH peel_Rx AND peel_H++ (all orders)!"""
    idx = 0
    x = idx; idx += 1
    a = idx; idx += 1
    b = idx; idx += 1
    S0 = list(range(idx, idx + k)); idx += k
    # C1 (kills x-swap+ on Q1_0 / Q2_1): w1 -> y1 -> v1 -> w1, A1={w1,y1}, A2={v1}, x->y1
    w1, y1, v1 = idx, idx+1, idx+2; idx += 3
    # C2 (kills x-swap+ on Q2_0 / Q1_1): w2 -> y2 -> v2 -> w2, A1={w2,y2}, A2={v2}, x->v2
    w2, y2, v2 = idx, idx+1, idx+2; idx += 3
    # C3 (drives U1 in A2 into Q1_0 and Q2_1): z1 -> p1 -> q1 -> z1, A1={z1,p1}, A2={q1} -> Q1={p1}, Q2={q1}, z1 in neither!
    z1, p1, q1 = idx, idx+1, idx+2; idx += 3
    # C4 (drives U2 in A1 into Q2_0 and Q1_1): z2 -> p2 -> q2 -> z2, A2={z2,p2}, A1={q2} -> wait, check swap!
    # Even better: in C4, A1={q2}, A2={z2,p2} -> Order 0: X={p2}, Q1={q2}, Q2={z2}... wait p2 in neither!
    # So use p2 -> U2 (p2 in A2, U2 in A1)!
    z2, p2, q2 = idx, idx+1, idx+2; idx += 3
    U1 = list(range(idx, idx + p_half)); idx += p_half
    U2 = list(range(idx, idx + p_half)); idx += p_half
    c = idx; idx += 1
    n = idx
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)

    add(x, a); add(a, b); add(b, x)
    for s in S0: add(x, s); add(s, b)
    add(b, c); add(c, v1)
    for (w, y, v) in [(w1, y1, v1), (w2, y2, v2), (z1, p1, q1), (z2, p2, q2)]:
        add(w, y); add(y, v); add(v, w)
    add(x, y1); add(x, v2)
    add(x, z1); add(x, p2)
    for u in U1: add(z1, u); add(u, c)
    for u in U2: add(p2, u); add(u, c)

    A1 = sum(1 << u for u in ([a] + S0 + [w1, y1, w2, y2, z1, p1, q2] + U2 + [c]))
    A2 = sum(1 << u for u in ([b] + [v1, v2, q1, z2, p2] + U1))
    return n, out, x, A1, A2

print("--- FULL BREAK Case H1b (sink-free, strictly oriented) ---")
for k, ph in [(8, 8), (9, 9), (10, 9), (10, 10), (11, 10), (12, 11)]:
    n, out, x, A1, A2 = build_H1b_FULL_BREAK(k, ph)
    allV = (1 << n) - 1; H = allV & ~(1 << x); xm = 1 << x
    assert is_source_free(n, out, allV)
    for u in range(n):
        assert out[u] != 0
        for v in range(u+1, n):
            assert not (((out[u] >> v) & 1) and ((out[v] >> u) & 1))
    ok_acyclic(n, out, A1); ok_acyclic(n, out, A2)
    Rx = allV & ~(xm | out[x])
    Ix, Px, Sisox, Rsfx = peel_sf(n, out, Rx)
    in_Rx = 0
    for u in range(n):
        if (Rx >> u) & 1: in_Rx |= (out[u] & Rx)
    Ux = Sisox & (Rx & ~in_Rx)
    Nmx = sum((1 << u) for u in range(n) if (out[u] >> x) & 1)
    rx_sizes = []
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, out, Rsfx, a1, a2)
        for B in (Ix | Q1, Ix | Q2):
            K = (B | Ux) if (B & Nmx) else (B | xm)
            assert is_qk(n, out, K, allV)
            rx_sizes.append(K.bit_count())
    IH, PH, SisoH, RsfH = peel_sf(n, out, H)
    in_H = 0
    for u in range(n):
        if (H >> u) & 1: in_H |= (out[u] & H)
    S0 = SisoH & (H & ~in_H)
    hpp_sizes = []
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, out, RsfH, a1, a2)
        for B in (IH | Q1, IH | Q2):
            if is_qk(n, out, B, allV): hpp_sizes.append(B.bit_count())
            if is_qk(n, out, B | S0, allV): hpp_sizes.append((B | S0).bit_count())
            if (B & Nmx) == 0:
                K = (B & ~out[x]) | xm
                r1 = K | Np_set(out, K, allV)
                r2 = r1 | Np_set(out, r1, allV)
                Usw = (SisoH & ~S0) & ~r2
                if is_qk(n, out, K | Usw, allV):
                    hpp_sizes.append((K | Usw).bit_count())
    print(f"FULL k={k}, ph={ph} -> n={n} (half={n//2}): peel_Rx={min(rx_sizes)} {rx_sizes}, peel_H++={min(hpp_sizes)} {hpp_sizes}")
