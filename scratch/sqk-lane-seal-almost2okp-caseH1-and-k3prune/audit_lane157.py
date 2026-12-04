import random

def ok_acyclic(n, out, S):
    """Out-kernel of acyclic induced subdigraph S (bitmask)."""
    rem = S
    K = 0
    while rem:
        found = -1
        tmp = rem
        while tmp:
            u = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            has_in = False
            t2 = rem
            while t2:
                v = (t2 & -t2).bit_length() - 1
                t2 &= t2 - 1
                if (out[v] >> u) & 1:
                    has_in = True
                    break
            if not has_in:
                found = u
                break
        if found == -1:
            raise ValueError("Subdigraph is not acyclic!")
        K |= (1 << found)
        rem &= ~((1 << found) | (out[found] & rem))
    return K

def Np_set(out, S, V):
    r = 0
    tmp = S
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        r |= out[u]
    return r & V

def is_qk(n, out, Q, V):
    r1 = Q
    tmp = Q
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        if out[u] & Q:
            return False
        r1 |= (out[u] & V)
    r2 = r1
    tmp = r1
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        r2 |= (out[u] & V)
    return r2 == V

def is_source_free(n, out, V):
    in_deg = [0] * n
    tmp = V
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        w = out[u] & V
        while w:
            v = (w & -w).bit_length() - 1
            w &= w - 1
            in_deg[v] += 1
    tmp = V
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        if in_deg[u] == 0:
            return False
    return True

def two_set_2okp(n, out, V, A1, A2):
    A1 &= V
    A2 &= V
    X = A2 & ~Np_set(out, A1, V)
    tA1 = A1 | X
    tA2 = A2 & ~X
    U = tA1 & ~Np_set(out, tA2, V)
    K_UX = ok_acyclic(n, out, U & X)
    K_U1 = ok_acyclic(n, out, (U & A1) & ~Np_set(out, K_UX, V))
    K_U = K_UX | K_U1
    Wp = tA2 & ~Np_set(out, K_U, V)
    K_Wp = ok_acyclic(n, out, Wp)
    Q1 = K_U | K_Wp

    B1 = tA1 & ~K_U
    Y0 = (tA2 & ~K_Wp) & ~Np_set(out, B1, V)
    K_Y0 = ok_acyclic(n, out, Y0)
    B1p = B1 & ~Np_set(out, K_Y0, V)
    K_B1X = ok_acyclic(n, out, B1p & X)
    K_B11 = ok_acyclic(n, out, (B1p & A1) & ~Np_set(out, K_B1X, V))
    Q2 = K_Y0 | K_B1X | K_B11
    return Q1, Q2

def peel_sf(n, out, V):
    rem = V
    I = 0
    P = 0
    S_iso = 0
    while rem:
        in_mask = 0
        tmp = rem
        while tmp:
            u = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            in_mask |= (out[u] & rem)
        srcs = rem & ~in_mask
        if not srcs:
            break
        active = -1
        tmp = srcs
        while tmp:
            u = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            if out[u] & rem:
                active = u
                break
        if active != -1:
            I |= (1 << active)
            nbrs = out[active] & rem
            P |= nbrs
            rem &= ~((1 << active) | nbrs)
        else:
            u = (srcs & -srcs).bit_length() - 1
            S_iso |= (1 << u)
            rem &= ~(1 << u)
    return I, P, S_iso, rem

def build_W15_caseH3():
    n = 15
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    for off in (0, 4):
        add(off+0, off+1); add(off+1, off+2); add(off+2, off+0)
        add(off+1, off+3); add(off+2, off+3); add(off+3, off+0)
    x = 14
    add(3, x); add(7, x)
    add(x, 1); add(x, 6)
    for s in range(8, 14):
        add(x, s)
    A1 = (1<<0)|(1<<1)|(1<<4)|(1<<5)|sum(1<<s for s in range(8,14))
    A2 = (1<<2)|(1<<3)|(1<<6)|(1<<7)
    return n, out, x, A1, A2

def build_W17_caseH3_sf():
    n = 17
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    for off in (0, 4):
        add(off+0, off+1); add(off+1, off+2); add(off+2, off+0)
        add(off+1, off+3); add(off+2, off+3); add(off+3, off+0)
    a, b, x = 8, 9, 16
    add(x, a); add(a, b); add(b, 0)
    for s in range(10, 16):
        add(x, s); add(s, b)
    add(3, x); add(7, x)
    add(x, 1); add(x, 6)
    A1 = (1<<0)|(1<<1)|(1<<4)|(1<<5)|(1<<a)|(1<<b)|sum(1<<s for s in range(10,16))
    A2 = (1<<2)|(1<<3)|(1<<6)|(1<<7)
    return n, out, x, A1, A2

def check_peel_Hpp(name, n, out, x, A1, A2):
    allV = (1 << n) - 1
    H = allV & ~(1 << x)
    assert is_source_free(n, out, allV), f"{name} not source-free"
    ok_acyclic(n, out, A1)
    ok_acyclic(n, out, A2)
    I_H, P_H, S_iso, R_sf = peel_sf(n, out, H)
    in_H = 0
    for u in range(n):
        if (H >> u) & 1:
            in_H |= (out[u] & H)
    S_H = H & ~in_H
    S0 = S_iso & S_H
    Nm_x = sum((1 << u) for u in range(n) if (out[u] >> x) & 1)
    Np_x = out[x]
    print(f"=== {name} (n={n}, floor(n/2)={n//2}) ===")
    print(f"  I_H={I_H.bit_count()}, P_H={P_H.bit_count()}, S_iso={S_iso.bit_count()}, S0={S0.bit_count()}, R_sf={R_sf.bit_count()}")
    print(f"  Nm_x in R_sf? {(Nm_x & ~R_sf) == 0} (Case H3)")
    for ord_idx, (a1, a2) in enumerate([(A1, A2), (A2, A1)]):
        Q1, Q2 = two_set_2okp(n, out, R_sf, a1, a2)
        assert (Q1 & Q2) == 0
        assert is_qk(n, out, Q1, R_sf) and is_qk(n, out, Q2, R_sf)
        Rplus = R_sf | (1 << x)
        q1_2x = is_qk(n, out, Q1, Rplus)
        q2_2x = is_qk(n, out, Q2, Rplus)
        q1_1x = bool(Q1 & Nm_x)
        q2_1x = bool(Q2 & Nm_x)
        K1 = I_H | Q1 | (0 if q1_1x else S0)
        K2 = I_H | Q2 | (0 if q2_1x else S0)
        assert is_qk(n, out, K1, allV) and is_qk(n, out, K2, allV)
        xs1 = ((I_H | Q1) & ~Np_x) | (1 << x)
        xs2 = ((I_H | Q2) & ~Np_x) | (1 << x)
        print(f"  Order {ord_idx}: Q1_2x={q1_2x}, Q2_2x={q2_2x} (Subcase1a={q1_2x and q2_2x}), Q1_1x={q1_1x}, Q2_1x={q2_1x}")
        print(f"    |K1|={K1.bit_count()}, |K2|={K2.bit_count()} (target <= {n//2}), xswap_valid=({is_qk(n, out, xs1, allV)}, {is_qk(n, out, xs2, allV)})")
    Rx = allV & ~((1 << x) | Np_x)
    Ix, Px, S_isox, Rsfx = peel_sf(n, out, Rx)
    Q1x, Q2x = two_set_2okp(n, out, Rsfx, A1, A2)
    B1x, B2x = Ix | Q1x, Ix | Q2x
    in_Rx = 0
    for u in range(n):
        if (Rx >> u) & 1:
            in_Rx |= (out[u] & Rx)
    Ux = S_isox & (Rx & ~in_Rx)
    K1x = (B1x | (1 << x)) if not (B1x & Nm_x) else (B1x | Ux)
    K2x = (B2x | (1 << x)) if not (B2x & Nm_x) else (B2x | Ux)
    print(f"  peel_Rx: |K1x|={K1x.bit_count()} (valid={is_qk(n, out, K1x, allV)}), |K2x|={K2x.bit_count()} (valid={is_qk(n, out, K2x, allV)})")

check_peel_Hpp("W15_caseH3_IHempty", *build_W15_caseH3())
check_peel_Hpp("W17_caseH3_sf", *build_W17_caseH3_sf())
