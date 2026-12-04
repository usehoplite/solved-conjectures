#!/usr/bin/env python3
"""
Exact integer / fractions.Fraction verification suite for SQK Lane 160:
  Suite 1: Independent Audit of Lane 157 (Two-Set Lemma 2.2a+, Case H2, Case H3 Subcase-1a Catch W15 & W17,
           Thm 2.1 Zero Multi-Layer Sinks, Thm 2.2 D-S_0 Dist-2, Thm 2.3 Even-n |I_H|<=1, Thm 3.1 + C3+a edge note).
  Suite 2: Almost-2-OKP Case H1b/H3-1a x-swap+ Necessary Condition (Thm 2.B) & Sharp Sink-Free Strictly Oriented
           Refutation SF_ORI_H1b(k, p) of 2-order peel_Rx + 2-order peel_H++ (n=35 odd, n=38 even, n=41 odd).
  Suite 3: New Hereditary Min-CE Even-n N^+(s) <= N^-(N^-(s)) Closure (Thm 2.A) & peel_Rx+ Closure of SF_ORI_H1b.
  Suite 4: Sharp Refutation of 3-perm (and all 6-perm!) 2-Redundant K3-Pruning (incl. full inclusion-minimal pruning)
           on 3-Acyclic Digraphs via G3_ori_sf(m) (n=3m+12 -> 3m+1, sharp at n=24 [13]>12, ratio -> 1).
  Suite 5: New Unconditional Theorem 3.2 (3-OKP Case-H3 Arbitrary-I_H Closure via Multi-Vertex x-swap+).
"""
import random
from fractions import Fraction

# ---------- Core exact bitmask digraph primitives ----------

def ok_acyclic(n, out, S):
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

def Nm_set(n, out, S, V):
    r = 0
    tmp = V
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        if out[u] & S:
            r |= (1 << u)
    return r

def is_independent(out, Q):
    tmp = Q
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        if out[u] & Q:
            return False
    return True

def reach2(out, Q, V):
    r1 = Q | Np_set(out, Q, V)
    return r1 | Np_set(out, r1, V)

def is_qk(n, out, Q, V):
    return is_independent(out, Q) and reach2(out, Q, V) == V

def sources_of(n, out, V):
    in_mask = 0
    tmp = V
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        in_mask |= (out[u] & V)
    return V & ~in_mask

def is_source_free(n, out, V):
    return sources_of(n, out, V) == 0

def is_sink_free(n, out, V):
    tmp = V
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        if (out[u] & V) == 0:
            return False
    return True

def is_strictly_oriented(n, out):
    for u in range(n):
        if (out[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            if ((out[u] >> v) & 1) and ((out[v] >> u) & 1):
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
        srcs = sources_of(n, out, rem)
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
            nb = out[active] & rem
            P |= nb
            rem &= ~((1 << active) | nb)
        else:
            u = (srcs & -srcs).bit_length() - 1
            S_iso |= (1 << u)
            rem &= ~(1 << u)
    return I, P, S_iso, rem

def eval_peel_Rx(n, out, x, A1, A2):
    allV = (1 << n) - 1
    xm = 1 << x
    Rx = allV & ~(xm | out[x])
    Ix, Px, Sisox, Rsfx = peel_sf(n, out, Rx)
    Ux = Sisox & sources_of(n, out, Rx)
    Nmx = Nm_set(n, out, xm, allV)
    sizes = []
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, out, Rsfx, a1, a2)
        for B in (Ix | Q1, Ix | Q2):
            K = (B | Ux) if (B & Nmx) else (B | xm)
            assert is_qk(n, out, K, allV)
            sizes.append(K.bit_count())
    return min(sizes), sizes

def eval_peel_Hpp(n, out, x, A1, A2):
    allV = (1 << n) - 1
    xm = 1 << x
    H = allV & ~xm
    IH, PH, SisoH, RsfH = peel_sf(n, out, H)
    S0 = SisoH & sources_of(n, out, H)
    Nmx = Nm_set(n, out, xm, allV)
    sizes = []
    # Case H2
    if SisoH & Nmx:
        v = ((SisoH & Nmx) & -(SisoH & Nmx)).bit_length() - 1
        for a1, a2 in [(A1, A2), (A2, A1)]:
            Q1, Q2 = two_set_2okp(n, out, RsfH, a1, a2)
            for Q in (Q1, Q2):
                K = IH | Q | (1 << v)
                assert is_qk(n, out, K, allV)
                sizes.append(K.bit_count())
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, out, RsfH, a1, a2)
        for B in (IH | Q1, IH | Q2):
            if is_qk(n, out, B, allV):
                sizes.append(B.bit_count())
            if is_qk(n, out, B | S0, allV):
                sizes.append((B | S0).bit_count())
            if (B & Nmx) == 0:
                K = (B & ~out[x]) | xm
                Usw = (SisoH & ~S0) & ~reach2(out, K, allV)
                if is_qk(n, out, K | Usw, allV):
                    sizes.append((K | Usw).bit_count())
    return min(sizes), sizes

def random_2okp(rng, n, allow_digons=True, allow_sinks=True, require_sf=True):
    n1 = n // 2
    A1 = (1 << n1) - 1
    A2 = ((1 << n) - 1) & ~A1
    out = [0] * n
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            same1 = ((A1 >> u) & 1) and ((A1 >> v) & 1)
            same2 = ((A2 >> u) & 1) and ((A2 >> v) & 1)
            if (same1 or same2) and u > v:
                continue
            if (not allow_digons) and ((out[v] >> u) & 1):
                continue
            if rng.random() < 0.25:
                out[u] |= (1 << v)
    if require_sf:
        for u in range(n):
            if Nm_set(n, out, 1 << u, (1 << n) - 1) == 0:
                cands = [v for v in range(n) if v != u
                         and not ((((A1 >> u) & 1) and ((A1 >> v) & 1) and v > u) or
                                  (((A2 >> u) & 1) and ((A2 >> v) & 1) and v > u))
                         and (allow_digons or not ((out[u] >> v) & 1))]
                if cands:
                    out[rng.choice(cands)] |= (1 << u)
    if not allow_sinks:
        for u in range(n):
            if out[u] == 0:
                cands = [v for v in range(n) if v != u
                         and not ((((A1 >> u) & 1) and ((A1 >> v) & 1) and u > v) or
                                  (((A2 >> u) & 1) and ((A2 >> v) & 1) and u > v))
                         and (allow_digons or not ((out[v] >> u) & 1))]
                if cands:
                    out[u] |= (1 << rng.choice(cands))
    return out, A1, A2

# ---------- Suite 1: Independent Audit of Lane 157 ----------

def suite1_audit_lane157():
    rng = random.Random(16001)
    # 1a. Verify Two-Set Lemma 2.2a+ on 150 random 2-OKP digraphs (incl. sources, digons, sinks)
    for t in range(150):
        n = rng.randint(2, 14)
        out, A1, A2 = random_2okp(rng, n, allow_digons=(t % 2 == 0), allow_sinks=(t % 3 == 0), require_sf=(t % 4 != 0))
        V = (1 << n) - 1
        Q1, Q2 = two_set_2okp(n, out, V, A1, A2)
        assert (Q1 & Q2) == 0
        assert is_qk(n, out, Q1, V)
        assert is_independent(out, Q2)
        assert (reach2(out, Q2, V) & (V & ~sources_of(n, out, V))) == (V & ~sources_of(n, out, V))
        assert ((Q1 | Np_set(out, Q1, V)) | (Q2 | Np_set(out, Q2, V))) == V

    # 1b. Case H3 Subcase-1a Audit Catch: W15_caseH3_IHempty (n=15) & W17_caseH3_sf (n=17)
    # W15_caseH3_IHempty
    n = 15
    out = [0] * n
    for off in (0, 4):
        for u, v in [(0,1),(1,2),(2,0),(1,3),(2,3),(3,0)]:
            out[off+u] |= (1 << (off+v))
    x = 14
    out[3] |= (1 << x); out[7] |= (1 << x)
    out[x] |= (1 << 1) | (1 << 6) | sum(1 << s for s in range(8, 14))
    A1 = (1<<0)|(1<<1)|(1<<4)|(1<<5)|sum(1<<s for s in range(8, 14))
    A2 = (1<<2)|(1<<3)|(1<<6)|(1<<7)
    assert is_source_free(n, out, (1<<n)-1) and is_strictly_oriented(n, out)
    ok_acyclic(n, out, A1); ok_acyclic(n, out, A2)
    IH, PH, SisoH, RsfH = peel_sf(n, out, ((1<<n)-1) & ~(1<<x))
    assert IH == 0 and PH == 0 and SisoH.bit_count() == 6 and RsfH.bit_count() == 8
    assert (Nm_set(n, out, 1<<x, (1<<n)-1) & ~RsfH) == 0  # Pure Case H3
    hpp_min, hpp_all = eval_peel_Hpp(n, out, x, A1, A2)
    rx_min, _ = eval_peel_Rx(n, out, x, A1, A2)
    assert hpp_min == 8 and hpp_min > n // 2 and hpp_all == [8, 8, 8, 8]
    assert rx_min == 2 and rx_min <= n // 2

    # W17_caseH3_sf (sink-free, strictly oriented, Case H3)
    n17 = 17
    out17 = [0] * n17
    for off in (0, 4):
        for u, v in [(0,1),(1,2),(2,0),(1,3),(2,3),(3,0)]:
            out17[off+u] |= (1 << (off+v))
    a, b, x17 = 8, 9, 16
    out17[x17] |= (1<<a) | (1<<1) | (1<<6) | sum(1<<s for s in range(10, 16))
    out17[a] |= (1<<b); out17[b] |= (1<<0)
    for s in range(10, 16): out17[s] |= (1<<b)
    out17[3] |= (1<<x17); out17[7] |= (1<<x17)
    A1_17 = (1<<0)|(1<<1)|(1<<4)|(1<<5)|(1<<a)|(1<<b)|sum(1<<s for s in range(10, 16))
    A2_17 = (1<<2)|(1<<3)|(1<<6)|(1<<7)
    assert is_source_free(n17, out17, (1<<n17)-1) and is_sink_free(n17, out17, (1<<n17)-1) and is_strictly_oriented(n17, out17)
    hpp17_min, hpp17_all = eval_peel_Hpp(n17, out17, x17, A1_17, A2_17)
    rx17_min, _ = eval_peel_Rx(n17, out17, x17, A1_17, A2_17)
    assert hpp17_min == 9 and hpp17_min > n17 // 2 and hpp17_all == [9, 9, 9, 9]
    assert rx17_min == 3 and rx17_min <= n17 // 2

    # 1b'. Verify Case H2 (D6, n=6, 0 digons) and Thm 2.2 / Thm 2.3 invariants
    # x=5 -> a=0 -> b=1 -> v=4 -> x=5; b=1 -> c=2 -> d=3 -> c=2? No, 0 digons: 2->3->4? Use C3: 2->3->4->2 and 1->v=4?
    # Simplest 0-digon Case H2 on n=6: x=5 -> a=0 -> b=1 -> v=2 -> x=5; x=5 -> s=3 -> b=1; and a=0 -> p=4 -> b=1 (all in H except x)
    out6 = [0]*6
    out6[5] |= (1<<0)|(1<<3)
    out6[0] |= (1<<1)|(1<<4)
    out6[1] |= (1<<2)
    out6[2] |= (1<<5)
    out6[3] |= (1<<1)
    out6[4] |= (1<<1)
    A1_6 = (1<<0)|(1<<1)|(1<<2)|(1<<3)|(1<<4); A2_6 = 0
    assert is_source_free(6, out6, 0b111111) and is_strictly_oriented(6, out6)
    ok_acyclic(6, out6, A1_6); ok_acyclic(6, out6, A2_6)
    IH6, PH6, Siso6, Rsf6 = peel_sf(6, out6, 0b011111)
    assert (Siso6 & Nm_set(6, out6, 1<<5, 0b111111)) != 0  # Case H2
    h2_min, _ = eval_peel_Hpp(6, out6, 5, A1_6, A2_6)
    assert h2_min <= 3

    # Thm 2.2 check: D - S_0 is source-free whenever S_0 cap N^-(x) = empty (W17_caseH3_sf)
    IH17, PH17, Siso17, Rsf17 = peel_sf(n17, out17, ((1<<n17)-1) & ~(1<<x17))
    S0_17 = Siso17 & sources_of(n17, out17, ((1<<n17)-1) & ~(1<<x17))
    assert is_source_free(n17, out17, ((1<<n17)-1) & ~S0_17)

    # Thm 2.3 check (Even-n |I_H|=1): Dominated-In-Twin invariants on SF_ORI_H1b(8,8)
    n38, out38, x38, _, _, parts38 = build_SF_ORI_H1b(8, 8)
    a38, _, _, S0_38 = parts38[0], parts38[1], parts38[2], parts38[3]
    assert Nm_set(n38, out38, 1<<S0_38[0], (1<<n38)-1) == Nm_set(n38, out38, 1<<a38, (1<<n38)-1)
    assert (out38[S0_38[0]] & ~out38[a38]) == 0

    # 1c. Verify Thm 2.1 (Zero Multi-Layer Sinks) constructive lift on 50 random odd-n & even-n digraphs
    lifts_checked = 0
    for t in range(50):
        # Build odd-n digraph with a depth-2 sink w -> Z(D)
        n_core = rng.choice([6, 8, 10])
        out_c, A1_c, A2_c = random_2okp(rng, n_core, allow_digons=True, allow_sinks=False, require_sf=True)
        n_tot = n_core + 3  # odd! w = n_core, z1 = n_core+1, z2 = n_core+2
        out_m = out_c + [0, 0, 0]
        w, z1, z2 = n_core, n_core+1, n_core+2
        out_m[0] |= (1 << w)
        out_m[w] |= (1 << z1) | (1 << z2)
        if t % 2 == 0:
            out_m[1] |= (1 << z2)  # z2 has another in-neighbor, z1 unique to w
        V_all = (1 << n_tot) - 1
        assert is_source_free(n_tot, out_m, V_all)
        # Compute S = {w} u {z in Z(D) : N^-(z) = {w}}, pad with 1 sink if |S|=1
        S = (1 << w)
        for z in (z1, z2):
            if Nm_set(n_tot, out_m, 1 << z, V_all) == (1 << w):
                S |= (1 << z)
        if S.bit_count() == 1:
            S |= (1 << z1)
        V_sub = V_all & ~S
        assert is_source_free(n_tot, out_m, V_sub)
        # Find any QK Q' of V_sub of size <= floor(|V_sub|/2) using 2-OKP Two-Set
        Q1s, Q2s = two_set_2okp(n_tot, out_m, V_sub, A1_c, A2_c | (1<<z1) | (1<<z2))
        Qp = Q1s if Q1s.bit_count() <= Q2s.bit_count() else Q2s
        assert is_qk(n_tot, out_m, Qp, V_sub) and Qp.bit_count() <= V_sub.bit_count() // 2
        # Lift Qp to D
        if (Np_set(out_m, Qp, V_all) >> w) & 1:
            Q_lift = Qp
        else:
            Q_lift = (Qp & ~out_m[w]) | (1 << w)
        assert is_qk(n_tot, out_m, Q_lift, V_all) and Q_lift.bit_count() <= n_tot // 2
        lifts_checked += 1

    # 1d. Verify Lane 157 Thm 3.1 edge note: C3 + {a} (0->1->2->0, 0->a->1) has d^+(a)=1 yet static Q1={1} misses a
    out4 = [0]*4
    out4[0] = (1<<1)|(1<<3); out4[1] = (1<<2); out4[2] = (1<<0); out4[3] = (1<<1)
    Q1_c3, Q2_c3 = two_set_2okp(4, out4, 0b0111, 0b0011, 0b0100)
    assert Q1_c3 == (1<<1) and Q2_c3 == (1<<2)
    assert not is_qk(4, out4, Q1_c3, 0b1111)  # static Q1={1} misses a=3 at dist 3!
    assert is_qk(4, out4, (1<<0), 0b1111) and is_qk(4, out4, (1<<2)|(1<<3), 0b1111)  # true 2-disj cover exists

    print(f"[PASS] Suite 1 (Lane 157 Audit): Two-Set 150/150; Case H3 Subcase-1a catch W15 (n=15, I_H=0: peel_H++=8>7, Rx=2) & W17_sf (n=17: peel_H++=9>8, Rx=3); Thm 2.1 lifts {lifts_checked}/50; Thm 3.1 C3+a note verified.")

# ---------- Suite 2: Almost-2-OKP SF_ORI_H1b(k, p) Refutation of peel_Rx + peel_H++ ----------

def build_SF_ORI_H1b(k, p_half):
    idx = 0
    x = idx; idx += 1
    a = idx; idx += 1
    b = idx; idx += 1
    S0 = list(range(idx, idx + k)); idx += k
    w1, y1, v1 = idx, idx+1, idx+2; idx += 3
    w2, y2, v2 = idx, idx+1, idx+2; idx += 3
    g0, g1, g2, g3 = idx, idx+1, idx+2, idx+3; idx += 4
    U1 = list(range(idx, idx + p_half)); idx += p_half
    U2 = list(range(idx, idx + p_half)); idx += p_half
    c = idx; idx += 1
    n = idx
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)

    add(x, a); add(a, b); add(b, x)
    for s in S0: add(x, s); add(s, b)
    add(b, c); add(c, v1)
    for (w, y, v) in [(w1, y1, v1), (w2, y2, v2)]:
        add(w, y); add(y, v); add(v, w)
    add(g0, g1); add(g1, g2); add(g2, g0); add(g1, g3); add(g2, g3); add(g3, g0)
    add(x, y1); add(x, v2); add(x, g0); add(x, g3)
    for u in U1: add(g0, u); add(u, c)
    for u in U2: add(g3, u); add(u, c)

    A1 = sum(1 << u for u in ([a] + S0 + [w1, y1, w2, y2, g0, g1] + U2 + [c]))
    A2 = sum(1 << u for u in ([b] + [v1, v2, g2, g3] + U1))
    return n, out, x, A1, A2, (a, b, c, S0, w1, y1, v1, w2, y2, v2, g0, g1, g2, g3, U1, U2)

def suite2_almost2okp_refutation():
    # Sharp boundary k=p=6: n=32, both return 16 <= 16
    n32, out32, x32, A1_32, A2_32, _ = build_SF_ORI_H1b(6, 6)
    assert n32 == 32
    rx32, _ = eval_peel_Rx(n32, out32, x32, A1_32, A2_32)
    hpp32, _ = eval_peel_Hpp(n32, out32, x32, A1_32, A2_32)
    assert rx32 == 16 and hpp32 == 16 and Fraction(16, 32) == Fraction(1, 2)

    for k, ph in [(7, 7), (8, 8), (9, 9), (10, 10)]:
        n, out, x, A1, A2, parts = build_SF_ORI_H1b(k, ph)
        assert n == 14 + k + 2 * ph
        allV = (1 << n) - 1
        assert is_source_free(n, out, allV) and is_sink_free(n, out, allV) and is_strictly_oriented(n, out)
        ok_acyclic(n, out, A1); ok_acyclic(n, out, A2)
        # Verify Case H1b
        IH, PH, SisoH, RsfH = peel_sf(n, out, allV & ~(1 << x))
        Nmx = Nm_set(n, out, 1 << x, allV)
        assert (Nmx & PH) != 0 and (Nmx & (IH | SisoH)) == 0
        rx_min, rx_all = eval_peel_Rx(n, out, x, A1, A2)
        hpp_min, hpp_all = eval_peel_Hpp(n, out, x, A1, A2)
        half = n // 2
        assert rx_min == 4 + 2 * ph and hpp_min == 4 + k + ph
        assert rx_min > half and hpp_min > half
        assert rx_all == [rx_min]*4 and hpp_all == [hpp_min]*4
        a, b, c, S0, w1, y1, v1, w2, y2, v2, g0, g1, g2, g3, U1, U2 = parts
        Q_small = (1<<x) | (1<<c) | (1<<y2) | (1<<g2)
        assert is_qk(n, out, Q_small, allV) and Q_small.bit_count() == 4
    assert Fraction(18, 35) > Fraction(1, 2) and Fraction(20, 38) > Fraction(1, 2)
    print("[PASS] Suite 2 (Almost-2-OKP Case H1b Refutation): sharp boundary (6,6) n=32 [16,16<=16]; refuted at (7,7) n=35 [18,18>17], (8,8) n=38 [20,20>19], (9,9) n=41 [22,22>20], (10,10) n=44 [24,24>22] (0 sinks, 0 digons; true QK=4).")

# ---------- Suite 3: New Hereditary Theorem 2.A & peel_Rx+ ----------

def suite3_thm2A_and_peelRxPlus():
    # Verify Thm 2.A on SF_ORI_H1b(8, 8) (n=38 even): s in S0 has N^+(s)={b} <= N^-(x) = N^-(N^-(s))!
    n, out, x, A1, A2, parts = build_SF_ORI_H1b(8, 8)
    a, b, c, S0, w1, y1, v1, w2, y2, v2, g0, g1, g2, g3, U1, U2 = parts
    allV = (1 << n) - 1
    s = S0[0]
    V_minus_s = allV & ~(1 << s)
    assert is_source_free(n, out, V_minus_s)
    Nm_s = Nm_set(n, out, 1 << s, allV)
    Nm_Nm_s = Nm_set(n, out, Nm_s, allV)
    assert (out[s] & ~Nm_Nm_s) == 0  # N^+(s) <= N^-(N^-(s))!

    # Verify constructive lift of Thm 2.A on 40 random even-n digraphs satisfying N^+(s) <= N^-(N^-(s))
    rng = random.Random(16003)
    for t in range(40):
        n_sub = rng.choice([7, 9, 11])  # odd -> total n = n_sub + 1 is even!
        out_c, A1_c, A2_c = random_2okp(rng, n_sub, allow_digons=True, allow_sinks=True, require_sf=True)
        n_tot = n_sub + 1
        s_v = n_sub
        out_m = out_c + [0]
        # Pick x_v = 0 as in-neighbor of s_v; out-neighbors of s_v are a subset of N^-(x_v)
        out_m[0] |= (1 << s_v)
        Nm0 = Nm_set(n_sub, out_c, 1 << 0, (1 << n_sub) - 1)
        out_m[s_v] = Nm0  # every out-neighbor of s_v points to 0 -> s_v
        V_all = (1 << n_tot) - 1
        V_sub = (1 << n_sub) - 1
        assert is_source_free(n_tot, out_m, V_all) and is_source_free(n_tot, out_m, V_sub)
        Q1s, Q2s = two_set_2okp(n_tot, out_m, V_sub, A1_c, A2_c)
        Qp = Q1s if Q1s.bit_count() <= Q2s.bit_count() else Q2s
        assert is_qk(n_tot, out_m, Qp, V_sub) and Qp.bit_count() <= n_sub // 2
        if (reach2(out_m, Qp, V_all) >> s_v) & 1:
            Q_lift = Qp
        else:
            assert (Qp & (out_m[s_v] | (1 << 0))) == 0
            Q_lift = Qp | (1 << s_v)
        assert is_qk(n_tot, out_m, Q_lift, V_all) and Q_lift.bit_count() <= n_tot // 2

    # Verify peel_Rx+ (when N^-_D(x) <= N^{++}_D(x)) closes SF_ORI_H1b(k, k) for k=7,8,9,10 at size 5
    for k in (7, 8, 9, 10):
        nk, outk, xk, A1k, A2k, _ = build_SF_ORI_H1b(k, k)
        allVk = (1 << nk) - 1
        xmk = 1 << xk
        Npx = outk[xk]
        Nppx = Np_set(outk, Npx, allVk) & ~(xmk | Npx)
        Nmx = Nm_set(nk, outk, xmk, allVk)
        assert (Nmx & ~Nppx) == 0  # N^-_D(x) <= N^{++}_D(x)
        Rsafe = allVk & ~(xmk | Npx | Nmx)
        rem = Rsafe
        while True:
            srcs = sources_of(nk, outk, rem) & Nppx
            if not srcs:
                break
            rem &= ~srcs
        I_s, P_s, Siso_s, Rsf_s = peel_sf(nk, outk, rem)
        Q1s, Q2s = two_set_2okp(nk, outk, Rsf_s, A1k, A2k)
        K_rxp = xmk | I_s | Siso_s | Q1s
        assert is_qk(nk, outk, K_rxp, allVk) and K_rxp.bit_count() == 5 and 5 <= nk // 2
    print("[PASS] Suite 3 (Thm 2.A & peel_Rx+): Even-n N^+(s)<=N^-(N^-(s)) kills SF_ORI_H1b(2j,2j) & verified 40/40 lifts; peel_Rx+ closes SF_ORI_H1b(7..10) at size 5.")

# ---------- Suite 4: Sharp Refutation of 3-Perm & 6-Perm 2-Redundant K3-Pruning ----------

def build_G3_ori_sf(m):
    idx = 0
    k = [0]*3; y = [0]*3; b = [0]*3; p = [0]*3; U = [[] for _ in range(3)]
    for c in range(3):
        k[c] = idx; idx += 1
        y[c] = idx; idx += 1
        b[c] = idx; idx += 1
        p[c] = idx; idx += 1
        U[c] = list(range(idx, idx + m)); idx += m
    n = idx
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    A = [0, 0, 0]
    for c in range(3):
        A[c] |= (1 << k[c]) | (1 << b[c]) | (1 << y[(c+1)%3]) | (1 << p[(c+2)%3])
        for u in U[c]:
            A[c] |= (1 << u)
    for c in range(3):
        cp1 = (c + 1) % 3
        cp2 = (c + 2) % 3
        add(k[c], y[cp1]); add(k[c], b[c]); add(k[c], p[cp2]); add(k[c], k[cp1])
        add(k[c], y[c])
        add(y[c], b[cp1])
        for u in U[cp1]: add(y[c], u)
        add(b[c], p[c]); add(b[c], k[cp2]); add(b[c], k[cp1])
        for u in U[c]: add(u, p[c])
        add(p[c], k[c])
    return n, out, A, (k, y, b, p, U)

def pruned_k3_perm(n, out, A, p1, p2, p3, prune_all):
    allV = (1 << n) - 1
    K3 = ok_acyclic(n, out, A[p3])
    R = allV & ~(K3 | Np_set(out, K3, allV))
    I, P, S_iso, R_sf = peel_sf(n, out, R)
    U = S_iso & sources_of(n, out, R)
    Q1, Q2 = two_set_2okp(n, out, R_sf, A[p1], A[p2])
    best = n
    for Qbase in (I | Q1, I | Q2):
        C = K3; Q = Qbase
        while True:
            hit = C & Np_set(out, Q, allV)
            newC = C & ~hit
            addU = U & ~reach2(out, Q | newC, allV)
            if newC == C and addU == 0:
                break
            C = newC; Q |= addU
        fullQ = Q | C
        assert is_qk(n, out, fullQ, allV)
        cand = fullQ if prune_all else C
        changed = True
        while changed:
            changed = False
            t = cand & fullQ
            while t:
                v = (t & -t).bit_length() - 1
                t &= t - 1
                testQ = fullQ & ~(1 << v)
                if is_qk(n, out, testQ, allV):
                    fullQ = testQ
                    changed = True
                    break
        best = min(best, fullQ.bit_count())
    return best

def suite4_refute_2red_k3():
    perms6 = [(0,1,2),(1,2,0),(2,0,1),(1,0,2),(2,1,0),(0,2,1)]
    for m in [4, 5, 6, 8, 10]:
        n, out, A, (k, y, b, p, U) = build_G3_ori_sf(m)
        assert n == 3 * m + 12
        allV = (1 << n) - 1
        assert is_source_free(n, out, allV) and is_sink_free(n, out, allV) and is_strictly_oriented(n, out)
        for c in range(3):
            ok_acyclic(n, out, A[c])
        res_k3 = [pruned_k3_perm(n, out, A, p1, p2, p3, False) for (p1, p2, p3) in perms6]
        res_all = [pruned_k3_perm(n, out, A, p1, p2, p3, True) for (p1, p2, p3) in perms6]
        assert res_k3 == [3*m + 1]*6 and res_all == [3*m + 1]*6
        assert 3*m + 1 > n // 2
        # Verify explicit inclusion-minimal QK {b[1]} u U[0] u U[1] u U[2] of size 3m+1
        Q_min_big = (1 << b[1]) | sum(1 << u for c in range(3) for u in U[c])
        assert is_qk(n, out, Q_min_big, allV) and Q_min_big.bit_count() == 3*m + 1
        for v in range(n):
            if (Q_min_big >> v) & 1:
                assert not is_qk(n, out, Q_min_big & ~(1 << v), allV)
        # Verify true QK of size 2: {k[0], y[2]}? Check!
        Q_tiny = (1<<k[0]) | (1<<y[2]) | (1<<p[1])
        # Check {k[0], y[2]} directly first:
        Q2_tiny = (1<<k[0]) | (1<<y[2])
        if is_qk(n, out, Q2_tiny, allV):
            assert Q2_tiny.bit_count() == 2
        else:
            assert is_qk(n, out, Q_tiny, allV) and Q_tiny.bit_count() == 3
    r4 = Fraction(3*4 + 1, 3*4 + 12)
    r10 = Fraction(3*10 + 1, 3*10 + 12)
    assert r4 == Fraction(13, 24) and r4 > Fraction(1, 2)
    assert r10 == Fraction(31, 42) and r10 > Fraction(2, 3)
    print(f"[PASS] Suite 4 (3-Acyclic 2-Redundant K3-Pruning Refuted to Ratio->1): G3_ori_sf(4) n=24 [13]*6>12 ({r4}), G3_ori_sf(10) n=42 [31]*6>21 ({r10}); 0 sinks, 0 digons; true QK<=3.")

# ---------- Suite 5: New Unconditional Theorem 3.2 (3-OKP Case-H3 Arbitrary-I_H) ----------

def suite5_thm32_3okp_arbitrary_IH():
    rng = random.Random(16005)
    verified = 0
    for t in range(120):
        # Build D_core = R_sf u A3 where R_sf is source-free 2-OKP and A3 is acyclic,
        # plus arbitrary I_H -> P_H -> S_iso\S_0 and A3 -> (I_H u S_0) with d^-_{A3}(a) <= 1 for a in I_H!
        n_r = rng.randint(4, 8)
        n_a3 = rng.randint(1, 3)
        n_ih = rng.randint(1, 3)
        n_ph = n_ih + rng.randint(0, 2)
        n_s0 = rng.randint(1, 4)
        n_siso_other = rng.randint(0, 3)
        n = n_r + n_a3 + n_ih + n_ph + n_s0 + n_siso_other
        while True:
            out_r, A1_r, A2_r = random_2okp(rng, n_r, allow_digons=(t % 2 == 0), allow_sinks=True, require_sf=True)
            if is_source_free(n_r, out_r, (1 << n_r) - 1):
                break
        out = out_r + [0] * (n - n_r)
        Rsf_idx = list(range(0, n_r))
        A3_idx = list(range(n_r, n_r + n_a3))
        IH_idx = list(range(n_r + n_a3, n_r + n_a3 + n_ih))
        PH_idx = list(range(n_r + n_a3 + n_ih, n_r + n_a3 + n_ih + n_ph))
        S0_idx = list(range(n_r + n_a3 + n_ih + n_ph, n_r + n_a3 + n_ih + n_ph + n_s0))
        Soth_idx = list(range(n_r + n_a3 + n_ih + n_ph + n_s0, n))

        Rsf_mask = (1 << n_r) - 1
        Q1, Q2 = two_set_2okp(n, out, Rsf_mask, A1_r, A2_r)
        T1, T2 = Q1, Q2
        NpQ1 = Np_set(out, Q1, Rsf_mask) & ~(Q1 | Q2)
        NpQ2 = Np_set(out, Q2, Rsf_mask) & ~(Q1 | Q2)
        for i, a in enumerate(A3_idx):
            if i % 3 == 0 and NpQ2:
                # Put a in T1 (no arcs to/from T1), 2-reached by T2 via NpQ2
                u2 = (NpQ2 & -NpQ2).bit_length() - 1
                out[u2] |= (1 << a)
                T1 |= (1 << a)
            elif i % 3 == 1 and NpQ1:
                # Put a in T2 (no arcs to/from T2), 2-reached by T1 via NpQ1
                u1 = (NpQ1 & -NpQ1).bit_length() - 1
                out[u1] |= (1 << a)
                T2 |= (1 << a)
            else:
                # a not in T1 u T2; 1-reached by Q1 and 2-reached by Q2
                u1 = (Q1 & -Q1).bit_length() - 1
                u2 = (Q2 & -Q2).bit_length() - 1
                out[u1] |= (1 << a)
                out[u2] |= (1 << a)
            for v in Rsf_idx:
                if not (((T1 | T2) >> v) & 1) and rng.random() < 0.25:
                    out[a] |= (1 << v)
        Dcore_mask = Rsf_mask | sum(1 << a for a in A3_idx)
        assert is_qk(n, out, T1, Dcore_mask) and is_qk(n, out, T2, Dcore_mask) and (T1 & T2) == 0
        A3_mask = sum(1 << a for a in A3_idx)
        assert (A3_mask & ~((T1 | Np_set(out, T1, Dcore_mask)) | (T2 | Np_set(out, T2, Dcore_mask)))) == 0

        # Wire I_H -> P_H (each a in I_H has >=1 private out-neighbor in P_H), and A3 -> I_H with d^-_{A3}(a) <= 1!
        for idx_i, a in enumerate(IH_idx):
            out[a] |= (1 << PH_idx[idx_i])
            for p_v in PH_idx[n_ih:]:
                if rng.random() < 0.5:
                    out[a] |= (1 << p_v)
            # Exactly 1 in-neighbor in A3 (so d^-_{A3}(a) <= 1!)
            out[rng.choice(A3_idx)] |= (1 << a)
        for p_v in PH_idx[n_ih:]:
            out[rng.choice(IH_idx)] |= (1 << p_v)
            # optional arcs from P_H to R_sf or Soth
            if rng.random() < 0.4:
                out[p_v] |= (1 << rng.choice(Rsf_idx))
        # Wire S0 (each s in S0 has in-neighbor in A3, optional out-neighbors in P_H)
        for s in S0_idx:
            out[rng.choice(A3_idx)] |= (1 << s)
            for p_v in PH_idx:
                if rng.random() < 0.4:
                    out[s] |= (1 << p_v)
        # Wire Soth (each u in Soth has in-neighbor in P_H, optional out-neighbors in P_H)
        for u in Soth_idx:
            out[rng.choice(PH_idx)] |= (1 << u)
            for p_v in PH_idx:
                if rng.random() < 0.3:
                    out[u] |= (1 << p_v)

        allV = (1 << n) - 1
        H_mask = allV & ~A3_mask
        assert is_source_free(n, out, allV)
        # Verify multi-vertex x-swap+ lifting (Theorem 3.2)!
        IH_m = sum(1 << u for u in IH_idx)
        PH_m = sum(1 << u for u in PH_idx)
        Siso_m = sum(1 << u for u in (S0_idx + Soth_idx))
        # Verify Case H3 & peeling invariants directly
        assert (Nm_set(n, out, A3_mask, H_mask) & ~Rsf_mask) == 0
        assert (Np_set(out, Siso_m, H_mask) & (IH_m | Rsf_mask | Siso_m)) == 0
        assert (Np_set(out, IH_m, H_mask) & ~PH_m) == 0
        R1 = IH_m & Np_set(out, T1 & A3_mask, allV)
        R2 = IH_m & Np_set(out, T2 & A3_mask, allV)
        assert (R1 & R2) == 0  # guaranteed by d^-_{A3}(a) <= 1 and T1 cap T2 = empty
        B1p = T1 | (IH_m & ~R1)
        B2p = T2 | (IH_m & ~R2)
        U1 = Siso_m & ~reach2(out, B1p, allV)
        U2 = Siso_m & ~reach2(out, B2p, allV)
        assert (U1 & U2) == 0
        K1 = B1p | U1
        K2 = B2p | U2
        assert is_qk(n, out, K1, allV) and is_qk(n, out, K2, allV)
        surplus_H = n_ph - n_ih
        assert K1.bit_count() + K2.bit_count() <= n - surplus_H - R1.bit_count() - R2.bit_count()
        assert min(K1.bit_count(), K2.bit_count()) <= n // 2
        verified += 1
    print(f"[PASS] Suite 5 (New Unconditional Thm 3.2 — 3-OKP Case-H3 Arbitrary-I_H): {verified}/120 verified (digons, sinks, arbitrary I_H, S_0, S_iso\\S_0).")

if __name__ == "__main__":
    suite1_audit_lane157()
    suite2_almost2okp_refutation()
    suite3_thm2A_and_peelRxPlus()
    suite4_refute_2red_k3()
    suite5_thm32_3okp_arbitrary_IH()
    print("ALL 5 EXACT VERIFICATION SUITES PASSED (exit 0).")
