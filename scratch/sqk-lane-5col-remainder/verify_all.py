from fractions import Fraction
import random

def make_masks(n, arcs):
    out = [0]*n
    inn = [0]*n
    adj = [0]*n
    for u, v in arcs:
        assert u != v
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return out, inn, adj

def N1(S, out, n):
    r = S
    for u in range(n):
        if (S >> u) & 1:
            r |= out[u]
    return r

def N2(S, out, n):
    return N1(N1(S, out, n), out, n)

def is_indep(S, adj, n):
    for u in range(n):
        if ((S >> u) & 1) and (adj[u] & S):
            return False
    return True

def is_qk(S, out, adj, n):
    all_m = (1 << n) - 1
    return S != 0 and is_indep(S, adj, n) and N2(S, out, n) == all_m

def is_bipartite(M, adj, n):
    vs = [u for u in range(n) if (M >> u) & 1]
    col = {}
    for s in vs:
        if s in col:
            continue
        col[s] = 0
        q = [s]
        while q:
            u = q.pop()
            for v in vs:
                if (adj[u] >> v) & 1:
                    if v not in col:
                        col[v] = 1 - col[u]
                        q.append(v)
                    elif col[v] == col[u]:
                        return False
    return True

def has_pure_c3(M, out, inn, n):
    vs = [u for u in range(n) if (M >> u) & 1]
    for a in vs:
        for b in vs:
            if b > a and ((out[a] >> b) & 1) and not ((inn[a] >> b) & 1):
                for c in vs:
                    if c > a and ((out[b] >> c) & 1) and not ((inn[b] >> c) & 1) and ((out[c] >> a) & 1) and not ((inn[c] >> a) & 1):
                        return True
    return False

def find_out_kernel(M, out, inn, adj, n):
    def rec(avail, uncov):
        if uncov == 0:
            return 0
        best_v, best_c = -1, 100
        u = uncov
        while u:
            lsb = u & -u
            v = lsb.bit_length() - 1
            doms = (inn[v] | lsb) & avail
            c = doms.bit_count()
            if c == 0:
                return None
            if c < best_c:
                best_c, best_v = c, v
                if c == 1:
                    break
            u ^= lsb
        doms = (inn[best_v] | (1 << best_v)) & avail
        while doms:
            lsb = doms & -doms
            w = lsb.bit_length() - 1
            sub = rec(avail & ~(adj[w] | lsb), uncov & ~(out[w] | lsb))
            if sub is not None:
                return sub | lsb
            doms ^= lsb
        return None
    return rec(M, M)

def is_out_kp(M, out, inn, adj, n):
    if is_bipartite(M, adj, n):
        return True
    if has_pure_c3(M, out, inn, n):
        return False
    if find_out_kernel(M, out, inn, adj, n) is None:
        return False
    vs = [u for u in range(n) if (M >> u) & 1]
    m = len(vs)
    for mask in range(1, 1 << m):
        sub = 0
        for i in range(m):
            if (mask >> i) & 1:
                sub |= (1 << vs[i])
        if sub.bit_count() >= 3 and not is_bipartite(sub, adj, n):
            if find_out_kernel(sub, out, inn, adj, n) is None:
                return False
    return True

def enum_all_indep_qks(n, out, adj):
    all_m = (1 << n) - 1
    all_qks = []
    max_qks = []
    def rec(idx, S, cand):
        if cand == 0:
            if S and N2(S, out, n) == all_m:
                all_qks.append(S)
                is_max = True
                for u in range(n):
                    if not ((S >> u) & 1) and (adj[u] & S) == 0:
                        is_max = False
                        break
                if is_max:
                    max_qks.append(S)
            return
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        rec(idx + 1, S, cand ^ lsb)
        rec(idx + 1, S | lsb, cand & ~(adj[v] | lsb))
    rec(0, 0, all_m)
    return all_qks, max_qks

def exact_chi(n, adj):
    order = sorted(range(n), key=lambda u: -adj[u].bit_count())
    def can_col(k):
        c = [-1]*n
        def rec(i):
            if i == n:
                return True
            u = order[i]
            used = 0
            for v in range(n):
                if ((adj[u] >> v) & 1) and c[v] != -1:
                    used |= (1 << c[v])
            for col in range(k):
                if not ((used >> col) & 1):
                    c[u] = col
                    if rec(i + 1):
                        return True
                    c[u] = -1
            return False
        return rec(0)
    return next(k for k in range(1, n + 1) if can_col(k))

def verify_fsqk_dist(n, out, adj, dist):
    """Verify dist = [(S_mask, Fraction), ...] is a valid FSQK <= 1/2 distribution."""
    assert sum(p for _, p in dist) == Fraction(1, 1)
    for S, p in dist:
        assert p >= 0
        assert is_qk(S, out, adj, n), f"S={bin(S)} is not a QK!"
    max_prob = Fraction(0, 1)
    for v in range(n):
        pv = sum(p for S, p in dist if (S >> v) & 1)
        assert pv <= Fraction(1, 2), f"Vertex {v} has prob {pv} > 1/2"
        if pv > max_prob:
            max_prob = pv
    return max_prob

# ============================================================================
# SUITE 1: Lemma B (Out-Kernel Remainder => Pair-Split, including digons)
# ============================================================================
def suite1_lemma_b():
    rng = random.Random(101)
    checked = 0
    for _ in range(300):
        n = rng.randint(5, 10)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.25:
                    arcs.append((i, j))
                elif r < 0.50:
                    arcs.append((j, i))
                elif r < 0.60:
                    arcs.append((i, j))
                    arcs.append((j, i))
        out, inn, adj = make_masks(n, arcs)
        all_m = (1 << n) - 1
        # Find any CL QK S1
        def cl(M):
            if M == 0:
                return 0
            lsb = M & -M
            v = lsb.bit_length() - 1
            S = cl(M & ~(out[v] | lsb))
            return S if (S & inn[v]) else (S | lsb)
        S1 = cl(all_m)
        assert is_qk(S1, out, adj, n)
        R = all_m & ~N1(S1, out, n)
        K = find_out_kernel(R, out, inn, adj, n)
        if K is not None:
            S2 = K | (S1 & ~N1(K, out, n))
            assert is_qk(S2, out, adj, n), "Lemma B failed: S2 not QK!"
            assert (N1(S1, out, n) | N1(S2, out, n)) == all_m, "Lemma B failed: not Pair-Split!"
            checked += 1
    print(f"[PASS] Suite 1 (Lemma B: Out-Kernel Remainder => Pair-Split): verified {checked} instances (incl. digons).")

# ============================================================================
# SUITE 2: Exact Refutations of 6-Colorable Bipartite / Out-KP / Out-Kernel Remainder
# ============================================================================
def suite2_6col_refutations():
    # Witness 1: G13 (n=13, exact chi=6, 0/27 QKs bipartite)
    arcs13 = [(0,1),(0,3),(0,8),(0,9),(0,10),(0,11),(1,4),(1,6),(1,10),(2,0),(2,4),(2,5),(2,6),
              (3,1),(3,2),(3,6),(3,7),(3,8),(3,12),(4,0),(4,3),(4,5),(4,6),(4,7),(4,11),(4,12),
              (5,0),(5,3),(6,8),(7,0),(7,5),(7,6),(7,9),(7,10),(7,11),(8,1),(8,4),(8,5),(8,7),
              (8,9),(8,10),(9,1),(9,2),(9,4),(9,6),(9,11),(10,3),(10,5),(10,12),(11,1),(11,2),
              (11,3),(11,6),(11,8),(11,10),(11,12),(12,1),(12,7),(12,8),(12,9)]
    out13, inn13, adj13 = make_masks(13, arcs13)
    # Verify oriented (no digons) and proper 6-coloring i%6
    for u, v in arcs13:
        assert (u % 6) != (v % 6)
        assert not ((out13[v] >> u) & 1)
    chi13 = exact_chi(13, adj13)
    assert chi13 == 6
    all13, max13 = enum_all_indep_qks(13, out13, adj13)
    all_m13 = (1 << 13) - 1
    bip13 = sum(1 for S in all13 if is_bipartite(all_m13 & ~N1(S, out13, 13), adj13, 13))
    okp13 = sum(1 for S in all13 if is_out_kp(all_m13 & ~N1(S, out13, 13), out13, inn13, adj13, 13))
    outk13 = sum(1 for S in all13 if find_out_kernel(all_m13 & ~N1(S, out13, 13), out13, inn13, adj13, 13) is not None)
    assert bip13 == 0 and okp13 > 0 and outk13 > 0
    print(f"[PASS] Suite 2a (G13, 6-col Bipartite Remainder REFUTED): n=13, |A|={len(arcs13)}, chi={chi13}, "
          f"all_qks={len(all13)}, max_qks={len(max13)}, bip=0, outkp={okp13}, outk={outk13}.")

    # Witness 2: G18_okp (n=18, 6-col, 0 QKs C3-free => 0 QKs out-KP!)
    arcs18_okp = [
        (0,1),(0,4),(0,7),(0,8),(0,10),(0,11),(0,14),(0,16),(1,4),(1,14),(1,16),(1,17),
        (2,1),(2,9),(3,1),(3,2),(3,5),(3,8),(3,11),(3,14),(4,2),(4,12),(5,0),(5,1),(5,2),
        (5,4),(5,6),(5,12),(5,13),(5,15),(6,1),(6,2),(6,3),(6,4),(6,11),(6,14),(6,15),(6,17),
        (7,6),(7,11),(7,12),(7,17),(8,1),(8,5),(8,6),(8,9),(8,10),(8,11),(8,12),(8,13),(8,17),
        (9,0),(9,1),(9,4),(9,5),(9,7),(9,10),(9,11),(9,12),(10,1),(10,2),(10,3),(10,5),(10,6),
        (10,7),(10,11),(10,13),(10,15),(10,17),(11,1),(11,13),(11,16),(12,1),(12,2),(12,10),
        (12,11),(12,14),(12,17),(13,0),(13,2),(13,3),(13,4),(13,6),(13,9),(13,12),(13,16),(13,17),
        (14,4),(14,5),(14,7),(14,9),(14,10),(14,11),(14,13),(15,0),(15,1),(15,2),(15,7),(15,8),
        (15,11),(15,12),(15,13),(15,14),(16,2),(16,3),(16,5),(16,6),(16,8),(16,12),(16,15),
        (17,0),(17,2),(17,4),(17,9),(17,14),(17,15),(17,16)
    ]
    out18a, inn18a, adj18a = make_masks(18, arcs18_okp)
    for u, v in arcs18_okp:
        assert (u % 6) != (v % 6)
        assert not ((out18a[v] >> u) & 1)
    chi18a = exact_chi(18, adj18a)
    all18a, max18a = enum_all_indep_qks(18, out18a, adj18a)
    all_m18 = (1 << 18) - 1
    c3f18a = sum(1 for S in all18a if not has_pure_c3(all_m18 & ~N1(S, out18a, 18), out18a, inn18a, 18))
    outk18a = sum(1 for S in all18a if find_out_kernel(all_m18 & ~N1(S, out18a, 18), out18a, inn18a, adj18a, 18) is not None)
    assert c3f18a == 0
    print(f"[PASS] Suite 2b (G18_okp, 6-col Out-KP Remainder REFUTED): n=18, |A|={len(arcs18_okp)}, chi={chi18a}, "
          f"all_qks={len(all18a)}, max_qks={len(max18a)}, c3free=0, outk_all={outk18a}.")

    # Witness 3: G18_outk0 (n=18, 6-col, check ALL QKs for Out-Kernel Remainder & Pair-Split!)
    arcs18_outk0 = [
        (0,3),(0,8),(0,14),(0,16),(1,0),(1,2),(1,5),(1,9),(1,11),(1,14),(1,16),(1,17),
        (2,3),(2,6),(2,7),(2,12),(2,13),(3,1),(3,5),(3,8),(3,11),(4,0),(4,1),(4,2),(4,3),
        (4,5),(4,8),(5,0),(5,2),(5,6),(5,7),(5,12),(5,14),(5,15),(5,16),(6,1),(6,3),(6,9),
        (6,14),(6,15),(6,17),(7,0),(7,3),(7,4),(7,6),(7,11),(8,1),(8,5),(8,6),(8,7),(8,10),
        (8,11),(8,13),(8,17),(9,0),(9,2),(9,5),(9,8),(9,10),(9,11),(9,12),(10,0),(10,1),(10,2),
        (10,3),(10,5),(10,6),(10,7),(10,11),(10,13),(10,15),(10,17),(11,2),(11,6),(11,12),
        (11,14),(11,16),(12,1),(12,4),(12,7),(12,8),(12,10),(12,14),(12,16),(12,17),(13,0),
        (13,3),(13,4),(13,5),(13,6),(13,9),(13,11),(13,12),(13,16),(13,17),(14,3),(14,4),
        (14,9),(14,10),(14,13),(15,0),(15,1),(15,2),(15,4),(15,7),(15,8),(15,12),(15,13),
        (15,14),(16,2),(16,3),(16,6),(16,7),(16,8),(16,15),(17,0),(17,2),(17,4),(17,9),
        (17,14),(17,15),(17,16)
    ]
    out18b, inn18b, adj18b = make_masks(18, arcs18_outk0)
    for u, v in arcs18_outk0:
        assert (u % 6) != (v % 6)
        assert not ((out18b[v] >> u) & 1)
    chi18b = exact_chi(18, adj18b)
    all18b, max18b = enum_all_indep_qks(18, out18b, adj18b)
    c3f18b = sum(1 for S in all18b if not has_pure_c3(all_m18 & ~N1(S, out18b, 18), out18b, inn18b, 18))
    outk18b_all = sum(1 for S in all18b if find_out_kernel(all_m18 & ~N1(S, out18b, 18), out18b, inn18b, adj18b, 18) is not None)
    outk18b_max = sum(1 for S in max18b if find_out_kernel(all_m18 & ~N1(S, out18b, 18), out18b, inn18b, adj18b, 18) is not None)
    n1s = [N1(S, out18b, 18) for S in max18b]
    ps18b = sum(1 for i in range(len(n1s)) for j in range(i, len(n1s)) if (n1s[i] | n1s[j]) == all_m18)
    assert c3f18b == 0 and outk18b_max == 0 and ps18b > 0
    print(f"[PASS] Suite 2c (G18_outk0, 6-col Out-Kernel Remainder CHECK): n=18, |A|={len(arcs18_outk0)}, chi={chi18b}, "
          f"all_qks={len(all18b)}, max_qks={len(max18b)}, c3free=0, outk_max=0, outk_all={outk18b_all}, ps_pairs={ps18b}.")

# ============================================================================
# SUITE 3: Target 3 Theorems (3A, 3B, 3C) & Sharpness Witness D_8
# ============================================================================
def suite3_target3():
    rng = random.Random(303)

    # 3a. Sharpness witness D_8 = (E_1 U C_3) v E_4
    # V1 = {0=u, 1=z1, 2=z2, 3=z3}, V2 = {4=s, 5=v1, 6=v2, 7=v3}
    arcs_d8 = [
        (1, 2), (2, 3), (3, 1),          # C3 on z1,z2,z3
        (0, 4), (5, 0), (6, 0), (7, 0),  # u -> s, v_i -> u
        (4, 1), (4, 2), (4, 3),          # s -> z_i
        (1, 5), (2, 6), (3, 7),          # z_i -> v_i
        (5, 2), (5, 3), (6, 1), (6, 3), (7, 1), (7, 2) # v_j -> z_i (j != i)
    ]
    out8, inn8, adj8 = make_masks(8, arcs_d8)
    assert all(inn8[i] != 0 for i in range(8)), "D8 must be source-free!"
    # Verify no S1 <= V1 is in Q(D8)
    for s in range(1, 1 << 4):
        assert not is_qk(s, out8, adj8, 8), f"D8 has S1={bin(s)} in Q(D8)!"
    # Verify {s} = {4} dominates E_4 in 2 steps yet {4} is NOT in Q(D8) (misses u=0)
    assert (N2(1 << 4, out8, 8) & 0b11110000) == 0b11110000
    assert not is_qk(1 << 4, out8, adj8, 8)
    # Verify exact Fraction FSQK <= 1/2 via disjoint QKs {4, 5} and {6}
    p8 = verify_fsqk_dist(8, out8, adj8, [((1 << 4) | (1 << 5), Fraction(1, 2)), (1 << 6, Fraction(1, 2))])
    assert p8 == Fraction(1, 2)
    print(f"[PASS] Suite 3a (Sharpness Witness D_8 = (E_1 U C_3) v E_4): source-free cograph, 0 QKs in V1, "
          f"{{s}} out-dominates A(E_4) yet not in Q(D_8), exact val_FSQK <= {p8}.")

    # 3b. Theorem 3A: Lexicographic substitution H[G_1, ..., G_k] with internal sources in G_i
    # H = Paley_7 (val_FSQK = 1/7 <= 1/2)
    qr7 = {1, 2, 4}
    H_arcs = [(i, j) for i in range(7) for j in range(7) if (j - i) % 7 in qr7]
    # Replace each vertex i by a 2-vertex directed edge (has an internal source!)
    D_arcs = []
    for i in range(7):
        D_arcs.append((2*i, 2*i + 1)) # internal source at 2*i!
    for i, j in H_arcs:
        for a in (0, 1):
            for b in (0, 1):
                D_arcs.append((2*i + a, 2*j + b))
    out14, inn14, adj14 = make_masks(14, D_arcs)
    assert all(inn14[v] != 0 for v in range(14))
    # Pushforward distribution: K_i = {2*i} in Q(G_i), S_i = {i} in Q(Paley_7)
    dist14 = [(1 << (2*i), Fraction(1, 7)) for i in range(7)]
    p14 = verify_fsqk_dist(14, out14, adj14, dist14)
    assert p14 == Fraction(1, 7)
    print(f"[PASS] Suite 3b (Theorem 3A: Lexicographic Substitution Paley_7[P_2^7]): exact val_FSQK <= {p14}.")

    # 3c. Theorem 3B: Universal Join QK-Lifting constructive witness W = V1 \ N+(N+_{D2}[S2])
    tested_3b = 0
    for _ in range(200):
        n1, n2 = rng.randint(3, 5), rng.randint(3, 5)
        n = n1 + n2
        arcs = []
        for i in range(n1):
            for j in range(i + 1, n1):
                r = rng.random()
                if r < 0.25: arcs.append((i, j))
                elif r < 0.50: arcs.append((j, i))
                elif r < 0.58: arcs.extend([(i, j), (j, i)])
        for i in range(n1, n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.25: arcs.append((i, j))
                elif r < 0.50: arcs.append((j, i))
                elif r < 0.58: arcs.extend([(i, j), (j, i)])
        for i in range(n1):
            for j in range(n1, n):
                r = rng.random()
                if r < 0.45: arcs.append((i, j))
                elif r < 0.90: arcs.append((j, i))
                else: arcs.extend([(i, j), (j, i)])
        out, inn, adj = make_masks(n, arcs)
        M1 = (1 << n1) - 1
        M2 = ((1 << n) - 1) ^ M1
        # Find a QK S2 of D2
        def cl_sub(M):
            if M == 0: return 0
            lsb = M & -M
            v = lsb.bit_length() - 1
            S = cl_sub(M & ~(out[v] | lsb))
            return S if (S & inn[v]) else (S | lsb)
        S2 = cl_sub(M2)
        if not is_qk(S2, out, adj, n):
            # Construct W and S1 in Q(D[W]) per Theorem 3B proof!
            n1_d2 = S2
            for u in range(n1, n):
                if (S2 >> u) & 1:
                    n1_d2 |= (out[u] & M2)
            covered_v1 = 0
            for u in range(n1, n):
                if (n1_d2 >> u) & 1:
                    covered_v1 |= (out[u] & M1)
            W = M1 & ~covered_v1
            assert W != 0
            S1 = cl_sub(W)
            assert is_qk(S1, out, adj, n), "Theorem 3B constructive witness S1 in Q(D[W]) failed!"
            tested_3b += 1
    print(f"[PASS] Suite 3c (Theorem 3B: Universal Join QK-Lifting): verified constructive witness S1 in Q(D[W]) on {tested_3b} joins (incl. digons).")

    # 3d. Theorem 3C: Source-free D = D_1 v E_m with D_1 source-free bipartite (incl. digons)
    tested_3c = 0
    for _ in range(200):
        a = rng.randint(2, 3)
        b = rng.randint(2, 3)
        m = rng.randint(2, 4)
        n1 = a + b
        n = n1 + m
        arcs = []
        # Source-free bipartite D_1 on A={0..a-1}, B={a..a+b-1}
        for i in range(a):
            for j in range(a, n1):
                r = rng.random()
                if r < 0.35: arcs.append((i, j))
                elif r < 0.70: arcs.append((j, i))
                elif r < 0.85: arcs.extend([(i, j), (j, i)])
        # Ensure D1 is source-free
        for i in range(a):
            if not any(v == i for _, v in arcs):
                arcs.append((a + rng.randrange(b), i))
        for j in range(a, n1):
            if not any(v == j for _, v in arcs):
                arcs.append((rng.randrange(a), j))
        # Join arcs between D1 and E_m
        for i in range(n1):
            for j in range(n1, n):
                r = rng.random()
                if r < 0.25: arcs.append((i, j))
                elif r < 0.90: arcs.append((j, i))
                else: arcs.extend([(i, j), (j, i)])
        arcs = list(set(arcs))
        out, inn, adj = make_masks(n, arcs)
        if any(inn[v] == 0 for v in range(n)):
            continue
        A_mask = (1 << a) - 1
        B_mask = ((1 << n1) - 1) ^ A_mask
        Em_mask = ((1 << n) - 1) ^ ((1 << n1) - 1)
        # Construct explicit exact Fraction(1, 2) FSQK distribution!
        # Check if any S1 <= V1 is in Q(D)
        s1_cand = None
        for s in range(1, 1 << n1):
            if is_qk(s, out, adj, n):
                s1_cand = s
                break
        if s1_cand is not None:
            if is_qk(Em_mask, out, adj, n):
                # Disjoint QKs: s1_cand <= V1 and Em_mask = E_m!
                dist = [(s1_cand, Fraction(1, 2)), (Em_mask, Fraction(1, 2))]
            else:
                # No subset of E_m is in Q(D) => by Theorem 3B, Q(D1) <= Q(D), so A_mask, B_mask in Q(D)!
                dist = [(A_mask, Fraction(1, 2)), (B_mask, Fraction(1, 2))]
        else:
            # No S1 <= V1 in Q(D) => build 2-step digraph A on E_m, take minimal out-dominating S', S''=E_m\S'
            reach = {}
            for x in range(n1, n):
                reach[x] = (N2(1 << x, out, n) & Em_mask)
            def is_dom(S):
                cov = S
                for x in range(n1, n):
                    if (S >> x) & 1:
                        cov |= reach[x]
                return cov == Em_mask
            S_min = Em_mask
            for x in range(n1, n):
                if is_dom(S_min ^ (1 << x)):
                    S_min ^= (1 << x)
            S_comp = Em_mask ^ S_min
            dist = [(S_min, Fraction(1, 2)), (S_comp, Fraction(1, 2))]
        verify_fsqk_dist(n, out, adj, dist)
        tested_3c += 1
    print(f"[PASS] Suite 3d (Theorem 3C: Source-free Bipartite v E_m Full FSQK): verified exact Fraction(1/2) certificates on {tested_3c} instances (incl. digons).")

if __name__ == "__main__":
    suite1_lemma_b()
    suite2_6col_refutations()
    suite3_target3()
    print("\nALL SUITES PASSED!")
