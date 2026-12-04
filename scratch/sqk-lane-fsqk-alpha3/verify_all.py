#!/usr/bin/env python3
"""
Exact Fraction verification suite for Lane 27 (scratch/sqk-lane-fsqk-alpha3):
1. Theorem 1 (Independent Pair Avoidance - universal for all finite sf digraphs)
   & Corollary 1 (Size <= 2 QK Disjointness)
2. Theorem 2 (Constructive 4-QK / 2-QK Proof of val_FSQK(D) <= 1/2 for all alpha(D) <= 3)
   & Theorem 3 (K4-Free Triangle Hypergraph Minimax Theorem)
3. Theorem 4 (Small-Kernel Simultaneous FSQK + WLQK: |K| <= 2 => 2 disjoint QKs in H+)
4. Exact Fraction refutations of F12_allcol on uniquely 3-colorable sf digraphs (n=9, 12, 13)
5. Exact Fraction refutations of Q_min(H) and I_max(H) cap Q(H) on alpha(H)<=2 H+ (n=4, 5)
"""

from fractions import Fraction
import random


# ---------- Basic digraph utilities ----------

def build_digraph(n, edges):
    out = [0] * n
    in_m = [0] * n
    for u, v in edges:
        assert u != v
        out[u] |= (1 << v)
        in_m[v] |= (1 << u)
    return out, in_m

def is_oriented(n, out):
    for u in range(n):
        for v in range(u + 1, n):
            if ((out[u] >> v) & 1) and ((out[v] >> u) & 1):
                return False
    return True

def is_source_free(n, in_m):
    return all(in_m[v] != 0 for v in range(n))

def out_of_set(n, out, S):
    r = 0
    for u in range(n):
        if (S >> u) & 1:
            r |= out[u]
    return r

def closed_out(n, out, S):
    return S | out_of_set(n, out, S)

def two_out(n, out, S):
    n1 = out_of_set(n, out, S)
    n2 = out_of_set(n, out, n1)
    return S | n1 | n2

def is_indep(n, out, S):
    return (S & out_of_set(n, out, S)) == 0

def is_qk(n, out, S, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    if (S & ~mask) != 0:
        return False
    if not is_indep(n, out, S):
        return False
    # Induced two_out inside mask
    n1 = out_of_set(n, out, S) & mask
    n2 = out_of_set(n, out, n1) & mask
    return ((S | n1 | n2) & mask) == mask

def is_kernel(n, out, S, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    if (S & ~mask) != 0:
        return False
    if not is_indep(n, out, S):
        return False
    return ((S | out_of_set(n, out, S)) & mask) == mask

def chvatal_lovasz_qk(n, out, mask):
    """Constructive Chvatal-Lovasz algorithm returning a QK of D[mask]."""
    if mask == 0:
        return 0
    u = (mask & -mask).bit_length() - 1
    sub = mask & ~((1 << u) | out[u])
    q = chvatal_lovasz_qk(n, out, sub)
    # Check if any vertex in q has an arc to u
    if (out_of_set(n, out, q) >> u) & 1:
        return q
    return q | (1 << u)

def all_qks(n, out, max_sz=64):
    full = (1 << n) - 1
    adj = [0] * n
    for u in range(n):
        adj[u] = out[u] | (1 << u)
        for v in range(n):
            if (out[v] >> u) & 1:
                adj[u] |= (1 << v)
    res = []
    def dfs(cur, avail, sz):
        if cur and two_out(n, out, cur) == full:
            res.append(cur)
        if sz == max_sz or not avail:
            return
        rem = avail
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            rem ^= lsb
            dfs(cur | lsb, rem & ~adj[u], sz + 1)
    dfs(0, full, 0)
    return res

def all_kernels_induced(n, out, in_m, M):
    adj = [0] * n
    for u in range(n):
        adj[u] = (out[u] | in_m[u] | (1 << u)) & M
    res = []
    def dfs(cur, cov, avail):
        if cov == M:
            res.append(cur)
            return
        uncov = M & ~cov
        best_v, best_cnt = -1, 10**9
        tmp = uncov
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            cands = avail & (in_m[v] | lsb)
            cnt = cands.bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt = cnt
                best_v = v
        cands = avail & (in_m[best_v] | (1 << best_v))
        av = avail
        while cands:
            lsb = cands & -cands
            u = lsb.bit_length() - 1
            cands ^= lsb
            dfs(cur | lsb, cov | ((out[u] | lsb) & M), av & ~adj[u])
            av &= ~lsb
    dfs(0, 0, M)
    return res

def all_3colorings(n, out, in_m):
    """Enumerate all canonical proper 3-colorings (up to color permutation)."""
    adj = [out[u] | in_m[u] for u in range(n)]
    cols = []
    C = [0, 0, 0]
    def dfs(u, used):
        if u == n:
            cols.append(tuple(C))
            return
        for c in range(min(3, used + 1)):
            if (adj[u] & C[c]) == 0:
                C[c] |= (1 << u)
                dfs(u + 1, max(used, c + 1))
                C[c] &= ~(1 << u)
    dfs(0, 0)
    return cols

def mask_to_set(m):
    return [i for i in range(m.bit_length()) if (m >> i) & 1]


# ---------- Exact Fraction Simplex for FSQK minimax value ----------

def exact_fsqk_lp(R, col_masks):
    """
    Exact Fraction solver for:
      val = min_{mu in Delta(C)} max_{r in 0..R-1} sum_c M[r][c] * mu[c]
          = max_{w in Delta(R)} min_{c in 0..C-1} sum_r M[r][c] * w[r].
    Returns (val, mu, w) as exact Fractions, and verifies primal == dual!
    """
    C = len(col_masks)
    assert C > 0
    for c, m in enumerate(col_masks):
        if m == 0:
            mu = [Fraction(0)] * C
            mu[c] = Fraction(1)
            w = [Fraction(1, R)] * R
            return Fraction(0), mu, w

    # Simplex on: max sum x_c  s.t.  sum_c M[r][c] x_c <= 1, x_c >= 0.
    # Tableau (R+1) x (C+1), Bland's rule for guaranteed termination.
    T = [[Fraction(0)] * (C + 1) for _ in range(R + 1)]
    for r in range(R):
        for c in range(C):
            if (col_masks[c] >> r) & 1:
                T[r][c] = Fraction(1)
        T[r][C] = Fraction(1)
    for c in range(C):
        T[R][c] = Fraction(-1)

    B = [C + r for r in range(R)]
    N = [c for c in range(C)]

    while True:
        # Bland's rule: entering non-basic variable with smallest index and T[R][j] < 0
        e = -1
        best_id = 10**9
        for j in range(C):
            if T[R][j] < 0 and N[j] < best_id:
                best_id = N[j]
                e = j
        if e == -1:
            break
        l = -1
        best_ratio = None
        for i in range(R):
            if T[i][e] > 0:
                ratio = T[i][C] / T[i][e]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and B[i] < B[l]):
                    best_ratio = ratio
                    l = i
        assert l != -1
        inv = Fraction(1) / T[l][e]
        for j in range(C + 1):
            T[l][j] *= inv
        T[l][e] = inv
        for i in range(R + 1):
            if i == l:
                continue
            fac = T[i][e]
            if fac == 0:
                continue
            T[i][e] = Fraction(0)
            for j in range(C + 1):
                if j == e:
                    T[i][j] = -fac * inv
                else:
                    T[i][j] -= fac * T[l][j]
        B[l], N[e] = N[e], B[l]

    obj = T[R][C]
    val = Fraction(1) / obj

    # Extract primal x -> mu = x / obj
    x = [Fraction(0)] * C
    for i in range(R):
        if B[i] < C:
            x[B[i]] = T[i][C]
    mu = [v / obj for v in x]

    # Extract dual y (from reduced costs of slack variables C..C+R-1) -> w = y / sum(y)
    y = [Fraction(0)] * R
    for j in range(C):
        if N[j] >= C:
            y[N[j] - C] = T[R][j]
    sy = sum(y)
    assert sy == obj
    w = [v / sy for v in y]

    # Verify primal feasibility and optimality
    assert sum(mu) == 1 and all(v >= 0 for v in mu)
    primal_max = max(sum(mu[c] for c in range(C) if (col_masks[c] >> r) & 1) for r in range(R))
    assert primal_max == val

    # Verify dual feasibility and optimality
    assert sum(w) == 1 and all(v >= 0 for v in w)
    dual_min = min(sum(w[r] for r in range(R) if (col_masks[c] >> r) & 1) for c in range(C))
    assert dual_min == val

    return val, mu, w


# ---------- Constructive proofs from Theorems 1, 2, 4 ----------

def find_qk_avoiding_indep_pair(n, out, in_m, a, b):
    """Constructive proof of Theorem 1 (Independent Pair Avoidance)."""
    assert not ((out[a] >> b) & 1) and not ((out[b] >> a) & 1)
    u = (in_m[a] & -in_m[a]).bit_length() - 1
    v = (in_m[b] & -in_m[b]).bit_length() - 1
    assert u not in (a, b) and v not in (a, b)
    full = (1 << n) - 1
    rem = full & ~((1 << u) | out[u] | (1 << v) | out[v])
    qp = chvatal_lovasz_qk(n, out, rem)
    qp_out = out_of_set(n, out, qp)
    u_hit = bool((qp_out >> u) & 1)
    v_hit = bool((qp_out >> v) & 1)

    if u == v:
        Q = qp if u_hit else (qp | (1 << u))
    elif not ((out[u] >> v) & 1) and not ((out[v] >> u) & 1):
        Q = qp
        if not u_hit:
            Q |= (1 << u)
        if not v_hit:
            Q |= (1 << v)
    elif (out[u] >> v) & 1:
        if not u_hit:
            Q = qp | (1 << u)
        elif not v_hit:
            Q = qp | (1 << v)
        else:
            Q = qp
    else:
        assert (out[v] >> u) & 1
        if not v_hit:
            Q = qp | (1 << v)
        elif not u_hit:
            Q = qp | (1 << u)
        else:
            Q = qp

    assert is_qk(n, out, Q)
    assert (Q & ((1 << a) | (1 << b))) == 0
    return Q

def find_qk_avoiding_vertex(n, out, in_m, a):
    u = (in_m[a] & -in_m[a]).bit_length() - 1
    full = (1 << n) - 1
    rem = full & ~((1 << u) | out[u])
    qp = chvatal_lovasz_qk(n, out, rem)
    Q = qp if ((out_of_set(n, out, qp) >> u) & 1) else (qp | (1 << u))
    assert is_qk(n, out, Q) and not ((Q >> a) & 1)
    return Q

def construct_alpha3_fsqk_mu(n, out, in_m):
    """Constructive proof of Theorem 2: returns exact Fraction distribution mu on <= 4 QKs with max_v Pr[v in Q] <= 1/2."""
    full = (1 << n) - 1
    Q1 = chvatal_lovasz_qk(n, out, full)
    verts = mask_to_set(Q1)
    assert 1 <= len(verts) <= 3
    if len(verts) == 1:
        Q2 = find_qk_avoiding_vertex(n, out, in_m, verts[0])
        return [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))]
    if len(verts) == 2:
        Q2 = find_qk_avoiding_indep_pair(n, out, in_m, verts[0], verts[1])
        return [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))]
    x, y, z = verts
    Tx = find_qk_avoiding_indep_pair(n, out, in_m, y, z)
    Ty = find_qk_avoiding_indep_pair(n, out, in_m, z, x)
    Tz = find_qk_avoiding_indep_pair(n, out, in_m, x, y)
    for T in (Tx, Ty, Tz):
        if (T & Q1) == 0:
            return [(Q1, Fraction(1, 2)), (T, Fraction(1, 2))]
    return [(Q1, Fraction(1, 4)), (Tx, Fraction(1, 4)), (Ty, Fraction(1, 4)), (Tz, Fraction(1, 4))]


# ---------- Run all verifications ----------

print("=================================================================")
print("1. VERIFYING THEOREM 1: Independent Pair Avoidance (Universal)")
print("=================================================================")
pairs4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
sf4 = 0
indep_pairs_checked = 0
for mask in range(4096):
    out = [0] * 4
    in_m = [0] * 4
    m = mask
    for u, v in pairs4:
        st = m & 3; m >>= 2
        if st & 1: out[u] |= (1 << v); in_m[v] |= (1 << u)
        if st & 2: out[v] |= (1 << u); in_m[u] |= (1 << v)
    if not is_source_free(4, in_m):
        continue
    sf4 += 1
    for u, v in pairs4:
        if not ((out[u] >> v) & 1) and not ((out[v] >> u) & 1):
            find_qk_avoiding_indep_pair(4, out, in_m, u, v)
            indep_pairs_checked += 1
print(f"  [PASS] Exhaustive n=4 (with digons): all {sf4} sf digraphs, {indep_pairs_checked} independent pairs verified constructively!")

print("\n=================================================================")
print("2. VERIFYING THEOREM 2 & 3: alpha(D) <= 3 Constructive 4-QK FSQK<=1/2")
print("=================================================================")
rng = random.Random(20261204)
tested_a3 = 0
for n in (5, 6, 7, 8, 9, 10, 12):
    cnt_n = 0
    while cnt_n < 30:
        # Build random alpha<=3 source-free digraph (with & without digons)
        out = [0] * n
        in_m = [0] * n
        p_dig = 0.15 if (cnt_n % 2 == 0) else 0.0
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p_dig:
                    out[u] |= (1 << v); in_m[v] |= (1 << u)
                    out[v] |= (1 << u); in_m[u] |= (1 << v)
                elif rng.random() < 0.5:
                    out[u] |= (1 << v); in_m[v] |= (1 << u)
                else:
                    out[v] |= (1 << u); in_m[u] |= (1 << v)
        if not is_source_free(n, in_m):
            continue
        # Remove random edges while maintaining alpha <= 3 and source-free
        epairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(epairs)
        for u, v in epairs:
            if rng.random() < 0.55:
                ou, ov, iu, iv = out[u], out[v], in_m[u], in_m[v]
                out[u] &= ~(1 << v); out[v] &= ~(1 << u)
                in_m[u] &= ~(1 << v); in_m[v] &= ~(1 << u)
                if not is_source_free(n, in_m):
                    out[u], out[v], in_m[u], in_m[v] = ou, ov, iu, iv
                    continue
                # Quick check alpha <= 3: no 4-clique in non-edge graph
                adj = [out[x] | in_m[x] | (1 << x) for x in range(n)]
                # Check if {u, v} extends to an independent 4-set
                common_non = ((1 << n) - 1) & ~(adj[u] | adj[v])
                bad = False
                verts_cn = mask_to_set(common_non)
                for i in range(len(verts_cn)):
                    for j in range(i + 1, len(verts_cn)):
                        if not ((adj[verts_cn[i]] >> verts_cn[j]) & 1):
                            bad = True; break
                    if bad: break
                if bad:
                    out[u], out[v], in_m[u], in_m[v] = ou, ov, iu, iv
        mu = construct_alpha3_fsqk_mu(n, out, in_m)
        assert sum(p for _, p in mu) == 1
        for Q, p in mu:
            assert is_qk(n, out, Q) and p > 0
        for v in range(n):
            prob = sum(p for Q, p in mu if (Q >> v) & 1)
            assert prob <= Fraction(1, 2), f"Failed at v={v}: prob={prob}"
        cnt_n += 1
        tested_a3 += 1

# Also verify exact Fraction Pasch configuration tightness (K4-free K_{2,2,2})
pasch_tris = [
    (1<<0)|(1<<1)|(1<<2),
    (1<<0)|(1<<3)|(1<<4),
    (1<<1)|(1<<3)|(1<<5),
    (1<<2)|(1<<4)|(1<<5),
]
val_pasch, _, _ = exact_fsqk_lp(6, pasch_tris)
assert val_pasch == Fraction(1, 2)
print(f"  [PASS] All {tested_a3} random alpha<=3 sf digraphs (n=5..12, oriented & digons) verified with exact Fraction <= 1/2!")
print(f"  [PASS] Tightness of Theorem 3 (K4-free Pasch on K_{{2,2,2}}): exact val = {val_pasch} (0 disjoint pairs).")

print("\n=================================================================")
print("3. VERIFYING THEOREM 4: Small-Kernel (|K|<=2) Simultaneous FSQK+WLQK")
print("=================================================================")
kern_a2_checked = 0
for mask in range(4096):
    out = [0] * 4
    in_m = [0] * 4
    m = mask
    for u, v in pairs4:
        st = m & 3; m >>= 2
        if st & 1: out[u] |= (1 << v); in_m[v] |= (1 << u)
        if st & 2: out[v] |= (1 << u); in_m[u] |= (1 << v)
    if not is_source_free(4, in_m):
        continue
    ks = all_kernels_induced(4, out, in_m, 15)
    small_ks = [k for k in ks if k.bit_count() <= 2]
    if not small_ks:
        continue
    K = small_ks[0]
    kv = mask_to_set(K)
    Q2 = find_qk_avoiding_vertex(4, out, in_m, kv[0]) if len(kv) == 1 else find_qk_avoiding_indep_pair(4, out, in_m, kv[0], kv[1])
    assert (K & Q2) == 0
    assert closed_out(4, out, K) == 15
    # Disjoint QKs in H+
    for v in range(4):
        assert ((K >> v) & 1) + ((Q2 >> v) & 1) <= 1
        assert (((closed_out(4, out, K) >> v) & 1) + ((closed_out(4, out, Q2) >> v) & 1)) >= 1
    kern_a2_checked += 1
print(f"  [PASS] All {kern_a2_checked} kernel-bearing (|K|<=2) sf digraphs on n=4 (with digons) verified to have 2 disjoint QKs in H+!")

print("\n=================================================================")
print("4. EXACT FRACTION REFUTATIONS OF F12_allcol ON UNIQUELY 3-COLORABLE SF DIGRAPHS")
print("=================================================================")
witnesses_3col = [
    ("n=9 (3,3,3) oriented uniquely 3-col", 9,
     [(0,4), (0,7), (1,3), (1,8), (2,3), (2,4), (2,8), (3,6), (3,8), (4,1), (5,0), (6,0), (6,4), (7,2), (7,4), (8,0), (8,5)]),
    ("n=12 (4,4,4) oriented uniquely 3-col", 12,
     [(0,7), (1,5), (1,7), (1,9), (2,6), (2,7), (3,10), (4,2), (4,8), (5,3), (5,10), (5,11), (6,1), (6,3), (8,2), (8,7), (9,2), (9,4), (10,0), (10,1), (10,6), (11,1), (11,2), (11,4), (11,6), (11,7)]),
    ("n=13 (4,4,5) oriented uniquely 3-col", 13,
     [(0,6), (0,7), (0,8), (0,12), (1,4), (1,6), (1,11), (1,12), (2,6), (2,11), (2,12), (3,6), (3,8), (3,12), (4,3), (4,10), (5,0), (5,1), (5,9), (6,9), (7,1), (7,3), (7,8), (7,11), (8,2), (8,5), (9,0), (10,1), (10,5), (11,0), (11,6), (12,5), (12,7)]),
]

for label, n, edges in witnesses_3col:
    out, in_m = build_digraph(n, edges)
    assert is_oriented(n, out) and is_source_free(n, in_m)
    cols = all_3colorings(n, out, in_m)
    assert len(cols) == 1, f"Expected uniquely 3-colorable, got {len(cols)} colorings"
    full = (1 << n) - 1
    classes = list(cols[0])
    f12_set = set()
    for I in classes:
        for k in all_kernels_induced(n, out, in_m, full & ~I):
            assert is_qk(n, out, k)
            f12_set.add(k)
        rest = full & ~closed_out(n, out, I)
        for k in all_kernels_induced(n, out, in_m, rest):
            q = k | (I & ~out_of_set(n, out, k))
            assert is_qk(n, out, q)
            f12_set.add(q)
    f12 = sorted(f12_set)
    disj_f12 = sum(1 for i in range(len(f12)) for j in range(i + 1, len(f12)) if (f12[i] & f12[j]) == 0)
    assert disj_f12 == 0
    val_f12, mu_f12, w_f12 = exact_fsqk_lp(n, f12)
    assert val_f12 == Fraction(2, 3)
    full_q = all_qks(n, out)
    disj_full = sum(1 for i in range(len(full_q)) for j in range(i + 1, len(full_q)) if (full_q[i] & full_q[j]) == 0)
    val_full, _, _ = exact_fsqk_lp(n, full_q)
    print(f"  [PASS] {label}: #3cols=1, |F12_allcol|={len(f12)}, disj(F12)=0, exact val(F12)={val_f12} (>1/2)")
    print(f"         Full Q(D): |Q|={len(full_q)}, disj(full)={disj_full}, exact val(full)={val_full}")
    if n == 9:
        print(f"         Color classes: {[mask_to_set(c) for c in classes]}")
        print(f"         F12_allcol QKs: {[mask_to_set(q) for q in f12]}")
        print(f"         Exact dual weights w: {[(i, str(w_f12[i])) for i in range(n) if w_f12[i] > 0]}")

print("\n=================================================================")
print("5. EXACT FRACTION REFUTATIONS OF alpha(H)<=2 H+ SUBFAMILIES")
print("=================================================================")
# Witness A: n=4 with digon, both Q_min(H) and I_max(H) cap Q(H) fail with val = 1 (full val = 1/2)
for label, n, edges, expect_min, expect_imax in [
    ("n=4 digon alpha=2 (Q_min & I_max fail)", 4, [(0,3), (1,0), (1,2), (2,0), (2,1)], Fraction(1), Fraction(1)),
    ("n=5 strong oriented alpha=2 (I_max fails)", 5, [(0,2), (1,0), (1,4), (2,1), (2,3), (3,0), (3,1), (4,0)], Fraction(1, 2), Fraction(1)),
]:
    out, in_m = build_digraph(n, edges)
    assert is_source_free(n, in_m)
    full = (1 << n) - 1
    q_all = all_qks(n, out, 2)
    # Q_min
    q_sorted = sorted(q_all, key=lambda x: (x.bit_count(), x))
    q_min = []
    for q in q_sorted:
        if not any((m & q) == m for m in q_min):
            q_min.append(q)
    # I_max cap Q
    adj = [out[u] | in_m[u] | (1 << u) for u in range(n)]
    q_imax = []
    for q in q_all:
        cov = 0
        for u in mask_to_set(q):
            cov |= adj[u]
        if cov == full:
            q_imax.append(q)

    def hplus_cols(qs):
        return [q | ((full & ~closed_out(n, out, q)) << n) for q in qs]

    vf, _, _ = exact_fsqk_lp(2 * n, hplus_cols(q_all))
    vm, _, _ = exact_fsqk_lp(2 * n, hplus_cols(q_min))
    vi, _, _ = exact_fsqk_lp(2 * n, hplus_cols(q_imax))
    assert vf <= Fraction(1, 2) and vi == expect_imax
    if expect_min > Fraction(1, 2):
        assert vm == expect_min
    print(f"  [PASS] {label}: exact val_full(H+)={vf}, val_Qmin(H+)={vm}, val_Imax(H+)={vi}")

print("\nALL EXACT FRACTION VERIFICATIONS PASSED!")
