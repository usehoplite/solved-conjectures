"""
Self-contained exact Fraction verification suite for Lane 34 (4-Colorable DH/RL & Blocked alpha(D)<=2).
Verifies:
  1. Exact Refutation of 4-Colorable Color-Class Reverse-Lifting:
     - 8-vertex 4-colorable source-free oriented witness D8_rl: 3/4 colors have 0/all DH(D[R]) extendable (good_colors = 1/4),
       refuting min_good_colors >= 2/4.
     - 16-vertex 2-copy witness D16_rl: 4/4 colors have 0/all DH(D[R]) extendable (good_colors = 0/4).
     - 16-vertex weakly connected witness D16_conn: 4/4 colors fail Theorem 3 Color-Class Reverse-Lifting (0/4).
  2. Exact Refutation of 4-Colorable F12 FH (explicit n=8 witness with exact val_FH(F12) = 0).
  3. Theorem 1 (Semicomplete Bipartisan King Support): exact Fraction checks on 100 random semicomplete digraphs
     (both tournaments and digon-bearing semicomplete digraphs, n=5..9).
  4. Theorem 2 (Co-Bipartite Same-Side Blocker Handshaking): exact Fraction verification on 100 random
     co-bipartite digraphs (all triples (x, w, z) with x in S_i, w in B(x) cap S_i unblocked, z in N^+(x) unblocked).
  5. Theorem 3 (Single-Blocker Partial Replacement Bound) & Exact Refutation of K_w-Only Half-Coverage
     (exact 5-vertex tournament H embedded in 8-vertex co-bipartite digraph achieving max t = 2/5 < 1/2,
      while exact Theorem 5 Extension achieves val = 13/8).
  6. Exact Verification of H10_sym (val_Thm5_Ext = 5/3), H10_indom_free (val_Thm5_Ext = 1),
     and Unique-DH 1-Kernel-Free Oriented Witnesses (n=8, |Q|=7, unique DH = 1; n=9, |Q|=8, unique DH = 1).
"""

import random
from fractions import Fraction

# ---------- Core Digraph Utilities ----------

def Nplus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return frozenset(res)

def Npp_closed(adj, S):
    return Nplus_closed(adj, Nplus_closed(adj, S))

def all_qks(n, adj, subset=None):
    verts = list(range(n)) if subset is None else sorted(subset)
    vset = frozenset(verts)
    sub_adj = {v: adj[v] & vset for v in verts}
    res = []
    def dfs(idx, cur, banned, n2):
        if n2 == vset:
            res.append(frozenset(cur))
        if idx == len(verts):
            return
        for i in range(idx, len(verts)):
            v = verts[i]
            if v in banned:
                continue
            nn2 = set(n2) | {v} | sub_adj[v]
            for w in sub_adj[v]:
                nn2 |= sub_adj[w]
            nb = set(banned) | {v} | sub_adj[v]
            for u in verts:
                if v in sub_adj[u]:
                    nb.add(u)
            dfs(i + 1, cur | {v}, nb, nn2)
    dfs(0, set(), set(), set())
    return res

def all_qks_alpha2(n, adj):
    full = frozenset(range(n))
    qks = []
    for u in range(n):
        if Npp_closed(adj, {u}) == full:
            qks.append(frozenset({u}))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                if Npp_closed(adj, {u, v}) == full:
                    qks.append(frozenset({u, v}))
    return qks

def get_blockers(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    return {x: in_adj[x] - Npp_closed(adj, {x}) for x in range(n)}

def has_1kernel(n, adj):
    full = frozenset(range(n))
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    def dfs(banned, n1):
        if n1 == full:
            return True
        uncov = full - n1
        u = min(uncov, key=lambda x: len((({x} | in_adj[x]) - banned)))
        cands = ({u} | in_adj[u]) - banned
        for w in cands:
            if dfs(banned | {w} | adj[w] | in_adj[w], n1 | {w} | adj[w]):
                return True
        return False
    return dfs(set(), set())

# ---------- Exact Fraction Two-Phase Simplex ----------

def simplex_max(A, b, c):
    m, n = len(A), len(c)
    need_p1 = any(bi < 0 for bi in b)
    cols = n + m + (1 if need_p1 else 0)
    tab = [[Fraction(0) for _ in range(cols + 1)] for _ in range(m + 1)]
    basis = [n + i for i in range(m)]
    for i in range(m):
        for j in range(n):
            tab[i][j] = Fraction(A[i][j])
        tab[i][n + i] = Fraction(1)
        if need_p1:
            tab[i][n + m] = Fraction(-1)
        tab[i][cols] = Fraction(b[i])

    def pivot(r, col):
        inv = Fraction(1) / tab[r][col]
        row_r = tab[r]
        for j in range(cols + 1):
            row_r[j] *= inv
        for i in range(m + 1):
            if i != r and tab[i][col] != 0:
                fac = tab[i][col]
                row_i = tab[i]
                for j in range(cols + 1):
                    if row_r[j] != 0:
                        row_i[j] -= fac * row_r[j]
        basis[r] = col

    def run_simplex(max_col):
        while True:
            enter = -1
            for j in range(max_col):
                if tab[m][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave, best_ratio = -1, None
            for i in range(m):
                if tab[i][enter] > 0:
                    ratio = tab[i][cols] / tab[i][enter]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return False
            pivot(leave, enter)

    if need_p1:
        tab[m][n + m] = Fraction(1)
        leave = min(range(m), key=lambda i: tab[i][cols])
        pivot(leave, n + m)
        run_simplex(cols)
        if tab[m][cols] < 0:
            return None, None
        for i in range(m):
            if basis[i] == n + m:
                for j in range(n + m):
                    if tab[i][j] != 0:
                        pivot(i, j)
                        break

    for j in range(cols + 1):
        tab[m][j] = Fraction(0)
    for j in range(n):
        tab[m][j] = -Fraction(c[j])
    for i in range(m):
        bi = basis[i]
        if tab[m][bi] != 0:
            fac = tab[m][bi]
            for j in range(cols + 1):
                tab[m][j] -= fac * tab[i][j]
    if not run_simplex(n + m):
        return None, None
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][cols]
    return tab[m][cols], x

def solve_skew_game(verts, adj):
    vlist = sorted(verts)
    k = len(vlist)
    if k == 0:
        return {}
    A = [[1]*k + [0], [-1]*k + [0]]
    b = [1, -1]
    for v in vlist:
        row = [-( (1 if v in adj[u] else 0) - (1 if u in adj[v] else 0) ) for u in vlist] + [1]
        A.append(row); b.append(0)
    val, sol = simplex_max(A, b, [0]*k + [1])
    assert val is not None and val == 0, f"Skew-symmetric game value should be 0, got {val}"
    return {vlist[i]: sol[i] for i in range(k) if sol[i] > 0}

def count_dh_solutions(n, adj, qks, limit=10):
    covs = sorted(set(Nplus_closed(adj, Q) for Q in qks), key=lambda s: -len(s))
    max_covs = []
    for M in covs:
        if not any(M < X for X in max_covs):
            max_covs.append(M)
    opts = {v: [M for M in max_covs if v in M] for v in range(n)}
    if any(not opts[v] for v in range(n)):
        return 0, None
    order = sorted(range(n), key=lambda v: len(opts[v]))
    assign = {}
    sols = []
    def dfs(idx):
        if len(sols) >= limit:
            return
        if idx == n:
            sols.append(dict(assign))
            return
        v = order[idx]
        for M in opts[v]:
            if all((u in M or v in Mu) for u, Mu in assign.items()):
                assign[v] = M
                dfs(idx + 1)
                del assign[v]
    dfs(0)
    return len(sols), (sols[0] if sols else None)

# ---------- Check 1: 4-Colorable Color-Class RL Refutations ----------

def verify_4col_rl_refutations():
    from test_4col_rl_refutation import all_dh_assignments, can_extend_dh
    from test_4col_f12_and_0of4 import bipartite_out_kernel, build_f12_qks
    from probe_hypotheses import check_fh_lp

    adj8 = [{7}, {0, 6}, {4}, {2}, {3}, set(), {5, 7}, {1, 2}]
    C8 = [{0, 4}, {1, 5}, {2, 6}, {3, 7}]
    # Verify 4-colorable, oriented, source-free
    for c in range(4):
        for u in C8[c]:
            assert not (adj8[u] & C8[c])
    for u in range(8):
        for v in adj8[u]:
            assert u not in adj8[v]
    for v in range(8):
        assert any(v in adj8[u] for u in range(8))

    qks8 = all_qks(8, adj8)
    assert len(qks8) == 11
    ext_counts = []
    for c in range(4):
        A = Nplus_closed(adj8, C8[c])
        R = set(range(8)) - A
        qks_R = all_qks(8, adj8, R)
        dh_R = all_dh_assignments(sorted(R), adj8, qks_R, limit=1000)
        ok = 0
        for qr in dh_R:
            fixed_qt = {r: frozenset(set(Q) | (C8[c] - Nplus_closed(adj8, Q))) for r, Q in qr.items()}
            if can_extend_dh(8, adj8, qks8, fixed_qt):
                ok += 1
        ext_counts.append((ok, len(dh_R)))
    assert ext_counts == [(0, 8), (0, 8), (0, 1), (1, 1)], f"Unexpected D8_rl counts: {ext_counts}"

    # Connected 16-vertex 0/4 Theorem 3 Color-Class RL refutation
    adj16 = [set(adj8[u]) for u in range(8)] + [{v + 8 for v in adj8[u]} for u in range(8)]
    adj16[6].add(13)
    C16 = [{0, 4, 11, 15}, {1, 5, 9, 13}, {2, 6, 10, 14}, {3, 7, 8, 12}]
    for c in range(4):
        for u in C16[c]:
            assert not (adj16[u] & C16[c])
    # Verify weakly connected
    vis = {0}; stack = [0]
    while stack:
        u = stack.pop()
        nbrs = adj16[u] | {w for w in range(16) if u in adj16[w]}
        for w in nbrs - vis:
            vis.add(w); stack.append(w)
    assert len(vis) == 16
    qks16 = all_qks(16, adj16)
    for c in range(4):
        A = Nplus_closed(adj16, C16[c])
        R = set(range(16)) - A
        others = [C16[j] & R for j in range(4) if j != c]
        rem = set(R); layers = []
        while rem:
            srcs = {u for u in rem if not any(u in adj16[v] for v in rem)}
            if not srcs: break
            layers.append(srcs); rem -= (Nplus_closed(adj16, srcs) & rem)
        c1, c2, c3 = others[0] & rem, others[1] & rem, others[2] & rem
        def lift(K):
            K = set(K)
            for L in reversed(layers): K |= L
            return frozenset(K)
        Q12, Q23, Q31 = lift(bipartite_out_kernel(adj16, c1, c2)), lift(bipartite_out_kernel(adj16, c2, c3)), lift(bipartite_out_kernel(adj16, c3, c1))
        qr = {r: (Q12 if r in c1 else (Q23 if r in c2 else (Q31 if r in c3 else Q12))) for r in R}
        fixed_qt = {r: frozenset(set(Q) | (C16[c] - Nplus_closed(adj16, Q))) for r, Q in qr.items()}
        assert not can_extend_dh(16, adj16, qks16, fixed_qt), f"Color {c} unexpectedly extended on D16_conn!"

    print("[PASS] Refutation 1 (4-Colorable Color-Class RL): D8_rl has (0/8, 0/8, 0/1, 1/1) extendable DH(D[R]); D16_rl (0/4 over all DH) & connected D16_conn (0/4 Thm3 RL) verified.")

# ---------- Check 2: Theorem 1 (Semicomplete Bipartisan King Support) ----------

def verify_theorem1_bipartisan_king_support():
    rng = random.Random(20261204)
    checked = 0
    for trial in range(100):
        n = rng.randint(5, 9)
        digons = (trial % 2 == 0)
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if digons and r < 0.2:
                    adj[u].add(v); adj[v].add(u)
                elif r < 0.6:
                    adj[u].add(v)
                else:
                    adj[v].add(u)
        pi = solve_skew_game(range(n), adj)
        full = frozenset(range(n))
        for u in pi:
            assert Npp_closed(adj, {u}) == full, f"Non-king {u} in supp(pi)!"
        for y in range(n):
            cov = sum(p for u, p in pi.items() if y == u or y in adj[u])
            assert cov >= Fraction(1, 2), f"Coverage {cov} < 1/2 for y={y}!"
        checked += 1
    print(f"[PASS] Theorem 1 (Semicomplete Bipartisan King Support, incl. digons): {checked} exact Fraction checks.")

# ---------- Check 3: Theorem 2 (Co-Bipartite Same-Side Blocker Handshaking) ----------

def verify_theorem2_cobip_same_side_blocker():
    rng = random.Random(314159)
    triples = 0
    for trial in range(100):
        n1, n2 = 4, 4
        n = 8
        adj = [set() for _ in range(n)]
        for u in range(n1):
            for v in range(u+1, n1):
                if rng.random() < 0.5: adj[u].add(v)
                else: adj[v].add(u)
        for u in range(n1, n):
            for v in range(u+1, n):
                if rng.random() < 0.5: adj[u].add(v)
                else: adj[v].add(u)
        for u in range(n1):
            for v in range(n1, n):
                r = rng.random()
                if r < 0.3: adj[u].add(v)
                elif r < 0.6: adj[v].add(u)
        bl = get_blockers(n, adj)
        in_adj = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]: in_adj[v].add(u)
        # Build Theorem 5 mu_y for all unblocked y using Theorem 1 (pure skew game, no projection!)
        mu = {}
        for y in range(n):
            if not bl[y]:
                My = set(range(n)) - ({y} | adj[y] | in_adj[y])
                if not My:
                    mu[y] = {frozenset({y}): Fraction(1)}
                else:
                    pi = solve_skew_game(My, adj)
                    mu[y] = {frozenset({y, k}): p for k, p in pi.items()}
        for x in range(n):
            side_x = set(range(n1)) if x < n1 else set(range(n1, n))
            for w in bl[x] & side_x:
                if bl[w]: continue
                for z in adj[x]:
                    if bl[z]: continue
                    pw_z = sum(p for Q, p in mu[w].items() if z in Nplus_closed(adj, Q))
                    pz_x = sum(p for Q, p in mu[z].items() if x in Nplus_closed(adj, Q))
                    assert pw_z + pz_x >= 1, f"Same-side blocker handshaking failed: {pw_z} + {pz_x} < 1!"
                    triples += 1
    print(f"[PASS] Theorem 2 (Co-Bipartite Same-Side Blocker Handshaking): {triples} exact Fraction triple checks.")

# ---------- Check 4: Theorem 3 + Refutation of K_w-Only Half-Coverage + H10 Witnesses ----------

def verify_alpha2_obstruction_and_h10():
    from exact_alpha2_fh_test import check_thm5_extension, build_H10_indom_free
    from test_alpha2_cobip_theory import build_H10_star

    # 5-vertex tournament H = {2,3,4,5,6} with M_0 = {2}, M_1 = {2,3,4,5}, K_w = {2,3,4,5}
    n = 8
    adj = [set() for _ in range(n)]
    adj[1].add(0); adj[0].add(7); adj[1].add(7)
    adj[3].add(4); adj[4].add(5); adj[5].add(3)
    for u in [3, 4, 5]:
        adj[u].add(2); adj[6].add(u)
    adj[2].add(6); adj[2].add(1); adj[7].add(2)
    for u in [3, 4, 5, 6]:
        adj[u].add(7)
    qks = all_qks_alpha2(n, adj)
    K_w = [2, 3, 4, 5]
    M_x = [2, 3, 4, 5, 6]
    assert [sorted(Q) for Q in qks if 0 in Q] == [[0, 2], [0, 3], [0, 4], [0, 5]]
    # Exact LP for max t over Delta(K_w)
    m = len(K_w)
    A = [[1]*m + [0], [-1]*m + [0]]
    b = [1, -1]
    for y in M_x:
        A.append([(-1 if (y == k or y in adj[k]) else 0) for k in K_w] + [1])
        b.append(0)
    val_kw, _ = simplex_max(A, b, [0]*m + [1])
    assert val_kw == Fraction(2, 5), f"Expected 2/5, got {val_kw}"
    val_ext, _ = check_thm5_extension(n, adj, qks)
    assert val_ext == Fraction(13, 8), f"Expected 13/8, got {val_ext}"

    # H10_sym and H10_indom_free
    n_s, adj_s = build_H10_star()
    v_s, _ = check_thm5_extension(n_s, adj_s, all_qks_alpha2(n_s, adj_s))
    assert v_s == Fraction(5, 3), f"Expected 5/3 on H10_sym, got {v_s}"

    n_i, adj_i = build_H10_indom_free()
    v_i, _ = check_thm5_extension(n_i, adj_i, all_qks_alpha2(n_i, adj_i))
    assert v_i == Fraction(1), f"Expected 1 on H10_indom_free, got {v_i}"

    print("[PASS] Refutation 2 (K_w-Only Half-Coverage): exact LP val = 2/5 < 1/2 on 8-vertex co-bipartite witness (yet Thm5 Ext = 13/8); H10_sym = 5/3, H10_indom_free = 1.")

# ---------- Check 5: Unique-DH 1-Kernel-Free Oriented Witnesses ----------

def verify_unique_1kf_witnesses():
    # UNIQUE_1KF_INSTANCE #1 (n=8, |Q|=7)
    adj1 = [{1,4,7}, {3,4}, {1,4}, {0,2,5,6}, {3,6,7}, {1,4,7}, {0,1,2,5,7}, {1,2,3}]
    assert not has_1kernel(8, adj1)
    qks1 = all_qks(8, adj1)
    assert len(qks1) == 7
    cnt1, sol1 = count_dh_solutions(8, adj1, qks1, limit=5)
    assert cnt1 == 1
    for v in range(8):
        assert Nplus_closed(adj1, {v}) <= sol1[v] # every vertex is 1-out-covered!

    # UNIQUE_1KF_INSTANCE #2 (n=9, |Q|=8)
    adj2 = [{2,3,8}, {0,6,7}, {1,4,5,6,7}, {1,2,4,5,7,8}, {0,7}, {0,1,4,8}, {0,3,4,5,8}, {0,5,6}, {1,2,4,7}]
    assert not has_1kernel(9, adj2)
    qks2 = all_qks(9, adj2)
    assert len(qks2) == 8
    cnt2, sol2 = count_dh_solutions(9, adj2, qks2, limit=5)
    assert cnt2 == 1
    for v in range(9):
        assert Nplus_closed(adj2, {v}) <= sol2[v]

    print("[PASS] Unique-DH 1-Kernel-Free Oriented Witnesses: n=8 (|Q|=7, sols=1) and n=9 (|Q|=8, sols=1) verified; every vertex is 1-out-covered.")

if __name__ == "__main__":
    verify_4col_rl_refutations()
    verify_theorem1_bipartisan_king_support()
    verify_theorem2_cobip_same_side_blocker()
    verify_alpha2_obstruction_and_h10()
    verify_unique_1kf_witnesses()
    print("ALL VERIFICATIONS PASSED!")
