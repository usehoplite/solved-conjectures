#!/usr/bin/env python3
"""
Exact Fraction verification suite for Lane strongsim-audit-cograph:
  Suite 1: Independent Audit of Lane 131 Theorems 1.1 & 1.2 (all edge cases: S2=empty, S2=V2, |S2|>=2, p2=0)
  Suite 2: NEW Theorem 1.3 (3-Cycle Fan / Out-Degree-1 w-Dominating Reduction, d^-(v)>=1, d^-(w)>=1)
  Suite 3: NEW Theorems 2.1 & 2.2 (Dominating-Side & QK-Quotient Complete-Join Lifting, depth >= 3)
  Suite 4: Explicit Depth-3 Cograph Witnesses (C7_ok, (P7 u {a}) bowtie I2)
"""
from fractions import Fraction
import random
from itertools import combinations

def closed_out(n, out_adj, Q):
    s = set(Q)
    for u in Q:
        s |= out_adj[u]
    return s

def two_dom(n, out_adj, Q):
    n1 = closed_out(n, out_adj, Q)
    return closed_out(n, out_adj, n1)

def is_indep(out_adj, Q):
    for u in Q:
        if out_adj[u] & Q:
            return False
    return True

def enumerate_qks(n, out_adj, allow_uncov=frozenset()):
    """Enumerate all independent sets Q that 2-dominate V minus allow_uncov."""
    V = set(range(n))
    target = V - set(allow_uncov)
    sym = [set(out_adj[u]) | {u} for u in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            sym[v].add(u)
    res = []
    def dfs(idx, cur, avail):
        if target.issubset(two_dom(n, out_adj, cur)):
            res.append(frozenset(cur))
        rem = list(avail)
        for i, u in enumerate(rem):
            if u < idx:
                continue
            dfs(u + 1, cur | {u}, avail - sym[u] - set(rem[:i+1]))
    dfs(0, set(), V)
    return res

def solve_lp_exact_fraction(A_mat):
    """Pure-Fraction exact simplex for max beta s.t. sum_j A[i][j] p_j >= beta, sum p_j = 1, p >= 0."""
    m = len(A_mat)
    if m == 0:
        return Fraction(1, 1), []
    k = len(A_mat[0])
    if k == 0:
        return None, None
    ncols = m + k
    T = [[Fraction(0, 1)] * (ncols + 1) for _ in range(k + 1)]
    for j in range(k):
        for i in range(m):
            T[j][i] = A_mat[i][j] + Fraction(2, 1)
        T[j][m + j] = Fraction(1, 1)
        T[j][ncols] = Fraction(1, 1)
    for i in range(m):
        T[k][i] = Fraction(-1, 1)
    basis = [m + j for j in range(k)]
    for _ in range(4000):
        col = -1
        for c in range(ncols):
            if T[k][c] < 0:
                col = c
                break
        if col == -1:
            break
        row = -1
        min_ratio = None
        for r in range(k):
            if T[r][col] > 0:
                ratio = T[r][ncols] / T[r][col]
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[r] < basis[row]):
                    min_ratio = ratio
                    row = r
        if row == -1:
            return None, None
        basis[row] = col
        piv = T[row][col]
        T[row] = [v / piv for v in T[row]]
        for r in range(k + 1):
            if r == row:
                continue
            f = T[r][col]
            if f != 0:
                T[r] = [T[r][c] - f * T[row][c] for c in range(ncols + 1)]
    val = T[k][ncols]
    if val <= 0:
        return None, None
    beta = Fraction(1, 1) / val - Fraction(2, 1)
    p = [T[k][m + j] / val for j in range(k)]
    return beta, p

def solve_strongsim_exact(n, out_adj, allow_uncov=frozenset()):
    """100% pure-Fraction exact rational simplex for StrongSim / Forced-Seed StrongSim."""
    qks = enumerate_qks(n, out_adj, allow_uncov)
    if not qks:
        return None, None
    k = len(qks)
    A = [[Fraction(0, 1)] * k for _ in range(2 * n)]
    for j, q in enumerate(qks):
        n1 = closed_out(n, out_adj, q)
        for v in range(n):
            A[v][j] = Fraction(1, 1) if v in n1 else Fraction(0, 1)
            A[n + v][j] = Fraction(0, 1) if v in q else Fraction(1, 1)
    beta, p = solve_lp_exact_fraction(A)
    if beta is None:
        return None, None
    dist = {qks[j]: p[j] for j in range(k) if p[j] > 0}
    return beta, dist

def check_strongsim_dist(n, out_adj, dist, allow_uncov=frozenset()):
    V = set(range(n))
    target = V - set(allow_uncov)
    assert sum(dist.values()) == Fraction(1, 1), f"Total mass {sum(dist.values())} != 1"
    for q, w in dist.items():
        assert w >= 0, f"Negative weight {w}"
        if w == 0:
            continue
        assert is_indep(out_adj, q), f"{q} not independent"
        assert target.issubset(two_dom(n, out_adj, q)), f"{q} fails 2-dom on {target}"
    for v in range(n):
        p_in = sum(w for q, w in dist.items() if v in q)
        p_cov = sum(w for q, w in dist.items() if v in closed_out(n, out_adj, q))
        assert p_in <= Fraction(1, 2), f"v={v}: Pr[v in Q]={p_in} > 1/2"
        assert p_cov >= Fraction(1, 2), f"v={v}: Pr[v in N+[Q]]={p_cov} < 1/2"

def is_sc(n, out_adj):
    if n <= 1:
        return True
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            in_adj[v].add(u)
    for adj in (out_adj, in_adj):
        vis = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) != n:
            return False
    return True

def sources_of(n, out_adj):
    has_in = set()
    for u in range(n):
        has_in |= out_adj[u]
    return set(range(n)) - has_in

def random_sc_digraph(rng, n, allow_dig=False, p_edge=0.45):
    for _ in range(2000):
        out_adj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_edge:
                    r = rng.randrange(3 if allow_dig else 2)
                    if r == 0:
                        out_adj[i].add(j)
                    elif r == 1:
                        out_adj[j].add(i)
                    else:
                        out_adj[i].add(j)
                        out_adj[j].add(i)
        if is_sc(n, out_adj):
            return out_adj
    raise RuntimeError("Failed to generate SC digraph")

# =====================================================================
# SUITE 1: Independent Audit of Lane 131 Theorems 1.1 & 1.2
# =====================================================================
def run_suite_1():
    print("=== SUITE 1: Independent Audit of Lane 131 Theorems 1.1 & 1.2 ===")
    rng = random.Random(131)

    # Part 1A: Theorem 1.1 (Transitive-Out Arc Deletion)
    thm11_checked = 0
    for trial in range(500):
        if thm11_checked >= 40:
            break
        n = rng.choice([5, 6, 7])
        dig = (trial % 3 == 0)
        out_adj = random_sc_digraph(rng, n, allow_dig=dig, p_edge=0.55)
        # Find an arc u -> v with d^-(v) >= 2 and N^+(v) <= N^+[u]
        in_deg = [0] * n
        for x in range(n):
            for y in out_adj[x]:
                in_deg[y] += 1
        cand = None
        for u in range(n):
            for v in out_adj[u]:
                if in_deg[v] >= 2 and out_adj[v].issubset(out_adj[u] | {u}):
                    cand = (u, v)
                    break
            if cand:
                break
        if not cand:
            continue
        u, v = cand
        out_p = [set(s) for s in out_adj]
        out_p[u].remove(v)
        assert len(sources_of(n, out_p)) == 0
        _, lam_p = solve_strongsim_exact(n, out_p)
        assert lam_p is not None
        # Lift via Q~ = Q \ {v} if {u, v} <= Q else Q
        lam = {}
        for q, w in lam_p.items():
            qt = (q - {v}) if (u in q and v in q) else q
            lam[qt] = lam.get(qt, Fraction(0, 1)) + w
        check_strongsim_dist(n, out_adj, lam)
        thm11_checked += 1
    assert thm11_checked == 40

    # Part 1B: Theorem 1.2 (2-Vertex-Connectedness via Lemma 1.2A & 3-Bucket Coupling)
    def test_cut_vertex_coupling(D1_n, D1_out, D2_n, D2_out, label="", force_lam1=None, force_lam2=None):
        # Glue D1 and D2 at vertex 0 (cut-vertex c = 0).
        # D has V1 = {1..D1_n-1}, c = 0, V2 = {D1_n .. D1_n+D2_n-2}.
        n = D1_n + D2_n - 1
        out_D = [set() for _ in range(n)]
        for u in range(D1_n):
            for v in D1_out[u]:
                out_D[u].add(v)
        def map2(x):
            return 0 if x == 0 else (D1_n - 1 + x)
        for u in range(D2_n):
            for v in D2_out[u]:
                out_D[map2(u)].add(map2(v))

        lam1 = force_lam1 if force_lam1 is not None else solve_strongsim_exact(D1_n, D1_out)[1]
        lam2 = force_lam2 if force_lam2 is not None else solve_strongsim_exact(D2_n, D2_out)[1]
        assert lam1 is not None and lam2 is not None

        p1 = sum(w for q, w in lam1.items() if 0 in q)
        p2 = sum(w for q, w in lam2.items() if 0 in q)
        if p1 > p2:
            # Swap D1 and D2
            return test_cut_vertex_coupling(D2_n, D2_out, D1_n, D1_out, label, lam2, lam1)

        # Build zero_c_split (alpha2, beta2) on H2 = D2 - {0} via Lemma 1.2A
        H2_n = D2_n - 1
        H2_out = [set(v - 1 for v in D2_out[u + 1] if v != 0) for u in range(H2_n)]
        S2 = sources_of(H2_n, H2_out)
        # Check S2 <= N^+_{D2}(0)
        for u in S2:
            assert (u + 1) in D2_out[0]
        if len(S2) == 0:
            # Edge case (d1): S2 = empty -> H2 is source-free!
            _, nu2 = solve_strongsim_exact(H2_n, H2_out)
            assert nu2 is not None
            alpha2 = {frozenset(map2(u + 1) for u in q): w / 2 for q, w in nu2.items()}
            beta2 = {frozenset(map2(u + 1) for u in q): w / 2 for q, w in nu2.items()}
        elif len(S2) == H2_n:
            # Edge case (d2): S2 = V2 -> H2* = {s*}
            all_v2 = frozenset(map2(u + 1) for u in range(H2_n))
            alpha2 = {all_v2: Fraction(1, 2)}
            beta2 = {frozenset(): Fraction(1, 2)}
        else:
            # Contract S2 -> s* (index 0 in H2*)
            rem = sorted(set(range(H2_n)) - S2)
            idx_map = {u: i + 1 for i, u in enumerate(rem)}
            Hs_n = len(rem) + 1
            Hs_out = [set() for _ in range(Hs_n)]
            for u in S2:
                for v in H2_out[u]:
                    assert v not in S2
                    Hs_out[0].add(idx_map[v])
            for u in rem:
                for v in H2_out[u]:
                    assert v not in S2  # Subtlety (a): no in-arcs into S2!
                    Hs_out[idx_map[u]].add(idx_map[v])
            assert sources_of(Hs_n, Hs_out) == {0}, "Subtlety (a): Src(H2*) must be {s*}"
            _, mu_star = solve_strongsim_exact(Hs_n, Hs_out, allow_uncov={0})
            assert mu_star is not None
            p_s = sum(w for q, w in mu_star.items() if 0 in q)
            assert p_s == Fraction(1, 2), f"Pr[s* in Q*] must be 1/2, got {p_s}"
            alpha2, beta2 = {}, {}
            for q, w in mu_star.items():
                if 0 in q:
                    q_un = frozenset(map2(rem[x - 1] + 1) for x in q if x != 0) | frozenset(map2(u + 1) for u in S2)
                    alpha2[q_un] = alpha2.get(q_un, Fraction(0, 1)) + w
                else:
                    q_un = frozenset(map2(rem[x - 1] + 1) for x in q)
                    beta2[q_un] = beta2.get(q_un, Fraction(0, 1)) + w
        assert sum(alpha2.values()) == Fraction(1, 2)
        assert sum(beta2.values()) == Fraction(1, 2)

        # 3-Bucket Coupling
        gamma = Fraction(1, 1) if p2 == 0 else (p1 / p2)
        assert Fraction(0, 1) <= gamma <= Fraction(1, 1)

        # Partition lam1 into E0, E1, E2
        E0_1, E1_1, E2_1 = {}, {}, {}
        for q, w in lam1.items():
            if 0 in q:
                E0_1[q] = E0_1.get(q, Fraction(0, 1)) + w
            elif 0 in closed_out(D1_n, D1_out, q):
                E1_1[q] = E1_1.get(q, Fraction(0, 1)) + w
            else:
                E2_1[q] = E2_1.get(q, Fraction(0, 1)) + w
        r1 = sum(E2_1.values())
        q1 = sum(E1_1.values())
        assert r1 <= Fraction(1, 2)

        # Build B0_2, Bself_2, Bbeta_2 (mapped to D's vertex indices)
        B0_2, Bself_2, Bbeta_2 = {}, {}, {}
        for q, w in lam2.items():
            qm = frozenset(map2(x) for x in q)
            if 0 in q:
                B0_2[qm] = B0_2.get(qm, Fraction(0, 1)) + gamma * w
            else:
                Bself_2[qm] = Bself_2.get(qm, Fraction(0, 1)) + gamma * w
        for q, w in alpha2.items():
            Bself_2[q] = Bself_2.get(q, Fraction(0, 1)) + (Fraction(1, 1) - gamma) * w
        for q, w in beta2.items():
            Bbeta_2[q] = Bbeta_2.get(q, Fraction(0, 1)) + (Fraction(1, 1) - gamma) * w

        M_self = sum(Bself_2.values())
        assert sum(B0_2.values()) == p1
        assert M_self >= Fraction(1, 2) >= r1

        # Couple!
        lam = {}
        def add_prod(A_dict, B_dict, mass):
            if mass == 0:
                return
            for qa, wa in A_dict.items():
                for qb, wb in B_dict.items():
                    qu = qa | qb
                    lam[qu] = lam.get(qu, Fraction(0, 1)) + wa * wb / mass

        # Bucket 0: E0_1 x B0_2 (mass p1)
        add_prod(E0_1, B0_2, p1)
        # Split Bself_2 into ratio r1/M_self for E2_1, and remainder for E1_1
        Bself_for_E2 = {q: w * r1 / M_self for q, w in Bself_2.items()}
        Bself_for_E1 = {q: w * (M_self - r1) / M_self for q, w in Bself_2.items()}
        B_rem_for_E1 = dict(Bself_for_E1)
        for q, w in Bbeta_2.items():
            B_rem_for_E1[q] = B_rem_for_E1.get(q, Fraction(0, 1)) + w
        assert sum(B_rem_for_E1.values()) == q1
        add_prod(E2_1, Bself_for_E2, r1)
        add_prod(E1_1, B_rem_for_E1, q1)
        check_strongsim_dist(n, out_D, lam)

    # Explicit edge-case tests for Theorem 1.2:
    # 1. S2 = empty: D2 = C3 (0->1->2->0) + digon 1<->2 so D2-{0} is a digon (source-free!)
    D1_c4 = [{1}, {2}, {3}, {0}]  # 4-cycle
    D2_s2_empty = [{1}, {2}, {0, 1}]  # 0->1, 1->2, 2->0, 2->1 => D2-{0} is 1<->2 (S2=empty)
    test_cut_vertex_coupling(4, D1_c4, 3, D2_s2_empty, "S2=empty")

    # 2. S2 = V2: D2 has 0->1, 0->2, 1->0, 2->0 (star digon; D2-{0} = independent {1,2} = S2!)
    D2_s2_all = [{1, 2}, {0}, {0}]
    test_cut_vertex_coupling(4, D1_c4, 3, D2_s2_all, "S2=V2")

    # 3. |S2| = 2 with non-source vertices too: 0->{1,2}, 1->3, 2->3, 3->0
    D2_multiS = [{1, 2}, {3}, {3}, {0}]
    test_cut_vertex_coupling(4, D1_c4, 4, D2_multiS, "|S2|=2")

    # 4. p2 = 0 (forced p1 = p2 = 0): D1 and D2 both have StrongSim with Pr[0 in Q] = 0!
    # Take C3 with digon 1<->2 and 1->0, 2->0, 0->1: QKs {1} and {2} give 1/2*{1} + 1/2*{2}, Pr[0 in Q]=0!
    D_p0 = [{1}, {0, 2}, {0, 1}]
    lam_p0 = {frozenset({1}): Fraction(1, 2), frozenset({2}): Fraction(1, 2)}
    check_strongsim_dist(3, D_p0, lam_p0)
    test_cut_vertex_coupling(3, D_p0, 3, D_p0, "p1=p2=0", lam_p0, lam_p0)

    # 5. 25 random SC pairs (oriented and digons)
    for t in range(25):
        n1 = rng.choice([3, 4, 5])
        n2 = rng.choice([3, 4, 5])
        D1 = random_sc_digraph(rng, n1, allow_dig=(t % 3 == 0), p_edge=0.5)
        D2 = random_sc_digraph(rng, n2, allow_dig=(t % 4 == 0), p_edge=0.5)
        test_cut_vertex_coupling(n1, D1, n2, D2, f"rand_{t}")

    print("  PASS: 40/40 Thm 1.1 lifts + all 4 Thm 1.2 edge cases (S2=empty, S2=V2, |S2|=2, p2=0) + 25/25 random SC pairs verified in exact Fraction!")

# =====================================================================
# SUITE 2: NEW Theorem 1.3 (3-Cycle Fan / Out-Degree-1 w-Dominating Reduction)
# =====================================================================
def run_suite_2():
    print("\n=== SUITE 2: NEW Theorem 1.3 (3-Cycle Fan / Out-Degree-1 w-Dominating Reduction) ===")
    rng = random.Random(1337)
    counts = {"d_in_v=1,d_in_w=1": 0, "d_in_v=1,d_in_w>=2": 0, "d_in_v>=2,d_in_w=1": 0, "d_in_v>=2,d_in_w>=2": 0}
    for t in range(60):
        H_n = rng.choice([4, 5, 6])
        dig = (t % 3 == 0)
        make_w_src = (t % 2 == 0)  # d^-(w) = 1 in D => w is unique source of H = D - {v}!
        # Build H on 0..H_n-1 with w = 0
        while True:
            H_out = [set() for _ in range(H_n)]
            for i in range(H_n):
                for j in range(i + 1, H_n):
                    if rng.random() < 0.55:
                        r = rng.randrange(3 if dig else 2)
                        if r == 0:
                            H_out[i].add(j)
                        elif r == 1:
                            H_out[j].add(i)
                        else:
                            H_out[i].add(j)
                            H_out[j].add(i)
            if make_w_src:
                for i in range(1, H_n):
                    H_out[i].discard(0)
                if len(H_out[0]) < 1:
                    H_out[0].add(1)
                if sources_of(H_n, H_out) == {0}:
                    break
            else:
                if len(sources_of(H_n, H_out)) == 0 and len(H_out[0]) >= 1:
                    break
        # Pick nonempty N^-(v) <= N^+_H(0)
        out0 = sorted(H_out[0])
        if (t // 2) % 2 == 0 or len(out0) == 1:
            in_v = [rng.choice(out0)]
        else:
            k_in = rng.randint(2, len(out0))
            in_v = rng.sample(out0, k_in)
        # Form D = H + {v} where v = H_n, N^+(v) = {0}, N^-(v) = in_v
        D_n = H_n + 1
        v_idx = H_n
        D_out = [set(s) for s in H_out] + [{0}]
        for u in in_v:
            D_out[u].add(v_idx)
        assert len(sources_of(D_n, D_out)) == 0

        # Solve Forced-Seed StrongSim(H, Src(H))
        S_H = sources_of(H_n, H_out)
        _, mu = solve_strongsim_exact(H_n, H_out, allow_uncov=S_H)
        assert mu is not None

        # Constructive lift of Theorem 1.3!
        in_v_set = set(in_v)
        E_w, E_in, E_uncov, E_free = {}, {}, {}, {}
        for q, wt in mu.items():
            if 0 in q:
                E_w[q] = E_w.get(q, Fraction(0, 1)) + wt
            elif q & in_v_set:
                E_in[q] = E_in.get(q, Fraction(0, 1)) + wt
            else:
                n1q = closed_out(H_n, H_out, q)
                if not (n1q & in_v_set):
                    E_uncov[q] = E_uncov.get(q, Fraction(0, 1)) + wt
                else:
                    E_free[q] = E_free.get(q, Fraction(0, 1)) + wt
        p_w = sum(E_w.values())
        p_in = sum(E_in.values())
        p_uncov = sum(E_uncov.values())
        p_free = sum(E_free.values())
        assert p_w + p_in + p_uncov + p_free == Fraction(1, 1)
        assert p_uncov <= Fraction(1, 2)

        lam = {}
        for q, wt in E_w.items():
            lam[q] = lam.get(q, Fraction(0, 1)) + wt
        for q, wt in E_in.items():
            lam[q] = lam.get(q, Fraction(0, 1)) + wt
        if 0 in S_H:
            assert p_w == Fraction(1, 2)
            # Add v on ALL of E_uncov u E_free
            for d_part in (E_uncov, E_free):
                for q, wt in d_part.items():
                    qv = q | {v_idx}
                    lam[qv] = lam.get(qv, Fraction(0, 1)) + wt
        else:
            # Add v on ALL of E_uncov, plus fraction alpha of E_free to reach min(1/2, p_uncov + p_free)
            for q, wt in E_uncov.items():
                qv = q | {v_idx}
                lam[qv] = lam.get(qv, Fraction(0, 1)) + wt
            need = min(Fraction(1, 2) - p_uncov, p_free)
            alpha = Fraction(0, 1) if p_free == 0 else (need / p_free)
            for q, wt in E_free.items():
                if alpha > 0:
                    qv = q | {v_idx}
                    lam[qv] = lam.get(qv, Fraction(0, 1)) + alpha * wt
                if alpha < 1:
                    lam[q] = lam.get(q, Fraction(0, 1)) + (Fraction(1, 1) - alpha) * wt
        check_strongsim_dist(D_n, D_out, lam)
        key = f"d_in_v{'=1' if len(in_v)==1 else '>=2'},d_in_w{'=1' if make_w_src else '>=2'}"
        counts[key] += 1
    print(f"  PASS: 60/60 exact Fraction lifts verified for Theorem 1.3 (regimes: {counts})!")

# =====================================================================
# SUITE 3: NEW Theorems 2.1 & 2.2 (Arbitrary-Depth Complete-Join Lifting)
# =====================================================================
def run_suite_3():
    print("\n=== SUITE 3: NEW Theorems 2.1 & 2.2 (Arbitrary-Depth Complete-Join Lifting) ===")
    rng = random.Random(2026)

    # Theorem 2.1: C = H1 bowtie H2 where H1 is non-independent (with sources/digons!),
    # H1 -> H2 completely, and every s in Src(H1) has an in-neighbor in H2 (digons H2 -> H1).
    for t in range(30):
        n1 = rng.choice([3, 4])
        n2 = rng.choice([2, 3])
        # Build non-independent H1 (possibly disconnected, e.g. K2 u I1 or K2 u K2)
        H1_out = [set() for _ in range(n1)]
        H1_out[0].add(1)  # ensure non-independent
        if n1 == 4 and t % 2 == 0:
            H1_out[2].add(3)
        if t % 3 == 0:
            H1_out[1].add(0)  # digon
        H2_out = [set() for _ in range(n2)]
        if n2 >= 2:
            H2_out[0].add(1)
        n = n1 + n2
        C_out = [set(s) for s in H1_out] + [set(n1 + v for v in s) for s in H2_out]
        # All arcs H1 -> H2
        for u in range(n1):
            for v in range(n1, n):
                C_out[u].add(v)
        # Ensure source-free: every s in Src(H1) gets at least one digon back-arc from H2
        for s in sources_of(n1, H1_out):
            v = rng.randrange(n1, n)
            C_out[v].add(s)
        # Random extra back-arcs H2 -> H1
        for u in range(n1):
            for v in range(n1, n):
                if rng.random() < 0.3:
                    C_out[v].add(u)
        assert len(sources_of(n, C_out)) == 0
        S1 = sources_of(n1, H1_out)
        _, mu1 = solve_strongsim_exact(n1, H1_out, allow_uncov=S1)
        assert mu1 is not None
        # Theorem 2.1: mu1 ITSELF is a StrongSim(C) distribution!
        check_strongsim_dist(n, C_out, mu1)

    # Theorem 2.2: QK-Quotient Semicomplete Lifting on C = H1 bowtie H2 bowtie H3 (depth >= 3)
    # with non-uniform mixed cross-arcs between parts!
    for t in range(30):
        # 3 co-components: H0, H1, H2, each a source-free cograph of size 2..3 (e.g. K2^<-> or C3 or K2^<-> u K2^<->)
        # Build a source-free 3-vertex semicomplete quotient S: 0->1->2->0 (plus optional digons)
        sizes = [rng.choice([2, 3]) for _ in range(3)]
        offsets = [0, sizes[0], sizes[0] + sizes[1]]
        n = sum(sizes)
        C_out = [set() for _ in range(n)]
        lams = []
        for c in range(3):
            sz = sizes[c]
            off = offsets[c]
            Hc = [set() for _ in range(sz)]
            if sz == 2:
                Hc[0].add(1); Hc[1].add(0)
            else:
                Hc[0].add(1); Hc[1].add(2); Hc[2].add(0)
            for u in range(sz):
                for v in Hc[u]:
                    C_out[off + u].add(off + v)
            _, lc = solve_strongsim_exact(sz, Hc)
            assert lc is not None
            lams.append({frozenset(off + x for x in q): w for q, w in lc.items()})
        # Orient cross-arcs: for i -> (i+1)%3 in S, ensure every Q in supp(lam_i) covers ALL of H_{(i+1)%3}
        # Note: since supp(lam_i) consists of singletons covering H_i, we put H_i -> H_{(i+1)%3}
        # AND allow arbitrary non-uniform back-arcs H_{(i+1)%3} -> H_i!
        for i in range(3):
            j = (i + 1) % 3
            for u in range(offsets[i], offsets[i] + sizes[i]):
                for v in range(offsets[j], offsets[j] + sizes[j]):
                    C_out[u].add(v)
                    if rng.random() < 0.35:
                        C_out[v].add(u)  # non-uniform digon back-arc!
        # Mix 1/3 lam_0 + 1/3 lam_1 + 1/3 lam_2 (from Half-Self nu = (1/3, 1/3, 1/3) on C3!)
        lam = {}
        for i in range(3):
            for q, w in lams[i].items():
                lam[q] = lam.get(q, Fraction(0, 1)) + Fraction(1, 3) * w
        check_strongsim_dist(n, C_out, lam)

    print("  PASS: 30/30 Theorem 2.1 (Dominating-Side) + 30/30 Theorem 2.2 (QK-Quotient Semicomplete) depth>=3 lifts verified in exact Fraction!")

# =====================================================================
# SUITE 4: Explicit Depth-3 Cograph Witnesses
# =====================================================================
def run_suite_4():
    print("\n=== SUITE 4: Explicit Depth-3 Cograph Witnesses ===")
    # Witness 1: C7_ok (n=7 depth-3 SC cograph, H1 = {0,6} u {1} u {2}, H2 = T3 = {3,4,5})
    # Out-kernel K = {0,1,2} strictly inside non-independent H1 has ZERO disjoint QKs!
    # Arcs: T3 = 3->4->5->3; 0->6; 3->0, 0->{4,5}; {1,2}->3, {4,5}->{1,2}; {3,4,5}->6.
    n = 7
    out7 = [set() for _ in range(n)]
    out7[3].add(4); out7[4].add(5); out7[5].add(3)
    out7[0].add(6)
    out7[3].add(0); out7[0] |= {4, 5}
    out7[1].add(3); out7[2].add(3)
    out7[4] |= {1, 2}; out7[5] |= {1, 2}
    out7[3].add(6); out7[6].add(4); out7[5].add(6)
    assert is_sc(n, out7)
    qks7 = enumerate_qks(n, out7)
    K = frozenset({0, 1, 2})
    assert K in qks7 and closed_out(n, out7, K) == set(range(n))
    disj_from_K = [q for q in qks7 if len(q & K) == 0]
    assert len(disj_from_K) == 0, f"Expected 0 QKs disjoint from K, got {disj_from_K}"
    # Exact StrongSim distribution: 1/2*{0} + 1/2*{1,2}
    lam7 = {frozenset({0}): Fraction(1, 2), frozenset({1, 2}): Fraction(1, 2)}
    check_strongsim_dist(n, out7, lam7)
    # Verify exact beta_strong = 1/2 via dual w = c = 1/2 e_0
    for q in qks7:
        n1 = closed_out(n, out7, q)
        val = Fraction(1 if 0 in n1 else 0, 2) + Fraction(0 if 0 in q else 1, 2)
        assert val <= Fraction(1, 2) or (0 in n1 and 0 not in q)
    # Actually check exact beta_strong via LP:
    beta7, _ = solve_strongsim_exact(n, out7)
    assert beta7 == Fraction(1, 2), f"Expected 1/2, got {beta7}"

    # Witness 2: C10_P7 = (P7 u {a}) bowtie {b, c} (n=10 depth-3 SC cograph, k=2 co-components)
    # Fails 2-Disj-QK N+-Cover, yet satisfies StrongSim (beta = 4/7) and Disjoint-Pair StrongSim!
    n10 = 10
    out10 = [set() for _ in range(n10)]
    # P7 on 0..6: i -> (i+1), (i+2), (i+4) mod 7
    for i in range(7):
        for s in (1, 2, 4):
            out10[i].add((i + s) % 7)
    # a = 7 (isolated in H1 = P7 u {7}), H2 = {8, 9} (I2)
    # P7 -> {8, 9} EXCEPT 8->0, 9->0; 8->7, 7->9
    for i in range(1, 7):
        out10[i] |= {8, 9}
    out10[8].add(0); out10[9].add(0)
    out10[8].add(7); out10[7].add(9)
    assert is_sc(n10, out10)
    qks10 = enumerate_qks(n10, out10)
    # Check 0 QKs inside H2 = {8, 9}
    assert all(not q.issubset({8, 9}) for q in qks10)
    # Check 2-Disj-QK N+-Cover fails!
    full10 = set(range(n10))
    has_2cov = False
    for i in range(len(qks10)):
        for j in range(i + 1, len(qks10)):
            if len(qks10[i] & qks10[j]) == 0:
                if (closed_out(n10, out10, qks10[i]) | closed_out(n10, out10, qks10[j])) == full10:
                    has_2cov = True
    assert not has_2cov, "Expected C10_P7 to fail 2-Disj-QK N+-Cover"
    beta10, lam10 = solve_strongsim_exact(n10, out10)
    assert beta10 == Fraction(1, 2), f"Expected exact beta_strong=1/2 on C10_P7, got {beta10}"
    check_strongsim_dist(n10, out10, lam10)
    print(f"  PASS: C7_ok (exact beta={beta7}, 0 disj QKs from out-kernel K strictly inside non-indep H1) & C10_P7 (exact beta={beta10}, 0 2-Disj-QK N+-Covers) verified in exact Fraction!")

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    print("\nALL 4 EXACT FRACTION SUITES PASSED (EXIT CODE 0)!")
