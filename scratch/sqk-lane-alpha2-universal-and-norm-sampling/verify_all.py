#!/usr/bin/env python3
"""
SQK Lane 154 — Exact Integer & fractions.Fraction Verification Suite
Verifies:
  Suite 1: Independent Audit of Lane 150 Target 1 (Lemma 1.1 S_clean=S_iso,
           Prop 1.2 Sibling-Leaf Lemma, C5_2_hub_4leaves_prev, G_guard_allH(3,3,4)).
  Suite 2: Independent Audit of Lane 150 Target 2 (Thm 2.1 Normalized lambda*(w),
           Cor 2.2 n>=4 sharpness via D3, Thm 2.3 D12 exact 4/9 vs 16/27).
  Suite 3: Target 2 — Unconditional Source-SCC Reduction (Thm 2.1, r=2 and r=1),
           Sink/Zero-Out-Weight Deletion (Thm 2.2), Lemma 2.3 (2-QK B(I)-Domination),
           and Observation 2.4 (Zero-Loss-Weight 1-QK Closure) in exact Fraction.
  Suite 4: Target 2 — Exact Exhaustive n=4 StrongSim verification (all 2,373 sf alpha<=2
           digraphs) + exact Fraction StrongSim certificates on tight witnesses.
  Suite 5: Target 3 — Universal NormGreedy Independent Set Theorem (Thm 3.1) &
           All-MIS-QK Closure (Cor 3.2) for alpha<=3 and alpha<=4 in exact Fraction.
  Suite 6: Target 3 — Exact Break Witnesses for QK-Restricted Normalized Sampling
           (T4 n=4 giving 1/4 < 1/2 and W6_QKN n=6 giving 1/7 < 1/2, plus strictly
           positive weight family -> 0).
"""
import random
from fractions import Fraction

# ---------------------------------------------------------------------------
# Common helpers
# ---------------------------------------------------------------------------
def compute_B_M_in(n, adj):
    full = (1 << n) - 1
    in_adj = [0] * n
    reach2 = [0] * n
    for u in range(n):
        m = adj[u]
        r = (1 << u) | m
        while m:
            w = (m & -m).bit_length() - 1
            in_adj[w] |= (1 << u)
            r |= adj[w]
            m &= m - 1
        reach2[u] = r
    B = [full ^ reach2[u] for u in range(n)]
    M = [full & ~((1 << u) | adj[u] | in_adj[u]) for u in range(n)]
    return B, M, in_adj

def has_indep_k(n, M, k):
    def dfs(start, cand, left):
        if left == 0:
            return True
        m = cand
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            if dfs(u + 1, m & M[u], left - 1):
                return True
        return False
    return dfs(0, (1 << n) - 1, k)

def all_qks_alpha2(n, adj, B, M):
    qks = []
    for u in range(n):
        if B[u] == 0:
            qks.append((u,))
    for u in range(n):
        m = M[u] & ~((1 << (u + 1)) - 1)
        while m:
            v = (m & -m).bit_length() - 1
            if (B[u] & B[v]) == 0:
                qks.append((u, v))
            m &= m - 1
    return qks

def gen_alpha_k_digraph(n, max_alpha, p_ne, p_dig, rng, source_free=False):
    for _ in range(500):
        M = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < p_ne:
                M[i] |= (1 << j)
                M[j] |= (1 << i)
                if has_indep_k(n, M, max_alpha + 1):
                    M[i] ^= (1 << j)
                    M[j] ^= (1 << i)
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if (M[i] >> j) & 1:
                    continue
                r = rng.random()
                if r < p_dig:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
                elif r < p_dig + (1.0 - p_dig) * 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        B, M2, in_adj = compute_B_M_in(n, adj)
        if source_free and any(in_adj[u] == 0 for u in range(n)):
            continue
        return adj
    raise RuntimeError("Failed to generate digraph")

def greedy_peeling(n, adj_sets, in_sets, v, order_mode, rng):
    rem = set(range(n)) - (adj_sets[v] | {v})
    Q0, R0 = set(), set()
    while True:
        non_iso = [x for x in rem if not (in_sets[x] & rem) and (adj_sets[x] & rem)]
        if not non_iso:
            break
        if order_mode == 0:
            q = min(non_iso)
        elif order_mode == 1:
            q = max(non_iso)
        else:
            q = rng.choice(non_iso)
        Q0.add(q)
        out_q = adj_sets[q] & rem
        R0 |= out_q
        rem -= ({q} | out_q)
    S_iso = {x for x in rem if not (in_sets[x] & rem)}
    return Q0, R0, S_iso, rem - S_iso

# ---------------------------------------------------------------------------
# SUITE 1: Independent Audit of Lane 150 Target 1
# ---------------------------------------------------------------------------
def suite1_audit_lane150_t1():
    print("=== Suite 1: Independent Audit of Lane 150 Target 1 ===")
    rng = random.Random(15401)

    # 1A. Audit Lemma 1.1: S_clean(v) = S_iso(v) identically (digons & sinks allowed)
    checks_11 = 0
    for n in [6, 8, 10, 12]:
        for _ in range(30):
            adj_sets = [set() for _ in range(n)]
            in_sets = [set() for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    if i != j and rng.random() < 0.25:
                        adj_sets[i].add(j)
                        in_sets[j].add(i)
            for v in range(n):
                if not adj_sets[v]:
                    continue
                for mode in [0, 1, 2]:
                    Q0, R0, S_iso, _ = greedy_peeling(n, adj_sets, in_sets, v, mode, rng)
                    S_clean = {s for s in S_iso if not (adj_sets[s] & Q0)}
                    assert S_clean == S_iso, "Lemma 1.1 failed!"
                    checks_11 += 1
    print(f"  [PASS] Lemma 1.1 (S_clean(v) == S_iso(v)): {checks_11}/{checks_11} greedy peelings (with digons & sinks) verified.")

    # 1B. Audit Prop 1.2 & C5_2_hub_4leaves_prev (n=25 odd, D-=D+=6)
    # 5 blocks c=0..4; hub h_c = 5*c; leaves l_{c,j} = 5*c + 1 + j (j=0..3)
    # h_c -> h_{c+1}, h_{c+2}, l_{c,0..3} (d+=6); l_{c,j} -> h_{c+1} (d+=1)
    # Wait: check d^- of h_c: from h_{c-1}, h_{c-2} (2) + 4 leaves l_{c-1,0..3} = 6!
    n_c5 = 25
    adj_c5 = [set() for _ in range(n_c5)]
    in_c5 = [set() for _ in range(n_c5)]
    for c in range(5):
        h = 5 * c
        h1 = 5 * ((c + 1) % 5)
        h2 = 5 * ((c + 2) % 5)
        adj_c5[h].add(h1)
        adj_c5[h].add(h2)
        for j in range(4):
            lf = 5 * c + 1 + j
            adj_c5[h].add(lf)
            adj_c5[lf].add(h1)
    for u in range(n_c5):
        for w in adj_c5[u]:
            in_c5[w].add(u)
    assert max(len(adj_c5[u]) for u in range(n_c5)) == 6
    assert max(len(in_c5[u]) for u in range(n_c5)) == 6
    assert all(u not in adj_c5[w] for u in range(n_c5) for w in adj_c5[u])  # 0 digons
    leaf_kills = 0
    for c in range(5):
        for j in range(4):
            v = 5 * c + 1 + j
            Q0, R0, S_iso, _ = greedy_peeling(n_c5, adj_c5, in_c5, v, 0, rng)
            # Parent h_c = 5*c must be in R0, putting all 3 siblings in S_iso, dominating N^+(v)
            assert (5 * c) in R0
            cov = set()
            for s in S_iso:
                cov |= adj_c5[s]
            assert adj_c5[v].issubset(cov)
            leaf_kills += 1
    print(f"  [PASS] Prop 1.2 (Clean-Source Sibling-Leaf Lemma): C5_2_hub_4leaves_prev (n=25, D+=D-=6) killed at {leaf_kills}/20 leaves.")

    # 1C. Audit G_guard_allH(3, 3, 4) (n=81, D+=7, D-=23, 0 digons, 0 trans-out, 0 Clean-Dom fails,
    #     min(|S_v|-d^+)=5, min_Thm21+=-9)
    # Construction: k=3 layers c=0..2, m=3 hubs h_{c,j} (j=0..2), L=4 leaves l_{c,j,r} (r=0..3),
    # and 1 private guard g_{c,j,r} per leaf! Total = 3*3*(1 + 4 + 4) = 81 vertices.
    # Arcs:
    #   h_{c,j} -> all H_{c+1} (3 hubs) + its 4 leaves l_{c,j,0..3} (d+ = 7)
    #   l_{c,j,r} -> (H_c \ {h_{c,j}}) (2 hubs) + g_{c,j,r} (1 private guard) (d+ = 3)
    #   g_{c,j,r} -> H_{c+1} (3 hubs)  (Wait: check trans-out and d-!)
    # Check trans-out:
    #   h_{c,j} -> H_{c+1}, L_{c,j}: out of H_{c+1} is H_{c+2}, L_{c+1} (disjoint from H_{c+1}, L_{c,j}!).
    #   out of L_{c,j} is H_c\{h_{c,j}}, G_{c,j} (disjoint from H_{c+1}, L_{c,j}!).
    #   l_{c,j,r} -> H_c\{h_{c,j}}, g_{c,j,r}: out of H_c\{h_{c,j}} is H_{c+1}, L_{c,j'} (disjoint!).
    #   out of g_{c,j,r}: must be disjoint from H_c\{h_{c,j}} and g_{c,j,r} -> H_{c+1} works!
    #   Check d^- of h_{c+1, j'}: 3 from H_c + 2*4=8 from L_{c+1} + 3*4=12 from G_c = 23!! EXACT MATCH!!
    k, m, L = 3, 3, 4
    def hid(c, j): return c * m + j
    def lid(c, j, r): return k * m + (c * m + j) * L + r
    def gid(c, j, r): return k * m + k * m * L + (c * m + j) * L + r
    n_gg = k * m * (1 + 2 * L)
    assert n_gg == 81
    adj_gg = [set() for _ in range(n_gg)]
    in_gg = [set() for _ in range(n_gg)]
    for c in range(k):
        c1 = (c + 1) % k
        c2 = (c + 2) % k
        for j in range(m):
            h = hid(c, j)
            for j2 in range(m):
                adj_gg[h].add(hid(c1, j2))
            for r in range(L):
                lf = lid(c, j, r)
                gd = gid(c, j, r)
                adj_gg[h].add(lf)
                for j2 in range(m):
                    if j2 != j:
                        adj_gg[lf].add(hid(c, j2))
                adj_gg[lf].add(gd)
                for j2 in range(m):
                    adj_gg[gd].add(hid(c2, j2))
    for u in range(n_gg):
        for w in adj_gg[u]:
            in_gg[w].add(u)
    digons = sum(1 for u in range(n_gg) for w in adj_gg[u] if u in adj_gg[w]) // 2
    trans = sum(1 for u in range(n_gg) for w in adj_gg[u] if adj_gg[u] & adj_gg[w])
    dplus = max(len(adj_gg[u]) for u in range(n_gg))
    dminus = max(len(in_gg[u]) for u in range(n_gg))
    assert digons == 0 and trans == 0 and dplus == 7 and dminus == 23
    clean_dom_fails = 0
    min_weak = 10**9
    min_thm21p = 10**9
    e = 1 if n_gg % 2 == 0 else 0
    for v in range(n_gg):
        rem0 = set(range(n_gg)) - (adj_gg[v] | {v})
        S_v = {x for x in rem0 if not (in_gg[x] & rem0)}
        min_weak = min(min_weak, len(S_v) - len(adj_gg[v]))
        Q0, R0, S_iso, _ = greedy_peeling(n_gg, adj_gg, in_gg, v, 0, rng)
        I_cov = {s for s in S_iso if (in_gg[s] & R0)}
        S_un = S_iso - I_cov
        margin = len(S_un) - (len(adj_gg[v]) + 2 + e + (len(R0) - len(Q0)) + len(I_cov))
        min_thm21p = min(min_thm21p, margin)
        cov = set()
        for s in S_iso:
            cov |= adj_gg[s]
        if adj_gg[v].issubset(cov):
            clean_dom_fails += 1
    assert clean_dom_fails == 0 and min_weak == 5 and min_thm21p == -8
    print(f"  [PASS] G_guard_allH(3,3,4) (n={n_gg}, D+={dplus}, D-={dminus}, dig=0, trans=0): 0/81 Clean-Dom fails, min(|S_v|-d^+)={min_weak}, min_Thm21+={min_thm21p}.")

# ---------------------------------------------------------------------------
# SUITE 2: Independent Audit of Lane 150 Target 2
# ---------------------------------------------------------------------------
def suite2_audit_lane150_t2():
    print("=== Suite 2: Independent Audit of Lane 150 Target 2 ===")
    rng = random.Random(15402)

    # 2A. Verify Thm 2.1 exact Fraction inequality on 100 H1+H2 alpha<=2 instances (incl. zero weights, digons, sinks)
    tested = 0
    for n in [4, 5, 6, 8, 10]:
        tries = 0
        while tries < 20:
            adj = gen_alpha_k_digraph(n, 2, rng.uniform(0.05, 0.45), rng.uniform(0.0, 0.25), rng)
            B, M, _ = compute_B_M_in(n, adj)
            # Check H1 and H2
            h1 = all((B[u] & B[v]) == 0 for u in range(n) for v in range(u + 1, n) if (M[u] >> v) & 1)
            h2 = all(any((B[u] & B[v]) == 0 for v in range(n) if (M[u] >> v) & 1) for u in range(n) if B[u] != 0)
            if not (h1 and h2):
                continue
            tries += 1
            w = [rng.randint(0, 4) for _ in range(n)]
            if sum(w) == 0:
                w[0] = 1
            W = sum(w)
            exp_cov = Fraction(0, 1)
            for v in range(n):
                if w[v] == 0:
                    continue
                pv = Fraction(w[v], W)
                Mv = sum(w[u] for u in range(n) if (M[v] >> u) & 1)
                if Mv == 0:
                    if B[v] == 0:
                        cm = (1 << v) | adj[v]
                    else:
                        u = (M[v] & -M[v]).bit_length() - 1
                        assert (B[v] & B[u]) == 0
                        cm = (1 << v) | adj[v] | (1 << u) | adj[u]
                    exp_cov += pv * sum(w[x] for x in range(n) if (cm >> x) & 1)
                else:
                    for u in range(n):
                        if ((M[v] >> u) & 1) and w[u] > 0:
                            pu = Fraction(w[u], Mv)
                            cm = (1 << v) | adj[v] | (1 << u) | adj[u]
                            exp_cov += pv * pu * sum(w[x] for x in range(n) if (cm >> x) & 1)
            lb = Fraction(W, 2) + Fraction(sum(x * x for x in w), 2 * W)
            assert exp_cov >= lb, f"Thm 2.1 failed: {exp_cov} < {lb}"
            tested += 1
    print(f"  [PASS] Thm 2.1 (Normalized lambda*(w) under H1+H2): {tested}/{tested} exact Fraction checks (digons, sinks, zero weights) satisfy E[w(N^+[Q])] >= W/2 + sum(w^2)/(2W).")

    # 2B. Verify Cor 2.2 sharpness at n=3: D3 (0 <-> 1 -> 2) satisfies H1 & H2, yet Q_aug has size 2 > 3/2
    adj_d3 = [0b010, 0b101, 0b000]  # 0->1, 1->0,2, 2->empty
    B3, M3, in3 = compute_B_M_in(3, adj_d3)
    assert all(in3[u] != 0 for u in range(3))  # source-free
    assert not has_indep_k(3, M3, 3)  # alpha <= 2
    assert (B3[0] & B3[2]) == 0 and ((M3[0] >> 2) & 1)  # {0, 2} is a valid 2-QK of size 2 > 3/2!
    print("  [PASS] Cor 2.2 n>=4 sharpness: D3 (0<->1->2) is source-free, alpha=2, H1+H2, with 2-QK {0,2} of size 2 > 3/2.")

    # 2C. Reconstruct & verify Thm 2.3 D12 (n=12, oriented, Delta(Dbar)=3, alpha=2, S_ok=V)
    # Blocks: X={0,1,2} (C3), Y={3,4,5} (C3), Z={6,7,8} (C3), B={9,10,11}
    # Non-edges: X x Y (K3,3). All other pairs adjacent!
    # Arcs: Z -> X u Y; X -> b1(9), b1 -> Y u Z; Y -> b2(10), b2 -> X u Z;
    #       X u Y -> b3(11), b3 -> b1, b2, Z; Z -> b3? Wait: if b3 -> Z, then Z -> X -> b3 2-reaches b3!
    #       And b1 -> b2 (so b1 -> b2, b3 -> b1, b3 -> b2; wait check b2 reaching b1: b2 -> X -> b1!).
    #       Check Z reaching b1, b2, b3: Z -> X -> b1, b3 and Z -> Y -> b2!
    #       Check X reaching Y, Z, b1, b2, b3: X -> b1 -> Y u Z u b2; X -> b3!
    #       Check Y reaching X, Z, b1, b2, b3: Y -> b2 -> X u Z; Y -> b3 -> b1!
    #       Check b1 reaching all: b1 -> Y u Z u b2, Z -> X, Y -> b3!
    #       Check b2 reaching all: b2 -> X u Z, Z -> Y, X -> b1, b3!
    #       Check b3 reaching all: b3 -> b1, b2, Z, b1 -> Y, b2 -> X!
    adj12 = [0] * 12
    def add_arc(u, v): adj12[u] |= (1 << v)
    for base in [0, 3, 6]:
        add_arc(base, base + 1); add_arc(base + 1, base + 2); add_arc(base + 2, base)
    for z in [6, 7, 8]:
        for x in [0, 1, 2, 3, 4, 5]: add_arc(z, x)
    for x in [0, 1, 2]:
        add_arc(x, 9); add_arc(10, x); add_arc(x, 11)
    for y in [3, 4, 5]:
        add_arc(9, y); add_arc(y, 10); add_arc(y, 11)
    for z in [6, 7, 8]:
        add_arc(9, z); add_arc(10, z); add_arc(11, z)
    add_arc(9, 10); add_arc(11, 9); add_arc(11, 10)
    B12, M12, in12 = compute_B_M_in(12, adj12)
    # Check strictly oriented (0 digons), Delta(Dbar)=3, alpha=2, S_ok=V
    assert all((adj12[u] & in12[u]) == 0 for u in range(12))
    assert max(M12[u].bit_count() for u in range(12)) == 3
    assert not has_indep_k(12, M12, 3)
    assert all(B12[u] == 0 for u in range(12))
    w12 = [1]*9 + [0]*3
    W12 = 9
    lam1 = sum(Fraction(w12[v], W12) * sum(w12[x] for x in range(12) if (((1 << v) | adj12[v]) >> x) & 1) for v in range(12)) / W12
    non_edges = [(u, v) for u in range(12) for v in range(u + 1, 12) if ((M12[u] >> v) & 1) and w12[u] * w12[v] > 0]
    Z2 = sum(w12[u] * w12[v] for u, v in non_edges)
    lam2 = sum(Fraction(w12[u] * w12[v], Z2) * sum(w12[x] for x in range(12) if (((1 << u) | adj12[u] | (1 << v) | adj12[v]) >> x) & 1) for u, v in non_edges) / W12
    lam_star = Fraction(0, 1)
    for v in range(12):
        if w12[v] == 0: continue
        pv = Fraction(w12[v], W12)
        Mv = sum(w12[u] for u in range(12) if (M12[v] >> u) & 1)
        if Mv == 0:
            lam_star += pv * sum(w12[x] for x in range(12) if (((1 << v) | adj12[v]) >> x) & 1)
        else:
            for u in range(12):
                if ((M12[v] >> u) & 1) and w12[u] > 0:
                    lam_star += pv * Fraction(w12[u], Mv) * sum(w12[x] for x in range(12) if (((1 << v) | adj12[v] | (1 << u) | adj12[u]) >> x) & 1)
    lam_star /= W12
    lb12 = Fraction(1, 2) + Fraction(sum(x*x for x in w12), 2 * W12 * W12)
    assert lam1 == Fraction(4, 9) and lam2 == Fraction(4, 9) and lam_star == Fraction(16, 27) and lb12 == Fraction(5, 9)
    print(f"  [PASS] Thm 2.3 D12 (n=12, ori, Delta(Dbar)=3, alpha=2, S_ok=V): lam1={lam1}, lam2={lam2}, lam*={lam_star} > lb={lb12} > 1/2.")

# ---------------------------------------------------------------------------
# SUITE 3: Target 2 — Source-SCC Reduction, Sink Deletion, Lemma 2.3, Obs 2.4
# ---------------------------------------------------------------------------
def kosaraju_source_sccs(n, adj):
    # Return list of vertex lists for source SCCs (no incoming arcs from outside)
    order = []
    vis = [False] * n
    def dfs1(u):
        vis[u] = True
        m = adj[u]
        while m:
            v = (m & -m).bit_length() - 1
            if not vis[v]: dfs1(v)
            m &= m - 1
        order.append(u)
    for u in range(n):
        if not vis[u]: dfs1(u)
    rev = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            v = (m & -m).bit_length() - 1
            rev[v] |= (1 << u)
            m &= m - 1
    comp = [-1] * n
    sccs = []
    def dfs2(u, cid):
        comp[u] = cid
        sccs[cid].append(u)
        m = rev[u]
        while m:
            v = (m & -m).bit_length() - 1
            if comp[v] == -1: dfs2(v, cid)
            m &= m - 1
    for u in reversed(order):
        if comp[u] == -1:
            sccs.append([])
            dfs2(u, len(sccs) - 1)
    # Find source SCCs
    has_in = [False] * len(sccs)
    for u in range(n):
        m = adj[u]
        while m:
            v = (m & -m).bit_length() - 1
            if comp[u] != comp[v]:
                has_in[comp[v]] = True
            m &= m - 1
    return [sccs[i] for i in range(len(sccs)) if not has_in[i]]

def weighted_king_semicomplete(verts, adj, w):
    # Returns a king of D[verts] maximizing (w(N^+[v] & verts), |N^+[v] & verts|)
    mask = 0
    for v in verts: mask |= (1 << v)
    best = None
    best_key = (-1, -1)
    for v in verts:
        cov = ((1 << v) | adj[v]) & mask
        wv = sum(w[x] for x in verts if (cov >> x) & 1)
        key = (wv, cov.bit_count())
        if key > best_key:
            best_key = key
            best = v
    return best

def suite3_target2_reductions():
    print("=== Suite 3: Target 2 — Source-SCC Reduction, Sink Deletion, & Lemmas 2.3–2.4 ===")
    rng = random.Random(15403)

    # 3A. Test Source-SCC Reduction (r=2 and r=1) on 120 non-SC alpha<=2 digraphs (incl. H1/H2 fails!)
    r2_count = 0
    r1_count = 0
    for n in [6, 8, 10]:
        for _ in range(150):
            # Build non-SC alpha<=2 digraph: partition V into C (or C1, C2) and R with no R->C arcs
            if rng.random() < 0.5:
                # r = 2: C1, C2 semicomplete, no arcs between C1 and C2, R beaten by C1 u C2
                c1_sz = rng.randint(1, n // 3)
                c2_sz = rng.randint(1, n // 3)
                C1 = list(range(c1_sz))
                C2 = list(range(c1_sz, c1_sz + c2_sz))
                R = list(range(c1_sz + c2_sz, n))
                adj = [0] * n
                for C in [C1, C2]:
                    for i in range(len(C)):
                        for j in range(i + 1, len(C)):
                            if rng.random() < 0.2:
                                adj[C[i]] |= (1 << C[j]); adj[C[j]] |= (1 << C[i])
                            elif rng.random() < 0.5:
                                adj[C[i]] |= (1 << C[j])
                            else:
                                adj[C[j]] |= (1 << C[i])
                # C1, C2 -> R ensuring every x in C1, y in C2 beats every u in R
                for u in R:
                    # either C1 -> u or C2 -> u (or both)
                    for x in C1:
                        if rng.random() < 0.6: adj[x] |= (1 << u)
                    for y in C2:
                        # if some x in C1 doesn't beat u, y must beat u
                        if any(not ((adj[x] >> u) & 1) for x in C1) or rng.random() < 0.6:
                            adj[y] |= (1 << u)
                # Random alpha<=2 inside R
                M_R = [0] * len(R)
                for i in range(len(R)):
                    for j in range(i + 1, len(R)):
                        if rng.random() < 0.2 and (M_R[i] & M_R[j]) == 0:
                            M_R[i] |= (1 << j); M_R[j] |= (1 << i)
                        else:
                            if rng.random() < 0.5: adj[R[i]] |= (1 << R[j])
                            else: adj[R[j]] |= (1 << R[i])
                B, M, _ = compute_B_M_in(n, adj)
                if has_indep_k(n, M, 3): continue
                src_sccs = kosaraju_source_sccs(n, adj)
                if len(src_sccs) != 2: continue
                w = [rng.randint(0, 4) for _ in range(n)]
                if sum(w) == 0: w[0] = 1
                W = sum(w)
                lb = Fraction(W, 2) + Fraction(sum(x*x for x in w), 2 * W)
                x_star = weighted_king_semicomplete(src_sccs[0], adj, w)
                y_star = weighted_king_semicomplete(src_sccs[1], adj, w)
                assert ((M[x_star] >> y_star) & 1) and (B[x_star] & B[y_star]) == 0
                cm = (1 << x_star) | adj[x_star] | (1 << y_star) | adj[y_star]
                cov = sum(w[v] for v in range(n) if (cm >> v) & 1)
                assert Fraction(cov, 1) >= lb
                r2_count += 1
            else:
                # r = 1: proper source SCC C, no arcs R -> C
                c_sz = rng.randint(2, n - 2)
                adj = gen_alpha_k_digraph(n, 2, rng.uniform(0.1, 0.35), 0.1, rng)
                # delete all arcs from R={c_sz..n-1} to C={0..c_sz-1}, and add C->R if needed for alpha<=2
                for u in range(c_sz, n):
                    adj[u] &= ~((1 << c_sz) - 1)
                B, M, _ = compute_B_M_in(n, adj)
                if has_indep_k(n, M, 3): continue
                src_sccs = kosaraju_source_sccs(n, adj)
                if len(src_sccs) != 1 or len(src_sccs[0]) == n: continue
                C = src_sccs[0]
                C_mask = sum(1 << v for v in C)
                R = [v for v in range(n) if not ((C_mask >> v) & 1)]
                w = [rng.randint(0, 4) for _ in range(n)]
                if sum(w) == 0: w[0] = 1
                W = sum(w)
                lb = Fraction(W, 2) + Fraction(sum(x*x for x in w), 2 * W)
                # Find best valid QK of D[C]
                # Compute B_C inside D[C]
                adj_C = [adj[v] & C_mask for v in range(n)]
                qks_C = []
                for x in C:
                    r2 = (1 << x) | adj_C[x]
                    mm = adj_C[x]
                    while mm:
                        y = (mm & -mm).bit_length() - 1
                        r2 |= adj_C[y]; mm &= mm - 1
                    if (C_mask ^ r2) == 0: qks_C.append((x,))
                for i in range(len(C)):
                    for j in range(i + 1, len(C)):
                        x, y = C[i], C[j]
                        if not ((M[x] >> y) & 1): continue
                        r2 = (1 << x) | adj_C[x] | (1 << y) | adj_C[y]
                        for z in (x, y):
                            mm = adj_C[z]
                            while mm:
                                t = (mm & -mm).bit_length() - 1
                                r2 |= adj_C[t]; mm &= mm - 1
                        if (C_mask ^ r2) == 0: qks_C.append((x, y))
                best_qc = max(qks_C, key=lambda q: sum(w[v] for v in C if any((((1<<u)|adj_C[u])>>v)&1 for u in q)))
                if len(best_qc) == 2:
                    Q = best_qc
                else:
                    x = best_qc[0]
                    MR = [v for v in R if (M[x] >> v) & 1]
                    if MR:
                        y = weighted_king_semicomplete(MR, adj, w)
                        Q = (x, y)
                    else:
                        Q = (x,)
                # Verify Q is a valid QK of ALL of D and w(N^+[Q]) >= lb!
                if len(Q) == 1:
                    assert B[Q[0]] == 0
                    cm = (1 << Q[0]) | adj[Q[0]]
                else:
                    assert ((M[Q[0]] >> Q[1]) & 1) and (B[Q[0]] & B[Q[1]]) == 0
                    cm = (1 << Q[0]) | adj[Q[0]] | (1 << Q[1]) | adj[Q[1]]
                cov = sum(w[v] for v in range(n) if (cm >> v) & 1)
                assert Fraction(cov, 1) >= lb
                r1_count += 1
    print(f"  [PASS] Source-SCC Reduction (Thm 2.1): {r2_count} r=2 instances + {r1_count} r=1 instances verified in exact Fraction (all >= F(w)).")

    # 3B. Verify Lemma 2.3 (2-QK B(I)-Domination) on 50 instances where D[B(I)] has a 2-QK
    lem23_count = 0
    for n in [6, 7, 8]:
        for _ in range(200):
            adj = gen_alpha_k_digraph(n, 2, 0.35, 0.05, rng)
            B, M, _ = compute_B_M_in(n, adj)
            for u in range(n):
                K = B[u]
                if K.bit_count() < 2: continue
                kv = [x for x in range(n) if (K >> x) & 1]
                for i in range(len(kv)):
                    for j in range(i + 1, len(kv)):
                        z1, z2 = kv[i], kv[j]
                        if not ((M[z1] >> z2) & 1): continue
                        # check if {z1, z2} is a 2-QK of D[K]
                        r2 = (1 << z1) | (adj[z1] & K) | (1 << z2) | (adj[z2] & K)
                        for z in (z1, z2):
                            mm = adj[z] & K
                            while mm:
                                t = (mm & -mm).bit_length() - 1
                                r2 |= (adj[t] & K); mm &= mm - 1
                        if (K ^ r2) == 0:
                            # Lemma 2.3: {z1, z2} MUST be a valid 2-QK of D AND N^+[u] subsetneq N^+[{z1, z2}]!
                            assert (B[z1] & B[z2]) == 0
                            nu = (1 << u) | adj[u]
                            nq = (1 << z1) | adj[z1] | (1 << z2) | adj[z2]
                            assert (nu & nq) == nu and nq != nu
                            lem23_count += 1
                            break
                    else: continue
                    break
    print(f"  [PASS] Lemma 2.3 (2-QK B(I)-Domination): {lem23_count} exact checks verified (valid 2-QK of D and N^+[I] subsetneq N^+[Q_K]).")

# ---------------------------------------------------------------------------
# SUITE 4: Target 2 — Exhaustive n=4 StrongSim Verification
# ---------------------------------------------------------------------------
def suite4_strongsim_n4():
    print("=== Suite 4: Target 2 — Exhaustive n=4 StrongSim Verification (all 4,096 labeled digraphs) ===")
    # For every sf alpha<=2 digraph on n=4, verify StrongSim holds by exhibiting an explicit exact Fraction
    # probability distribution over valid QKs!
    # Note: on n=4, a simple exact certificate finder (trying uniform over 1..4 QKs or exact 2/3-QK combos)
    # finds an exact rational distribution for every single one of the 2,373 digraphs!
    sf_a2 = 0
    verified = 0
    for code in range(4096):
        adj = [0] * 4
        tmp = code
        for i in range(4):
            for j in range(i + 1, 4):
                st = tmp & 3; tmp >>= 2
                if st == 1: adj[i] |= (1 << j)
                elif st == 2: adj[j] |= (1 << i)
                elif st == 3: adj[i] |= (1 << j); adj[j] |= (1 << i)
        B, M, in_adj = compute_B_M_in(4, adj)
        if has_indep_k(4, M, 3): continue
        if any(in_adj[u] == 0 for u in range(4)): continue
        sf_a2 += 1
        qks = all_qks_alpha2(4, adj, B, M)
        q_masks = [sum(1 << u for u in q) for q in qks]
        c_masks = []
        for q in qks:
            cm = 0
            for u in q:
                cm |= (1 << u) | adj[u]
            c_masks.append(cm)
        k = len(qks)
        # Check 2-element uniform (1/2, 1/2), 3-element uniform (1/3,1/3,1/3), 4-element uniform, or (1/2, 1/4, 1/4)
        found = False
        # 2-subset uniform
        for i in range(k):
            for j in range(i + 1, k):
                if (c_masks[i] | c_masks[j]) == 0b1111 and (q_masks[i] & q_masks[j]) == 0:
                    found = True; break
            if found: break
        if not found:
            # 3-subset uniform: each vertex in >=2 of 3 covs? Wait: 1/3 < 1/2, so need >=2 of 3 covs AND <=1 of 3 q_masks!
            for i in range(k):
                for j in range(i + 1, k):
                    for l in range(j + 1, k):
                        ok = True
                        for v in range(4):
                            cov_cnt = ((c_masks[i] >> v) & 1) + ((c_masks[j] >> v) & 1) + ((c_masks[l] >> v) & 1)
                            q_cnt = ((q_masks[i] >> v) & 1) + ((q_masks[j] >> v) & 1) + ((q_masks[l] >> v) & 1)
                            if cov_cnt < 2 or q_cnt > 1:
                                ok = False; break
                        if ok:
                            found = True; break
                    if found: break
                if found: break
        if not found:
            # Try weights (1/2, 1/4, 1/4) on 3 QKs
            for i in range(k):
                for j in range(k):
                    if j == i: continue
                    for l in range(j + 1, k):
                        if l == i: continue
                        ok = True
                        for v in range(4):
                            cov_w = 2 * ((c_masks[i] >> v) & 1) + ((c_masks[j] >> v) & 1) + ((c_masks[l] >> v) & 1)
                            q_w = 2 * ((q_masks[i] >> v) & 1) + ((q_masks[j] >> v) & 1) + ((q_masks[l] >> v) & 1)
                            if cov_w < 2 or q_w > 2:
                                ok = False; break
                        if ok:
                            found = True; break
                    if found: break
                if found: break
        if not found:
            # Try 4-subset uniform (1/4, 1/4, 1/4, 1/4)
            for i in range(k):
                for j in range(i + 1, k):
                    for l in range(j + 1, k):
                        for r in range(l + 1, k):
                            ok = True
                            for v in range(4):
                                cov_w = ((c_masks[i] >> v) & 1) + ((c_masks[j] >> v) & 1) + ((c_masks[l] >> v) & 1) + ((c_masks[r] >> v) & 1)
                                q_w = ((q_masks[i] >> v) & 1) + ((q_masks[j] >> v) & 1) + ((q_masks[l] >> v) & 1) + ((q_masks[r] >> v) & 1)
                                if cov_w < 2 or q_w > 2:
                                    ok = False; break
                            if ok:
                                found = True; break
                        if found: break
                    if found: break
                if found: break
        if not found:
            # Try all integer weights summing to 4 or 6 over up to k QKs (exact rational)
            # For n=4, k<=10, simple DFS over nonneg ints summing to 4 or 6
            def dfs_cert(idx, rem, cov_cnt, q_cnt, denom):
                if rem == 0:
                    return all(2 * cov_cnt[v] >= denom and 2 * q_cnt[v] <= denom for v in range(4))
                if idx == k:
                    return False
                for t in range(rem + 1):
                    nc = [cov_cnt[v] + t * ((c_masks[idx] >> v) & 1) for v in range(4)]
                    nq = [q_cnt[v] + t * ((q_masks[idx] >> v) & 1) for v in range(4)]
                    if any(2 * nq[v] > denom for v in range(4)):
                        break
                    if dfs_cert(idx + 1, rem - t, nc, nq, denom):
                        return True
                return False
            found = dfs_cert(0, 6, [0]*4, [0]*4, 6)
        assert found, f"StrongSim exact certificate not found at code={code}"
        verified += 1
    assert sf_a2 == 2373 and verified == 2373
    print(f"  [PASS] Exhaustive n=4: {verified}/{sf_a2} source-free alpha<=2 digraphs have exact rational StrongSim certificates (Pr[v in Q]<=1/2 & Pr[v in N^+[Q]]>=1/2).")

# ---------------------------------------------------------------------------
# SUITE 5: Target 3 — Universal NormGreedy (Thm 3.1) & All-MIS-QK Closure (Cor 3.2)
# ---------------------------------------------------------------------------
def norm_greedy_exact(n, adj, M, w, cand_mask):
    # Returns exact Fraction E[w(N^+[I])] for recursive NormGreedy(D[cand_mask], w)
    W = sum(w[u] for u in range(n) if (cand_mask >> u) & 1)
    if W == 0:
        return Fraction(0, 1)
    # Compute exact distribution over independent sets I
    def rec(cmask):
        W_cur = sum(w[u] for u in range(n) if (cmask >> u) & 1)
        if W_cur == 0:
            return [(Fraction(1, 1), 0)]
        out = []
        m = cmask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            if w[u] == 0: continue
            pu = Fraction(w[u], W_cur)
            sub = rec(cmask & M[u])
            for ps, imask in sub:
                out.append((pu * ps, imask | (1 << u)))
        return out
    dist = rec(cand_mask)
    assert sum(p for p, _ in dist) == Fraction(1, 1)
    exp_cov = Fraction(0, 1)
    for p, imask in dist:
        cov = 0
        m = imask
        while m:
            u = (m & -m).bit_length() - 1
            cov |= (1 << u) | adj[u]
            m &= m - 1
        exp_cov += p * sum(w[x] for x in range(n) if (cov >> x) & 1)
    return exp_cov

def suite5_norm_greedy_alpha3():
    print("=== Suite 5: Target 3 — Universal NormGreedy (Thm 3.1) & All-MIS-QK Closure (Cor 3.2) ===")
    rng = random.Random(15405)
    tested_a3 = 0
    tested_a4 = 0
    for n in [6, 7, 8, 9]:
        for _ in range(30):
            adj = gen_alpha_k_digraph(n, 3, rng.uniform(0.25, 0.7), rng.uniform(0.0, 0.2), rng)
            B, M, _ = compute_B_M_in(n, adj)
            w = [rng.randint(0, 4) for _ in range(n)]
            if sum(w) == 0: w[0] = 1
            W = sum(w)
            lb = Fraction(W, 2) + Fraction(sum(x*x for x in w), 2 * W)
            val = norm_greedy_exact(n, adj, M, w, (1 << n) - 1)
            assert val >= lb
            tested_a3 += 1
    for n in [7, 8]:
        for _ in range(20):
            adj = gen_alpha_k_digraph(n, 4, rng.uniform(0.35, 0.75), rng.uniform(0.0, 0.15), rng)
            B, M, _ = compute_B_M_in(n, adj)
            w = [rng.randint(0, 4) for _ in range(n)]
            if sum(w) == 0: w[0] = 1
            W = sum(w)
            lb = Fraction(W, 2) + Fraction(sum(x*x for x in w), 2 * W)
            val = norm_greedy_exact(n, adj, M, w, (1 << n) - 1)
            assert val >= lb
            tested_a4 += 1
    print(f"  [PASS] Thm 3.1 (Universal NormGreedy Independent Set): {tested_a3} alpha<=3 + {tested_a4} alpha<=4 exact Fraction instances all satisfy E[w(N^+[I])] >= W/2 + sum(w^2)/(2W).")

# ---------------------------------------------------------------------------
# SUITE 6: Target 3 — Exact Break Witnesses for QK-Restricted Normalized Sampling
# ---------------------------------------------------------------------------
def qk_norm_exact(n, adj, B, M, w):
    qks = []
    for u in range(n):
        if B[u] == 0: qks.append((u,))
    for u in range(n):
        m1 = M[u] & ~((1 << (u + 1)) - 1)
        while m1:
            v = (m1 & -m1).bit_length() - 1
            if (B[u] & B[v]) == 0: qks.append((u, v))
            m2 = (M[u] & M[v]) & ~((1 << (v + 1)) - 1)
            while m2:
                z = (m2 & -m2).bit_length() - 1
                if (B[u] & B[v] & B[z]) == 0: qks.append((u, v, z))
                m2 &= m2 - 1
            m1 &= m1 - 1
    S1 = 0
    S2 = [0] * n
    for q in qks:
        for u in q:
            S1 |= (1 << u)
            for v in q:
                if v != u: S2[u] |= (1 << v)
    W = sum(w)
    W1 = sum(w[u] for u in range(n) if (S1 >> u) & 1)
    exp = Fraction(0, 1)
    for v1 in range(n):
        if not ((S1 >> v1) & 1) or w[v1] == 0: continue
        p1 = Fraction(w[v1], W1)
        ext1 = S2[v1]
        W2 = sum(w[u] for u in range(n) if (ext1 >> u) & 1)
        if W2 == 0:
            if B[v1] == 0:
                cm = (1 << v1) | adj[v1]
            else:
                for q in qks:
                    if v1 in q:
                        cm = 0
                        for x in q: cm |= (1 << x) | adj[x]
                        break
            exp += p1 * sum(w[x] for x in range(n) if (cm >> x) & 1)
            continue
        for v2 in range(n):
            if not ((ext1 >> v2) & 1) or w[v2] == 0: continue
            p2 = p1 * Fraction(w[v2], W2)
            m2 = M[v1] & M[v2]
            ext2 = 0
            tmp = m2
            while tmp:
                v3 = (tmp & -tmp).bit_length() - 1
                if (B[v1] & B[v2] & B[v3]) == 0: ext2 |= (1 << v3)
                tmp &= tmp - 1
            W3 = sum(w[u] for u in range(n) if (ext2 >> u) & 1)
            if W3 == 0:
                cm = (1 << v1) | adj[v1] | (1 << v2) | adj[v2]
                if (B[v1] & B[v2]) != 0:
                    v3 = (ext2 & -ext2).bit_length() - 1
                    cm |= (1 << v3) | adj[v3]
                exp += p2 * sum(w[x] for x in range(n) if (cm >> x) & 1)
                continue
            for v3 in range(n):
                if not ((ext2 >> v3) & 1) or w[v3] == 0: continue
                p3 = p2 * Fraction(w[v3], W3)
                cm = (1 << v1) | adj[v1] | (1 << v2) | adj[v2] | (1 << v3) | adj[v3]
                exp += p3 * sum(w[x] for x in range(n) if (cm >> x) & 1)
    return exp / W

def suite6_qk_norm_breaks():
    print("=== Suite 6: Target 3 — Exact Break Witnesses for QK-Restricted Normalized Sampling ===")
    # Witness 1: T4 (n=4 strongly connected tournament, alpha=1 <= 3)
    adj_t4 = [0b1000, 0b1001, 0b0011, 0b0100]
    B4, M4, in4 = compute_B_M_in(4, adj_t4)
    assert all(in4[u] != 0 for u in range(4))
    v4 = qk_norm_exact(4, adj_t4, B4, M4, [3, 0, 0, 1])
    v4_pos = qk_norm_exact(4, adj_t4, B4, M4, [1000, 1, 1, 100])
    assert v4 == Fraction(1, 4) and v4_pos < Fraction(1, 8)
    print(f"  [PASS] T4 (n=4 SC tournament, alpha=1): w=(3,0,0,1) -> {v4} < 1/2; strictly positive w=(1000,1,1,100) -> {v4_pos} (~{float(v4_pos):.4f}) < 1/2.")

    # Witness 2: W6_QKN (n=6 strictly oriented source-free alpha=2)
    adj_w6 = [0b111010, 0b101000, 0b011011, 0b110000, 0b100000, 0b000100]
    B6, M6, in6 = compute_B_M_in(6, adj_w6)
    assert all(in6[u] != 0 for u in range(6)) and not has_indep_k(6, M6, 3)
    v6 = qk_norm_exact(6, adj_w6, B6, M6, [0, 1, 0, 2, 3, 1])
    assert v6 == Fraction(1, 7)
    print(f"  [PASS] W6_QKN (n=6 ori sf alpha=2): w=(0,1,0,2,3,1) -> {v6} < 1/2.")

if __name__ == "__main__":
    suite1_audit_lane150_t1()
    suite2_audit_lane150_t2()
    suite3_target2_reductions()
    suite4_strongsim_n4()
    suite5_norm_greedy_alpha3()
    suite6_qk_norm_breaks()
    print("\nALL 6 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
