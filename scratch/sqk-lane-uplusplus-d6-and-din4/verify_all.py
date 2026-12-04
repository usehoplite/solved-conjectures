#!/usr/bin/env python3
"""Exact integer verification for Lane 126:
- Suite 1: Audited Airtight Theorem U++ (a1=0 edge-case witness + constructive lifts)
- Suite 2: Target 1 (Delta^+(D) <= 6 under Theorem U++, Cay(Z_12,{1,3,7})+3p, sharp Delta^+=7 refutation)
- Suite 3: Target 2 (Unconditional 1-hop discharging proofs for sink-free Delta^-(D) <= 4 [digons]
           and oriented sink-free Delta^-(D) <= 5, sharp at Delta^-(D) = 6)
"""
import random

def build_masks(n, arcs):
    out_m = [0] * n
    in_m = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out_m[u] |= (1 << v)
        in_m[v] |= (1 << u)
    return out_m, in_m

def min_set_cover(sets, target):
    if target == 0:
        return 0, []
    # Deduplicate / filter dominated sets while tracking original indices
    filtered = []
    for idx, c in sets:
        c &= target
        if c:
            filtered.append((idx, c))
    filtered.sort(key=lambda x: -x[1].bit_count())
    cov = []
    for idx, c in filtered:
        if not any((c & c2) == c for _, c2 in cov):
            cov.append((idx, c))
    m = len(cov)
    suf = [0] * (m + 1)
    for i in range(m - 1, -1, -1):
        suf[i] = suf[i + 1] | cov[i][1]
    if suf[0] != target:
        return None, None
    best_sz = [m + 1]
    best_sol = [None]

    # Greedy upper bound
    cur = 0
    gsol = []
    while cur != target:
        bi = max(range(m), key=lambda i: (cov[i][1] & ~cur).bit_count())
        cur |= cov[bi][1]
        gsol.append(cov[bi][0])
    best_sz[0] = len(gsol)
    best_sol[0] = gsol

    def dfs(i, cur_m, chosen):
        if cur_m == target:
            if len(chosen) < best_sz[0]:
                best_sz[0] = len(chosen)
                best_sol[0] = list(chosen)
            return
        if len(chosen) + 1 >= best_sz[0] or i == m:
            return
        if (cur_m | suf[i]) != target:
            return
        rem = target & ~cur_m
        # MRV bit
        best_b = -1
        best_deg = m + 1
        tmp = rem
        while tmp:
            b = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            deg = sum(1 for j in range(i, m) if (cov[j][1] >> b) & 1)
            if deg < best_deg:
                best_deg = deg
                best_b = b
                if deg <= 1:
                    break
        if best_deg == 0:
            return
        for j in range(i, m):
            if (cov[j][1] >> best_b) & 1:
                chosen.append(cov[j][0])
                dfs(j + 1, cur_m | cov[j][1], chosen)
                chosen.pop()

    dfs(0, 0, [])
    return best_sz[0], best_sol[0]

def eval_vertex_upp(n, out_m, in_m, v, require_a1_dom=True):
    np = (1 << v) | out_m[v]
    S = 0
    for u in range(n):
        if (np >> u) & 1:
            continue
        if (in_m[u] & ~np) == 0:
            S |= (1 << u)
    T = 0
    tmp = S
    while tmp:
        s = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        T |= out_m[s]
    T &= ~(np | S)
    dplus = out_m[v].bit_count()
    s_sz = S.bit_count()
    t_sz = T.bit_count()
    u_plus = 1 + dplus + t_sz - s_sz
    a1 = ((in_m[v] & S) == 0)
    target = S | T
    if require_a1_dom and not a1:
        target |= np
    sets = []
    tmp = S
    while tmp:
        s = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        o1 = out_m[s]
        o2 = o1
        t2 = o1
        while t2:
            x = (t2 & -t2).bit_length() - 1
            t2 &= t2 - 1
            o2 |= out_m[x]
        cov = (1 << s) | (o1 & T) | (o2 & S)
        if require_a1_dom and not a1:
            cov |= (o2 & np)
        sets.append((s, cov & target))
    s_rep_sz, s_rep_list = min_set_cover(sets, target)
    u_pp = 1 + dplus + s_sz + t_sz - 2 * s_rep_sz
    return {
        "u_plus": u_plus,
        "u_pp": u_pp,
        "S": S,
        "T": T,
        "np": np,
        "a1": a1,
        "s_rep_sz": s_rep_sz,
        "s_rep_list": s_rep_list,
    }

def verify_qk(n, out_m, Q_mask):
    # Independence
    tmp = Q_mask
    while tmp:
        q = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        if out_m[q] & Q_mask:
            return False, "not independent"
    # 2-domination
    dom1 = Q_mask
    tmp = Q_mask
    while tmp:
        q = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        dom1 |= out_m[q]
    dom2 = dom1
    tmp = dom1
    while tmp:
        x = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        dom2 |= out_m[x]
    all_mask = (1 << n) - 1
    if dom2 != all_mask:
        return False, "not 2-dominating"
    if Q_mask.bit_count() * 2 > n:
        return False, f"too large: {Q_mask.bit_count()} > {n//2}"
    return True, "ok"

def solve_upp_recursive(n, out_m, in_m):
    """Constructive Airtight Theorem U++ solver on source-free digraph."""
    if n == 0:
        return 0
    # Find a non-sink v with u_pp >= 0
    best_v = None
    best_info = None
    for v in range(n):
        if out_m[v] == 0:
            continue
        info = eval_vertex_upp(n, out_m, in_m, v, require_a1_dom=True)
        if info["u_pp"] >= 0:
            best_v = v
            best_info = info
            break
    assert best_v is not None, "No U++ vertex found!"
    v = best_v
    U = best_info["np"] | best_info["S"] | best_info["T"]
    all_m = (1 << n) - 1
    H = all_m & ~U
    # Airtight CSC on H
    Q_cur = 0
    while True:
        # find source in H
        src = -1
        tmp = H
        while tmp:
            w = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            if (in_m[w] & H) == 0:
                src = w
                break
        if src == -1:
            break
        if (out_m[src] & H) == 0:
            # Rule (i): isolated source
            H &= ~(1 << src)
        else:
            # Rule (ii): non-isolated source
            Q_cur |= (1 << src)
            H &= ~((1 << src) | (out_m[src] & H))
    # Recurse on source-free H*
    H_nodes = [i for i in range(n) if (H >> i) & 1]
    Q_star = 0
    if H_nodes:
        idx_map = {orig: i for i, orig in enumerate(H_nodes)}
        sub_arcs = []
        for orig_u in H_nodes:
            t = out_m[orig_u] & H
            while t:
                orig_w = (t & -t).bit_length() - 1
                t &= t - 1
                sub_arcs.append((idx_map[orig_u], idx_map[orig_w]))
        so, si = build_masks(len(H_nodes), sub_arcs)
        sub_Q = solve_upp_recursive(len(H_nodes), so, si)
        for i, orig_u in enumerate(H_nodes):
            if (sub_Q >> i) & 1:
                Q_star |= (1 << orig_u)
    Qp = Q_cur | Q_star
    v_in_Nplus_Qp = ((in_m[v] & Qp) != 0)
    if (not best_info["a1"]) or v_in_Nplus_Qp:
        # Branch 1: Q0 = S_rep(v)
        Q0 = 0
        for s in best_info["s_rep_list"]:
            Q0 |= (1 << s)
    else:
        # Branch 2: Q0 = {v} U S_dom(v)
        sets = []
        tmp = best_info["S"]
        while tmp:
            s = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            sets.append((s, out_m[s] & best_info["T"]))
        _, sdom = min_set_cover(sets, best_info["T"])
        Q0 = (1 << v)
        for s in sdom:
            Q0 |= (1 << s)
    Q = Q0 | Qp
    ok, msg = verify_qk(n, out_m, Q)
    assert ok, f"Invalid QK produced by U++: {msg}"
    return Q

def make_cayley_plus(m, gens, q, shifts):
    n = m * (1 + q)
    arcs = []
    for h in range(m):
        for g in gens:
            arcs.append((h, (h + g) % m))
        for j in range(q):
            p = m + h * q + j
            arcs.append((h, p))
            if j < len(shifts) and shifts[j] is not None:
                arcs.append((p, (h + shifts[j]) % m))
    return n, arcs

def make_ck_ir_qp(k, r, q, pmode):
    H = k * r
    n = H * (1 + q)
    hid = lambda i, a: i * r + a
    arcs = []
    for i in range(k):
        for a in range(r):
            u = hid(i, a)
            for b in range(r):
                arcs.append((u, hid((i + 1) % k, b)))
            for j in range(q):
                p = H + u * q + j
                arcs.append((u, p))
                if pmode == "same_all":
                    for b in range(r):
                        if b != a:
                            arcs.append((p, hid(i, b)))
                elif pmode == "prev_all":
                    for b in range(r):
                        arcs.append((p, hid((i - 1) % k, b)))
    return n, arcs

def max_upp_and_uplus(n, out_m, in_m):
    mu_p = -10**9
    mu_pp = -10**9
    for v in range(n):
        if out_m[v] == 0:
            continue
        info = eval_vertex_upp(n, out_m, in_m, v, require_a1_dom=True)
        mu_p = max(mu_p, info["u_plus"])
        mu_pp = max(mu_pp, info["u_pp"])
    return mu_p, mu_pp

print("=== Suite 1: Audited Airtight Theorem U++ (a1=0 Edge-Case & Constructive Solver) ===")
# 1a. Explicit 5-vertex witness showing why Condition 3 (2-dom N+[v] when a1=0) is mandatory:
# v=0 -> {1, 2}, S(0)={3, 4} (1->3, 1->4), 3->1 (so 3 2-doms 4 via 3->1->4), 4->0 (so a1(0)=0!),
# and 2->3? No, keep N-(3)={1}, N-(4)={1}, 2->1 (so 2 is non-sink).
# Wait: H0 = empty, so Q' = empty, v not in N+(Q')!
# Naive S_rep = {3} 1-doms T=empty and 2-doms S={3,4}, but does NOT 2-dom v=0 or 2!
arcs_a1 = [(0, 1), (0, 2), (1, 3), (1, 4), (3, 1), (4, 0), (2, 1)]
o_a1, i_a1 = build_masks(5, arcs_a1)
info_naive = eval_vertex_upp(5, o_a1, i_a1, 0, require_a1_dom=False)
info_airtight = eval_vertex_upp(5, o_a1, i_a1, 0, require_a1_dom=True)
assert info_naive["a1"] is False
assert info_naive["s_rep_list"] == [3]
ok_naive, _ = verify_qk(5, o_a1, 1 << 3)
assert not ok_naive, "Naive S_rep={3} should FAIL 2-domination of v=0 and 2!"
assert info_airtight["s_rep_sz"] == 2
ok_airtight, _ = verify_qk(5, o_a1, (1 << 3) | (1 << 4))
assert ok_airtight, "Airtight S_rep={3,4} must be a valid QK!"
print("  PASS a1=0 edge-case witness (n=5): naive S_rep={3} fails 2-domination; airtight Condition 3 requires {3,4} (valid QK)")

# 1b. Constructive Airtight Theorem U++ solver on 300 random sink-free Delta^+(D) <= 6 digraphs (oriented & digons)
rng = random.Random(2026)
for allow_digon in [0, 1]:
    for trial in range(150):
        n = rng.randint(6, 28)
        arcs = [(i, (i + 1) % n) for i in range(n)]
        out_deg = [1] * n
        aset = set(arcs)
        for _ in range(rng.randint(0, 4 * n)):
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u == v or (u, v) in aset or out_deg[u] >= 6:
                continue
            if not allow_digon and (v, u) in aset:
                continue
            aset.add((u, v))
            arcs.append((u, v))
            out_deg[u] += 1
        o, i_m = build_masks(n, arcs)
        Q = solve_upp_recursive(n, o, i_m)
        ok, msg = verify_qk(n, o, Q)
        assert ok, msg
print("  PASS 300/300 constructive recursive Airtight Theorem U++ solves on sink-free Delta^+(D) <= 6 (150 ori + 150 digons)")

print("\n=== Suite 2: Target 1 — Delta^+(D) <= 6 Boundary under Theorem U++ ===")
# 2a. Cay(Z_12,{1,3,7})+3sinks (n=48, arbitrary-sink Delta+=6)
n, arcs = make_cayley_plus(12, [1, 3, 7], 3, [])
o, i_m = build_masks(n, arcs)
mup, mupp = max_upp_and_uplus(n, o, i_m)
assert mup == -2 and mupp == -2
print(f"  PASS Cay(Z_12,{{1,3,7}})+3sinks   (n={n}, D+=6, sinks): max_U+={mup}, max_U++={mupp}")

# 2b. Cay(Z_11,{1,2,3,5})+2sinks (n=33, even 2 private sinks/hub refutes single-vertex U++)
n, arcs = make_cayley_plus(11, [1, 2, 3, 5], 2, [])
o, i_m = build_masks(n, arcs)
mup, mupp = max_upp_and_uplus(n, o, i_m)
assert mup == -1 and mupp == -1
print(f"  PASS Cay(Z_11,{{1,2,3,5}})+2sinks (n={n}, D+=6, 2sinks): max_U+={mup}, max_U++={mupp}")

# 2c. Cay(Z_12,{1,3,7})+3p (n=48, sink-free Delta+=6, ALL 11 uniform shifts)
min_shift_upp = 10**9
for sh in range(1, 12):
    n, arcs = make_cayley_plus(12, [1, 3, 7], 3, [sh, sh, sh])
    o, i_m = build_masks(n, arcs)
    mup, mupp = max_upp_and_uplus(n, o, i_m)
    assert mup >= 0 and mupp >= 0
    min_shift_upp = min(min_shift_upp, mupp)
assert min_shift_upp == 0
print(f"  PASS Cay(Z_12,{{1,3,7}})+3p       (n=48, D+=6, sf): ALL 11 uniform shifts pass (min max_U++={min_shift_upp})")

# 2d. C_3[I_3]+3p(prev-all) (n=36, tight sink-free Delta+=6 witness)
n, arcs = make_ck_ir_qp(3, 3, 3, "prev_all")
o, i_m = build_masks(n, arcs)
mup, mupp = max_upp_and_uplus(n, o, i_m)
assert mup == 0 and mupp == 0
print(f"  PASS C_3[I_3]+3p(prev-all)        (n={n}, D+=6, ori SC sf): tight max_U+={mup}, max_U++={mupp}")

# 2e. C_3[I_3]+4p(prev-all) (n=45, SHARP refutation of Theorem U++ at Delta^+(D) = 7)
n, arcs = make_ck_ir_qp(3, 3, 4, "prev_all")
o, i_m = build_masks(n, arcs)
assert max(x.bit_count() for x in o) == 7
mup, mupp = max_upp_and_uplus(n, o, i_m)
assert mup == -2 and mupp == -2
print(f"  PASS C_3[I_3]+4p(prev-all)        (n={n}, D+=7, ori SC sf): SHARP REFUTATION max_U++={mupp}")

print("\n=== Suite 3: Target 2 — Unconditional Discharging Proofs for Sink-Free Delta^-(D) <= 4 & <= 5 ===")
def verify_discharging_d4(n, out_m, in_m):
    d_in = [in_m[u].bit_count() for u in range(n)]
    d_out = [out_m[u].bit_count() for u in range(n)]
    S_sz = [0] * n
    A_sz = [0] * n
    for v in range(n):
        np = (1 << v) | out_m[v]
        for u in range(n):
            if not ((np >> u) & 1) and (in_m[u] & ~np) == 0:
                S_sz[v] += 1
                A_sz[u] += 1
    # Check Lemma: |A(x)| <= min_{u in N-(x)} d-(u)
    for x in range(n):
        min_du = min(d_in[u] for u in range(n) if (in_m[x] >> u) & 1)
        assert A_sz[x] <= min_du
    # Check exact charge conservation of Phi_final = (|A(w)| - d-(w) - 2) - 1[w in V1]*d+(w) + |N-(w) cap V1|
    V1 = {w for w in range(n) if d_in[w] == 1}
    phi0 = [A_sz[w] - d_in[w] - 2 for w in range(n)]
    phif = [
        phi0[w] - (d_out[w] if w in V1 else 0) + sum(1 for u in V1 if (in_m[w] >> u) & 1)
        for w in range(n)
    ]
    assert sum(phif) == sum(phi0)
    assert all(x <= 0 for x in phif)
    assert sum(phif) < 0  # strict contradiction to Delta(v) >= 2 everywhere!
    assert min(S_sz[v] - d_out[v] for v in range(n)) <= 1

def verify_discharging_d5_ori(n, out_m, in_m):
    d_in = [in_m[u].bit_count() for u in range(n)]
    d_out = [out_m[u].bit_count() for u in range(n)]
    S = [0] * n
    T = [0] * n
    A_sz = [0] * n
    for v in range(n):
        np = (1 << v) | out_m[v]
        s = 0
        for u in range(n):
            if not ((np >> u) & 1) and (in_m[u] & ~np) == 0:
                s |= (1 << u)
                A_sz[u] += 1
        S[v] = s
        t = 0
        tmp = s
        while tmp:
            b = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            t |= out_m[b]
        T[v] = t & ~(np | s)
    # Verify exact conservation of Theorem B discharging
    V12 = {w for w in range(n) if d_in[w] <= 2}
    phi0 = [A_sz[w] - d_in[w] - T[w].bit_count() - 2 for w in range(n)]
    phif = [
        phi0[w] - (d_out[w] if w in V12 else 0) + sum(1 for u in V12 if (in_m[w] >> u) & 1)
        for w in range(n)
    ]
    assert sum(phif) == sum(phi0)
    assert min(S[v].bit_count() - d_out[v] - T[v].bit_count() for v in range(n)) <= 1

for trial in range(1000):
    n = rng.randint(4, 22)
    arcs = [(i, (i + 1) % n) for i in range(n)]
    din = [1] * n
    aset = set(arcs)
    for _ in range(rng.randint(0, 3 * n)):
        u, v = rng.randrange(n), rng.randrange(n)
        if u != v and (u, v) not in aset and din[v] < 4:
            aset.add((u, v)); arcs.append((u, v)); din[v] += 1
    o, i_m = build_masks(n, arcs)
    verify_discharging_d4(n, o, i_m)
print("  PASS Theorem A (sink-free Delta^-(D) <= 4, ARBITRARY DIGONS): 1000/1000 graphs satisfy sum(Phi_final) < 0 & min Delta <= +1")

for trial in range(1000):
    n = rng.randint(5, 22)
    arcs = [(i, (i + 1) % n) for i in range(n)]
    din = [1] * n
    aset = set(arcs)
    for _ in range(rng.randint(0, 4 * n)):
        u, v = rng.randrange(n), rng.randrange(n)
        if u != v and (u, v) not in aset and (v, u) not in aset and din[v] < 5:
            aset.add((u, v)); arcs.append((u, v)); din[v] += 1
    o, i_m = build_masks(n, arcs)
    verify_discharging_d5_ori(n, o, i_m)
print("  PASS Theorem B (oriented sink-free Delta^-(D) <= 5): 1000/1000 graphs satisfy min(Delta - |T|) <= +1")

# Sharpness at Delta^-(D) = 6: SL-C_3[I_2]+4p (n=30, oriented SC sink-free, Delta^- = 6, min(Delta - |T|) = +2)
n, arcs = make_ck_ir_qp(3, 2, 4, "same_all")
o, i_m = build_masks(n, arcs)
assert max(x.bit_count() for x in i_m) == 6
assert max(x.bit_count() for x in o) == 6
mup, mupp = max_upp_and_uplus(n, o, i_m)
assert mup == -1  # min(Delta - |T|) = +2 => max_U+ = 1 - 2 = -1
print(f"  PASS Sharpness at Delta^-(D) = 6: SL-C_3[I_2]+4p (n={n}, ori SC sf, D-=6): max_U+={mup} (min(Delta-|T|)=+2)")

print("\nALL VERIFICATION SUITES PASSED (EXIT 0).")
