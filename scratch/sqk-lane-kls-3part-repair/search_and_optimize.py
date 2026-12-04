#!/usr/bin/env python3
"""
1. Minimize n for symmetric 3-part chi_vec(D) <= 3 KLS-peeling refutation (digon & oriented).
2. Check chromatic number chi(G) of the core (is it <= 5? <= 4?).
3. Test repaired Q(W) on the n=25 single-B obstruction.
"""
from collections import deque

def is_acyclic(n, adj, subset):
    sub = set(subset)
    indeg = {v: 0 for v in sub}
    for u in sub:
        for v in adj[u]:
            if v in sub:
                indeg[v] += 1
    q = deque([v for v in sub if indeg[v] == 0])
    cnt = 0
    while q:
        u = q.popleft()
        cnt += 1
        for v in adj[u]:
            if v in sub:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(sub)

def unique_acyclic_kernel(n, adj, B):
    sub = set(B)
    indeg = {v: 0 for v in sub}
    for u in sub:
        for v in adj[u]:
            if v in sub:
                indeg[v] += 1
    q = deque([v for v in sub if indeg[v] == 0])
    topo = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in adj[u]:
            if v in sub:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    assert len(topo) == len(sub)
    R = set()
    dom = set()
    for v in topo:
        if v not in dom:
            R.add(v)
            dom.add(v)
            for w in adj[v]:
                if w in sub:
                    dom.add(w)
    return R

def all_qks(verts, adj):
    verts = list(verts)
    k = len(verts)
    if k == 0:
        return [set()]
    idx = {v: i for i, v in enumerate(verts)}
    out_mask = [0] * k
    for i, u in enumerate(verts):
        m = 0
        for v in adj[u]:
            if v in idx:
                m |= (1 << idx[v])
        out_mask[i] = m
    full = (1 << k) - 1
    qks = []
    for mask in range(1, 1 << k):
        ok = True
        for i in range(k):
            if (mask >> i) & 1:
                if out_mask[i] & mask:
                    ok = False
                    break
        if not ok:
            continue
        n1 = mask
        for i in range(k):
            if (mask >> i) & 1:
                n1 |= out_mask[i]
        n2 = n1
        for i in range(k):
            if (n1 >> i) & 1:
                n2 |= out_mask[i]
        if n2 == full:
            qks.append({verts[i] for i in range(k) if (mask >> i) & 1})
    return qks

def verify_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        for v in adj[u]:
            if v in Q:
                return False, "not independent"
    n1 = set(Q)
    for u in Q:
        n1.update(adj[u])
    n2 = set(n1)
    for u in n1:
        n2.update(adj[u])
    if len(n2) != n:
        return False, f"missed {n - len(n2)}"
    return True, "ok"

def is_k_colorable(n_core, adj, k):
    uadj = [set() for _ in range(n_core)]
    for u in range(n_core):
        for v in adj[u]:
            if v < n_core and u != v:
                uadj[u].add(v)
                uadj[v].add(u)
    colors = [-1] * n_core
    def bt(v):
        if v == n_core:
            return True
        used = {colors[w] for w in uadj[v] if colors[w] != -1}
        for c in range(k):
            if c not in used:
                colors[v] = c
                if bt(v + 1):
                    return True
                colors[v] = -1
        return False
    return bt(0)

def count_digons(n, adj):
    cnt = 0
    for u in range(n):
        for v in adj[u]:
            if u < v and u in adj[v]:
                cnt += 1
    return cnt

def kls_peel_analysis(n, adj, B):
    assert is_acyclic(n, adj, B)
    Bset = set(B)
    for v in range(n):
        if v not in Bset:
            if is_acyclic(n, adj, Bset | {v}):
                return {"maximal": False, "can_add": v}
    R = unique_acyclic_kernel(n, adj, Bset)
    Y = set()
    for r in R:
        Y.update(adj[r])
    U = set(range(n)) - R - Y
    R_active = [r for r in R if adj[r]]
    R0 = set(R_active)
    for r in list(R_active):
        cand = R0 - {r}
        cov = set()
        for x in cand:
            cov.update(adj[x])
        if cov == Y:
            R0 = cand
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    S2p = {x for x in (R - R0) if in_adj[x] & Y}
    T2 = {x for x in (R - R0) if not (in_adj[x] & Y)}
    K1 = R0 | T2
    ok1, _ = verify_qk(n, adj, K1)
    assert ok1
    qks_U = all_qks(U, adj)
    best_Q = None
    for W in qks_U:
        n1_W = set(W)
        for w in W:
            n1_W.update(adj[w])
        R1 = R0 - n1_W
        base = W | R1
        n1_b = set(base)
        for x in base:
            n1_b.update(adj[x])
        n2_b = set(n1_b)
        for x in n1_b:
            n2_b.update(adj[x])
        S_lost = (S2p | T2) - n2_b
        QW = base | S_lost
        ok2, _ = verify_qk(n, adj, QW)
        assert ok2
        if best_Q is None or len(QW) < len(best_Q):
            best_Q = QW
    return {
        "maximal": True,
        "len_R0": len(R0),
        "len_Y": len(Y),
        "len_U": len(U),
        "len_S2p": len(S2p),
        "len_T2": len(T2),
        "len_K1": len(K1),
        "min_QW": len(best_Q),
    }

def test_digon_3part(xa, xb, xc, s0, s1, s2, verbose=False):
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    s_list = [s0, s1, s2]
    sinks = {}
    for i in range(3):
        counts = {'y': s_list[i], 'a': xa, 'b': xb, 'c': xc}
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(3):
        ri, yi, ai, bi, ci = [idx[(x, i)] for x in ['r', 'y', 'a', 'b', 'c']]
        adj[ri].update([yi, ai, bi, ci])
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            for s in sinks[(name, i)]:
                adj[idx[(name, i)]].add(s)
        for j in range(3):
            if j == i:
                continue
            rj, yj, aj, bj = [idx[(x, j)] for x in ['r', 'y', 'a', 'b']]
            adj[ri].update([rj, yj])
            adj[yi].add(bj)
            adj[bj].add(ci)
            adj[ci].add(aj)
            for name in ['a', 'b', 'c']:
                adj[idx[(name, j)]].add(ri)
    all_sinks = set(range(core_n, n))
    V_parts = [{idx[(x, i)] for x in ['r', 'y', 'a', 'b', 'c']} for i in range(3)]
    B_parts = [V_parts[i] | {idx[('y', j)] for j in range(3) if j != i} | all_sinks for i in range(3)]
    res = [kls_peel_analysis(n, adj, B_parts[i]) for i in range(3)]
    if verbose:
        print(f"n={n} (floor={n//2}), digons={count_digons(n, adj)}, "
              f"4-col={is_k_colorable(core_n, adj, 4)}, 5-col={is_k_colorable(core_n, adj, 5)}, 6-col={is_k_colorable(core_n, adj, 6)}")
        for i, r in enumerate(res):
            print(f"  Part {i}: {r}")
    return all(r["maximal"] and min(r["len_K1"], r["min_QW"]) > n // 2 for r in res), n

best_digon = None
for xa in range(1, 35):
    for xb in range(xa, xa + 5):
        for xc in range(max(1, xa // 2 - 2), xa // 2 + 3):
            M3 = xa + xb + xc
            max_S = M3 - 14
            if max_S < 0:
                continue
            loss = min(xa+xb+3*xc, 2*xa+xb+xc, 2*xb+2*xc, 3*xa+xb, xa+2*xb, 3*xb+xc)
            min_S = 3*M3 - 2*loss + 12
            if min_S <= max_S:
                S = max(0, min_S)
                n_tot = 15 + S + 3*M3
                if best_digon is None or n_tot < best_digon[0]:
                    best_digon = (n_tot, xa, xb, xc, S)

print("=== Best Digon (3-digon) 3-part chi_vec <= 3 ===")
if best_digon:
    n_tot, xa, xb, xc, S = best_digon
    s0, s1, s2 = S // 3, (S + 1) // 3, (S + 2) // 3
    ok, _ = test_digon_3part(xa, xb, xc, s0, s1, s2, verbose=True)
    print(f"Verified ALL THREE PARTS FAIL: {ok} with (xa={xa}, xb={xb}, xc={xc}, S={S})")

def test_oriented_3part(xa, xb, xc, S, verbose=False):
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'rp', 'w', 'q', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    s_list = [S // 3, (S + 1) // 3, (S + 2) // 3]
    sinks = {}
    for i in range(3):
        counts = {'y': s_list[i], 'a': xa, 'b': xb, 'c': xc}
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(3):
        ri, rpi, wi, qi, yi, ai, bi, ci = [idx[(x, i)] for x in ['r', 'rp', 'w', 'q', 'y', 'a', 'b', 'c']]
        # Inside V_i: r_i, rp_i -> w_i, q_i, y_i, a_i, b_i, c_i; w_i -> q_i; a_i -> b_i (acyclic!)
        adj[ri].update([wi, qi, yi, ai, bi, ci])
        adj[rpi].update([wi, qi, yi, ai, bi, ci])
        adj[wi].add(qi)
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            for s in sinks[(name, i)]:
                adj[idx[(name, i)]].add(s)
        j = (i + 1) % 3
        rj, rpj = idx[('r', j)], idx[('rp', j)]
        adj[ri].add(rj)
        adj[rj].add(rpi)
        adj[rpi].add(rpj)
        adj[rpj].add(ri)
        for k in range(3):
            if k == i:
                continue
            rk, rpk, wk, qk, yk, ak, bk = [idx[(x, k)] for x in ['r', 'rp', 'w', 'q', 'y', 'a', 'b']]
            # Put wk, yk in Y^(i) via ri (0 digons); wi -> qk blocks qk from B_i via ri -> wi -> qk -> ri
            adj[ri].update([wk, yk])
            adj[wi].add(qk)
            # Block rk, rpk from B_i via C_3: wi -> qi -> rk -> wi and wi -> qi -> rpk -> wi
            adj[qi].update([rk, rpk])
            adj[yi].add(bk)
            adj[rk].add(wi)
            adj[rpk].add(wi)
            adj[bk].add(ci)
            adj[ci].add(ak)
            for name in ['a', 'b', 'c']:
                adj[idx[(name, k)]].update([ri, rpi])

    assert count_digons(n, adj) == 0, f"Has {count_digons(n, adj)} digons!"
    all_sinks = set(range(core_n, n))
    V_parts = [{idx[(x, i)] for x in ['r', 'rp', 'w', 'q', 'y', 'a', 'b', 'c']} for i in range(3)]
    B_parts = []
    for i in range(3):
        B = set(V_parts[i]) | all_sinks
        assert is_acyclic(n, adj, B)
        for v in range(n):
            if v not in B and is_acyclic(n, adj, B | {v}):
                B.add(v)
        B_parts.append(B)
    res = [kls_peel_analysis(n, adj, B_parts[i]) for i in range(3)]
    if verbose:
        print(f"ORIENTED n={n} (floor={n//2}), digons={count_digons(n, adj)}, "
              f"4-col={is_k_colorable(core_n, adj, 4)}, 5-col={is_k_colorable(core_n, adj, 5)}, 6-col={is_k_colorable(core_n, adj, 6)}")
        for i, r in enumerate(res):
            print(f"  Part {i}: {r}")
    return all(r["maximal"] and min(r["len_K1"], r["min_QW"]) > n // 2 for r in res), n

print("\n=== Testing ORIENTED (0-digon) 3-part chi_vec <= 3 ===")
best_ori = None
for xa in range(1, 60):
    for xb in range(xa, xa + 6):
        for xc in range(max(1, xa // 2 - 2), xa // 2 + 3):
            M3 = xa + xb + xc
            max_S = M3 - 21
            if max_S < 0:
                continue
            loss = min(xa+xb+3*xc, 2*xa+xb+xc, 2*xb+2*xc, 3*xa+xb, xa+2*xb, 3*xb+xc)
            min_S = 3*M3 - 2*loss + 21
            if min_S <= max_S:
                S = max(0, min_S)
                n_tot = 24 + S + 3*M3
                if best_ori is None or n_tot < best_ori[0]:
                    best_ori = (n_tot, xa, xb, xc, S)

if best_ori:
    n_tot, xa, xb, xc, S = best_ori
    ok, _ = test_oriented_3part(xa, xb, xc, S, verbose=True)
    print(f"Verified ORIENTED ALL THREE PARTS FAIL: {ok} with (xa={xa}, xb={xb}, xc={xc}, S={S})")

def test_5col_3part(xa, xb, xc, S, verbose=False):
    """
    Split-root 3-part chi_vec<=3 AND 5-colorable (even check 4-colorable!):
    r_0, r_1, r_2 have NO edges between them (all get color 0).
    rp_0, rp_1, rp_2 form a digon K_3 (colors 1, 2, 3) and dominate r_j, y_j, rp_j.
    U^(i) = {a_j, b_j, c_j : j != i} has back-arcs to r_i (color 0) AND rp_i?
    Wait: if U^(i) has back-arcs to rp_i, then a_j is adjacent to rp_0, rp_1, rp_2!
    To keep chi(G) <= 5: a_i, b_i, c_i are ONLY adjacent to r_0, r_1, r_2 (color 0) and each other (colors 1, 2, 3),
    while rp_i ONLY needs back-arcs from a_j, b_j, c_j if rp_i is in R0^(i) and kills S2p!
    Wait: if rp_i only dominates r_j, rp_j (NOT y_i, a_i, b_i, c_i!), then rp_i does NOT need to be killed by W!
    Keeping rp_i in R1 ONLY adds +1 to |Q(W)| (in fact makes |Q(W)| BIGGER by +1!!).
    WHOA! Let's check that!
    """
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'rp', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    s_list = [S // 3, (S + 1) // 3, (S + 2) // 3]
    sinks = {}
    for i in range(3):
        counts = {'y': s_list[i], 'a': xa, 'b': xb, 'c': xc}
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(3):
        ri, rpi, yi, ai, bi, ci = [idx[(x, i)] for x in ['r', 'rp', 'y', 'a', 'b', 'c']]
        adj[ri].update([yi, ai, bi, ci])
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            for s in sinks[(name, i)]:
                adj[idx[(name, i)]].add(s)
        for j in range(3):
            if j == i:
                continue
            rj, rpj, yj, aj, bj = [idx[(x, j)] for x in ['r', 'rp', 'y', 'a', 'b']]
            # rp_i <-> rp_j, rp_i -> r_j, r_i -> y_j (NO r_i <-> r_j, NO a,b,c -> rp!)
            adj[rpi].update([rpj, rj])
            adj[rj].add(rpi) # blocks r_j from B_i via rpi -> r_j -> rpi
            adj[ri].add(yj)
            adj[yi].add(bj)
            adj[bj].add(ci)
            adj[ci].add(aj)
            for name in ['a', 'b', 'c']:
                adj[idx[(name, j)]].add(ri)
    all_sinks = set(range(core_n, n))
    V_parts = [{idx[(x, i)] for x in ['r', 'rp', 'y', 'a', 'b', 'c']} for i in range(3)]
    B_parts = []
    for i in range(3):
        B = set(V_parts[i]) | all_sinks
        assert is_acyclic(n, adj, B)
        for v in range(n):
            if v not in B and is_acyclic(n, adj, B | {v}):
                B.add(v)
        B_parts.append(B)
    res = [kls_peel_analysis(n, adj, B_parts[i]) for i in range(3)]
    if verbose:
        print(f"5-COL n={n} (floor={n//2}), digons={count_digons(n, adj)}, "
              f"4-col={is_k_colorable(core_n, adj, 4)}, 5-col={is_k_colorable(core_n, adj, 5)}")
        for i, r in enumerate(res):
            print(f"  Part {i}: {r}")
    return all(r["maximal"] and min(r["len_K1"], r["min_QW"]) > n // 2 for r in res), n

print("\n=== Testing 5-COLORABLE (even 4-colorable!) 3-part chi_vec <= 3 ===")
ok5, n5 = test_5col_3part(26, 26, 13, 51, verbose=True)
print(f"Verified 5-COL ALL THREE PARTS FAIL: {ok5} at n={n5}")

print("\n=== Single-B n=25 Obstruction (t=4, s=8) with Repaired Q(W) ===")
def test_n25():
    n = 25
    adj = [set() for _ in range(n)]
    adj[0].add(1)
    adj[1].update([2, 3, 4])
    adj[2].add(3); adj[3].add(4); adj[4].add(2)
    for u in [2, 3, 4]:
        adj[u].add(0)
    for s in range(5, 13):
        adj[1].add(s)
    for i, u in enumerate([2, 3, 4]):
        for t in range(13 + 4*i, 13 + 4*(i+1)):
            adj[u].add(t)
    B = {0, 1} | set(range(5, 25))
    res = kls_peel_analysis(n, adj, B)
    print(f"n=25, digons={count_digons(n, adj)}, 4-col={is_k_colorable(5, adj, 4)}, 3-col={is_k_colorable(5, adj, 3)}")
    print(f"  Analysis on B: {res}")
    ok_y, _ = verify_qk(n, adj, {1})
    print(f"  True QK {{y}} valid: {ok_y} (size 1)")

test_n25()
