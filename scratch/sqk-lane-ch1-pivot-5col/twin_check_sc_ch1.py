#!/usr/bin/env python3
"""Twin-compressed exact checker for SC_CH1_ANY_CE and variants."""

def check_twin_ch1(n_base, base_arcs, t1_in, t1_out, m1, t2_in, t2_out, m2):
    out = [0] * n_base
    inn = [0] * n_base
    undir = [0] * n_base
    for u, v in base_arcs:
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
        undir[u] |= (1 << v)
        undir[v] |= (1 << u)
    for u in range(n_base):
        assert (out[u] & inn[u]) == 0
    assert (t1_in & t1_out) == 0 and (t2_in & t2_out) == 0
    assert t1_in != 0 and t2_in != 0

    r2_base = [0] * n_base
    r2_reaches_t1 = [False] * n_base
    r2_reaches_t2 = [False] * n_base
    for u in range(n_base):
        r = (1 << u) | out[u]
        for v in range(n_base):
            if (out[u] >> v) & 1:
                r |= out[v]
                if (t1_in >> v) & 1: r2_reaches_t1[u] = True
                if (t2_in >> v) & 1: r2_reaches_t2[u] = True
        if (t1_in >> u) & 1:
            r2_reaches_t1[u] = True
            r |= t1_out
        if (t2_in >> u) & 1:
            r2_reaches_t2[u] = True
            r |= t2_out
        r2_base[u] = r

    r2_t1_base = t1_out
    for v in range(n_base):
        if (t1_out >> v) & 1:
            r2_t1_base |= out[v]
    r2_t1_reaches_t2 = bool(t1_out & t2_in)
    r2_t2_base = t2_out
    for v in range(n_base):
        if (t2_out >> v) & 1:
            r2_t2_base |= out[v]
    r2_t2_reaches_t1 = bool(t2_out & t1_in)

    all_base = (1 << n_base) - 1
    t1_undir = t1_in | t1_out
    t2_undir = t2_in | t2_out

    best_def = 10**9
    best_witness = None
    for qb in range(1 << n_base):
        ok = True
        for u in range(n_base):
            if ((qb >> u) & 1) and (out[u] & qb):
                ok = False; break
        if not ok: continue
        t1_can = (qb & t1_undir) == 0
        t2_can = (qb & t2_undir) == 0
        cov_b = 0; cov_t1 = False; cov_t2 = False
        for u in range(n_base):
            if (qb >> u) & 1:
                cov_b |= r2_base[u]
                if r2_reaches_t1[u]: cov_t1 = True
                if r2_reaches_t2[u]: cov_t2 = True
        cands1 = [0] + ([1, m1] if t1_can else [])
        cands2 = [0] + ([1, m2] if t2_can else [])
        for k1 in cands1:
            for k2 in cands2:
                cb = cov_b | (r2_t1_base if k1 > 0 else 0) | (r2_t2_base if k2 > 0 else 0)
                if cb != all_base: continue
                ct1 = cov_t1 or (k2 > 0 and r2_t2_reaches_t1)
                ct2 = cov_t2 or (k1 > 0 and r2_t1_reaches_t2)
                if not ct1 and k1 != m1: continue
                if not ct2 and k2 != m2: continue
                nodes = []
                for u in range(n_base):
                    if (qb >> u) & 1:
                        nodes.append((1, undir[u], m1 if ((t1_undir >> u) & 1) else 0, m2 if ((t2_undir >> u) & 1) else 0))
                if k1 > 0:
                    nodes.append((k1, t1_undir, 0, 0))
                if k2 > 0:
                    nodes.append((k2, t2_undir, 0, 0))
                m_nodes = len(nodes)
                vis = [False] * m_nodes
                max_def = -10**9
                for i in range(m_nodes):
                    if vis[i]: continue
                    comp = [i]; vis[i] = True; idx = 0
                    while idx < len(comp):
                        cur = comp[idx]; idx += 1
                        _, b_m, c1, c2 = nodes[cur]
                        for j in range(m_nodes):
                            if vis[j]: continue
                            _, jb_m, jc1, jc2 = nodes[j]
                            if (b_m & jb_m) or (c1 and jc1) or (c2 and jc2):
                                vis[j] = True; comp.append(j)
                    szA = sum(nodes[x][0] for x in comp)
                    b_mask = 0; has_t1 = 0; has_t2 = 0
                    for x in comp:
                        b_mask |= nodes[x][1]
                        has_t1 = max(has_t1, nodes[x][2])
                        has_t2 = max(has_t2, nodes[x][3])
                    szB = bin(b_mask).count("1") + has_t1 + has_t2
                    d = szA - szB
                    if d > max_def: max_def = d
                if max_def < best_def:
                    best_def = max_def
                    best_witness = ([u for u in range(n_base) if (qb >> u) & 1], k1, k2)
    return best_def, best_witness

for a_sz in [6]:
    x, y, z, br = 3 + a_sz, 4 + a_sz, 5 + a_sz, 6 + a_sz
    n_base = 7 + a_sz
    base_arcs = [(0,1),(1,2),(2,0)]
    for a in range(3, 3 + a_sz):
        base_arcs += [(0,a),(a,1),(a,2),(a,br)]
    base_arcs += [(x,y),(y,z),(z,x),(z,br),(br,0),(1,br),(2,br)]
    for m1, m2 in [(18, 9), (20, 10), (21, 10), (22, 10), (22, 11), (23, 11), (24, 11)]:
        bd, bw = check_twin_ch1(n_base, base_arcs, 1<<1, 1<<x, m1, 1<<2, 1<<x, m2)
        print(f"SC_Abr(a={a_sz},m1={m1},m2={m2}) n={n_base+m1+m2}: min_ch1_def={bd}, witness={bw}")
