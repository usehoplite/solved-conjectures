#!/usr/bin/env python3
"""
SQK Lane 218 — Independent Audit of Lane 211 + Full Closure of Odd-Order
Sink-Free General Delta^+ <= 6 Digraphs (Arbitrary Digons) + Shattering the
d=4 Wall at Even-Order Oriented Delta^+ <= 7 (delta^+ >= 5) + Sink-Core Analysis.

All enumerations and checks use 100% exact integer arithmetic.
"""

import random
import time


# =============================================================================
# Core Digraph & QK Utilities (General Finite Loopless Digraphs, Arbitrary Digons)
# =============================================================================

def out_adj_to_in_adj(n, out_adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for w in out_adj[u]:
            in_adj[w].add(u)
    return in_adj

def is_source_free(n, in_adj):
    return all(len(in_adj[u]) > 0 for u in range(n))

def is_valid_qk(n, out_adj, Q):
    Q = set(Q)
    for u in Q:
        if out_adj[u] & Q:
            return False
    r1 = set(Q)
    for u in Q:
        r1 |= out_adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= out_adj[u]
    return len(r2) == n

def compute_S_init_U(n, out_adj, in_adj, x):
    Np = {x} | out_adj[x]
    S = {s for s in range(n) if s not in Np and len(in_adj[s]) > 0 and in_adj[s].issubset(Np)}
    Ax = Np | S
    U = set()
    for s in S:
        U |= (out_adj[s] - Ax)
    return Np, S, Ax, U

def greedy_qk_source_free(sub_verts, out_adj):
    """Find a QK of size <= m/2 for a source-free induced subdigraph."""
    verts = list(sub_verts)
    m = len(verts)
    if m == 0:
        return set()
    idx = {v: i for i, v in enumerate(verts)}
    sub_out = [set() for _ in range(m)]
    for i, v in enumerate(verts):
        for w in out_adj[v]:
            if w in idx:
                sub_out[i].add(idx[w])
    best = None
    for trial in range(40):
        rem = set(range(m))
        def cl_qk(Vset):
            if not Vset:
                return set()
            order = list(Vset)
            if trial > 0:
                random.shuffle(order)
            v0 = max(order, key=lambda u: len(sub_out[u] & Vset)) if trial == 0 else order[0]
            V1 = Vset - {v0} - (sub_out[v0] & Vset)
            Q1 = cl_qk(V1)
            if any(v0 in sub_out[q] for q in Q1):
                return Q1
            return Q1 | {v0}
        Q = cl_qk(rem)
        if 2 * len(Q) <= m:
            return {verts[i] for i in Q}
        if best is None or len(Q) < len(best):
            best = Q
    if m <= 18:
        target = m // 2
        all_bits = (1 << m) - 1
        out_m = [0] * m
        in_m = [0] * m
        for i in range(m):
            for j in sub_out[i]:
                out_m[i] |= (1 << j)
                in_m[j] |= (1 << i)
        found = [None]
        def dfs(pos, q_mask, forbid_mask, sz):
            if found[0] is not None:
                return
            r1 = q_mask
            tmp = q_mask
            while tmp:
                lb = tmp & -tmp
                u = lb.bit_length() - 1
                r1 |= out_m[u]
                tmp ^= lb
            r2 = r1
            tmp = r1
            while tmp:
                lb = tmp & -tmp
                u = lb.bit_length() - 1
                r2 |= out_m[u]
                tmp ^= lb
            if r2 == all_bits:
                found[0] = q_mask
                return
            if sz == target or pos == m:
                return
            for u in range(pos, m):
                if not ((forbid_mask >> u) & 1):
                    dfs(u + 1, q_mask | (1 << u), forbid_mask | out_m[u] | in_m[u] | (1 << u), sz + 1)
                    if found[0] is not None:
                        return
        dfs(0, 0, 0, 0)
        if found[0] is not None:
            return {verts[i] for i in range(m) if (found[0] >> i) & 1}
    return {verts[i] for i in best}

def non_isolated_first_peeling(H_verts, out_adj, in_adj):
    cur = set(H_verts)
    S0 = {u for u in cur if len(in_adj[u] & cur) == 0}
    Q_peel = set()
    while True:
        non_iso = [u for u in cur if len(in_adj[u] & cur) == 0 and len(out_adj[u] & cur) >= 1]
        if not non_iso:
            break
        s = non_iso[0]
        Q_peel.add(s)
        cur = cur - {s} - (out_adj[s] & cur)
    I_all = {u for u in cur if len(in_adj[u] & cur) == 0}
    for u in I_all:
        assert len(out_adj[u] & cur) == 0
    R_verts = cur - I_all
    for u in R_verts:
        assert len(in_adj[u] & R_verts) >= 1
    return S0, Q_peel, I_all, R_verts

def random_dense_digon_digraph(n, max_out=6, digon_prob=0.40, sink_prob=0.12):
    out_adj = [set() for _ in range(n)]
    num_sinks = sum(1 for _ in range(n - 3) if random.random() < sink_prob)
    ns = n - num_sinks
    perm = list(range(ns))
    random.shuffle(perm)
    for i in range(ns):
        out_adj[perm[i]].add(perm[(i + 1) % ns])
    for z in range(ns, n):
        p = random.randrange(ns)
        if len(out_adj[p]) < max_out:
            out_adj[p].add(z)
        else:
            for p2 in range(ns):
                if len(out_adj[p2]) < max_out:
                    out_adj[p2].add(z)
                    break
    for u in range(ns):
        target_deg = random.randint(1, min(max_out, n - 1))
        tries = 0
        while len(out_adj[u]) < target_deg and tries < 25:
            tries += 1
            w = random.randrange(n)
            if w != u and w not in out_adj[u]:
                out_adj[u].add(w)
                if w < ns and random.random() < digon_prob and len(out_adj[w]) < max_out:
                    out_adj[w].add(u)
    in_adj = out_adj_to_in_adj(n, out_adj)
    for u in range(n):
        if not in_adj[u]:
            for p in range(ns):
                if p != u and len(out_adj[p]) < max_out:
                    out_adj[p].add(u)
                    in_adj[u].add(p)
                    break
    return out_adj, in_adj


# =============================================================================
# SUITE 1: Independent Audit of Lane 211 Thms 3.G & 3.H Foundations (Digons!)
# =============================================================================

def suite1_audit_digon_foundations():
    print("=== SUITE 1: Independent Audit of Digon-Safe Foundations (L211 Thms 3.G & 3.H) ===")
    random.seed(21801)

    # 1A. Exact 4-vertex Digon Catch: sloppy Q_i vs exact Q_i = {z in S_init(w_i) : N^-(z) <= L_i U C_i}
    out4 = [{1, 2}, {0, 3}, {1}, {2}]
    in4 = out_adj_to_in_adj(4, out4)
    assert is_source_free(4, in4)
    _, S_v, _, U_v = compute_S_init_U(4, out4, in4, 0)
    assert S_v == {3} and U_v == set()
    _, S_w1, _, _ = compute_S_init_U(4, out4, in4, 1)
    assert S_w1 == {2}
    L1_U_C1 = out4[1] & S_v
    Q1_sloppy = {z for z in S_w1 if (in4[z] & L1_U_C1)}
    Q1_exact = {z for z in S_w1 if in4[z].issubset(L1_U_C1)}
    assert Q1_sloppy == {2} and not (Q1_sloppy - {0}).issubset(U_v)
    assert Q1_exact == set() and (Q1_exact - {0}).issubset(U_v)
    print("  1A. 4v Digon Catch (v<->w1, s->w2): sloppy Q_1={w2} NOT <= U(v)={}; exact Q_1={} <= U(v) PASS")

    # 1B. Constructive & structural verification across 1,500 dense-digon general Delta^+<=6 digraphs
    thm3b_ok = 0
    thm11pp_ok = 0
    digon_graphs = 0
    v_digon_hits = 0
    s1_digon_hits = 0
    struct_stats = {
        "graphs": 0, "digon_graphs": 0, "qi_checks": 0, "pack_checks": 0,
        "s1_checks": 0, "cross_bucket_checks": 0
    }

    for _ in range(1500):
        n = random.randint(10, 18)
        out_adj, in_adj = random_dense_digon_digraph(n, max_out=6, digon_prob=0.40, sink_prob=0.12)
        if not is_source_free(n, in_adj):
            continue
        has_digon = any(u in out_adj[w] for u in range(n) for w in out_adj[u])
        if has_digon:
            digon_graphs += 1
        non_sinks = [u for u in range(n) if len(out_adj[u]) >= 1]
        v = random.choice(non_sinks)
        e = 1 if (n % 2 == 0) else 0
        d = len(out_adj[v])
        Np_v, S_v, A_v, U_v = compute_S_init_U(n, out_adj, in_adj, v)
        if any(v in out_adj[w] for w in out_adj[v]):
            v_digon_hits += 1

        # Constructive Theorem 3.B lift
        H2 = set(range(n)) - A_v - U_v
        _, Qp_2, _, R_2 = non_isolated_first_peeling(H2, out_adj, in_adj)
        Q_R2 = greedy_qk_source_free(R_2, out_adj)
        if 2 * len(Q_R2) <= len(R_2):
            Q_base = S_v | Qp_2 | Q_R2
            if any(v in out_adj[q] for q in Q_base):
                assert is_valid_qk(n, out_adj, Q_base)
                assert 2 * len(Q_base) <= n - d - 1 + len(S_v) - len(U_v)
            else:
                S_cov = {next(iter(in_adj[u] & S_v)) for u in U_v}
                assert len(S_cov) <= len(U_v)
                Qa = {v} | S_cov | Qp_2 | Q_R2
                Qb = {v} | S_v | Qp_2 | Q_R2
                assert is_valid_qk(n, out_adj, Qa) and is_valid_qk(n, out_adj, Qb)
                assert 2 * min(len(Qa), len(Qb)) <= n + 1 - d <= n
            thm3b_ok += 1

        struct_stats["graphs"] += 1
        if has_digon:
            struct_stats["digon_graphs"] += 1
        W = sorted(out_adj[v])
        L = [set() for _ in range(d)]
        C = [set() for _ in range(d)]
        M2 = set()
        for s in S_v:
            ps = [i for i, w in enumerate(W) if w in in_adj[s]]
            if len(ps) == 1:
                L[ps[0]].add(s)
            else:
                M2.add(s)
                for i in ps:
                    C[i].add(s)
        ls = [len(L[i]) for i in range(d)]
        cs = [len(C[i]) for i in range(d)]
        m2 = len(M2)

        Q_sets = []
        for i, wi in enumerate(W):
            _, S_wi, _, U_wi = compute_S_init_U(n, out_adj, in_adj, wi)
            LC_i = L[i] | C[i]
            r_i = len(out_adj[wi] - LC_i)
            Q_i = {z for z in S_wi if in_adj[z].issubset(LC_i)}
            assert (Q_i - {v}).issubset(U_v)
            assert len(S_wi - Q_i) <= 6 * r_i
            if v in Q_i:
                assert v not in out_adj[wi]
                assert len(U_wi) >= d - 1 - len(out_adj[wi] & out_adj[v])
            Q_sets.append(Q_i & U_v)
            struct_stats["qi_checks"] += 1

        for mask in range(1, 1 << d):
            I = [i for i in range(d) if (mask >> i) & 1]
            Ic = [i for i in range(d) if not ((mask >> i) & 1)]
            union_Q = set()
            sum_q = 0
            for i in I:
                union_Q |= Q_sets[i]
                sum_q += len(Q_sets[i])
            sc = sum(cs[i] for i in I)
            mc = max(cs[i] for i in I)
            sc_c = sum(cs[i] for i in Ic)
            mc_c = max(cs[i] for i in Ic) if Ic else 0
            t_min = max(mc, m2 - min(sc_c // 2, sc_c - mc_c))
            assert sum_q - len(union_Q) <= 6 * max(0, sc - t_min)
            struct_stats["pack_checks"] += 1

        s1_cands = [s for s in S_v if len(out_adj[s]) + e >= 1]
        if s1_cands:
            s1 = random.choice(s1_cands)
            k = len(out_adj[s1])
            c_sv = 1 if (v in out_adj[s1]) else 0
            _, S_s1, A_s1, U_s1 = compute_S_init_U(n, out_adj, in_adj, s1)
            S_both = S_v & S_s1
            S_prime = S_v - A_s1
            assert S_v == ({s1} | S_both | S_prime)
            U_new = set()
            for sp in S_prime:
                U_new |= (out_adj[sp] - A_v - A_s1)
            B2 = A_v | A_s1 | U_new
            H_b2 = set(range(n)) - B2
            if any(w in out_adj[s1] for w in in_adj[s1]):
                s1_digon_hits += 1

            # Constructive B2-Peeling Lift
            S0_b, Qp_b, Iall_b, R_b = non_isolated_first_peeling(H_b2, out_adj, in_adj)
            S_cov_H = {y for y in S0_b if (in_adj[y] & (out_adj[s1] | U_new))}
            I_bad = Iall_b & (S0_b - S_cov_H)
            assert I_bad.issubset(U_s1 & H_b2)
            Q_Rb = greedy_qk_source_free(R_b, out_adj)
            if 2 * len(Q_Rb) <= len(R_b):
                Q_H = Qp_b | I_bad | Q_Rb
                Q_base_1 = {s1} | S_prime | Q_H
                dfree = len(Np_v - A_s1)
                if any(v in out_adj[q] for q in Q_base_1):
                    assert is_valid_qk(n, out_adj, Q_base_1)
                    rhs = (n + len(S_v) - len(S_both) - k - (len(S_s1) - len(U_s1))
                           - dfree - len(U_new) - len(U_s1 & B2))
                    assert 2 * len(Q_base_1) <= rhs
                else:
                    Scov_p = {next(iter(in_adj[u] & S_prime)) for u in U_new}
                    assert len(Scov_p) <= len(U_new)
                    Q2a = {v, s1} | Scov_p | Q_H
                    Q2b = {v, s1} | S_prime | Q_H
                    assert is_valid_qk(n, out_adj, Q2a) and is_valid_qk(n, out_adj, Q2b)
                    rhs2 = n + 3 - k - (len(S_s1) - len(U_s1)) - dfree - len(U_s1 & B2)
                    assert 2 * min(len(Q2a), len(Q2b)) <= rhs2
                thm11pp_ok += 1

            W_hit = [i for i, w in enumerate(W) if w in out_adj[s1]]
            W_in = [i for i, w in enumerate(W) if w in S_s1]
            W_not_hit = [i for i in range(d) if i not in W_hit]
            h = len(W_hit)
            if c_sv == 0:
                assert len(W_in) == 0
            sl_hit = sum(ls[i] for i in W_hit)
            forced_m2 = max(0, m2 - sum(cs[i] for i in W_not_hit))
            if s1 in M2:
                b_lo = sl_hit + max(0, forced_m2 - 1)
                b_hi_s = sl_hit + min(m2, sum(cs[i] for i in W_hit) // 2)
            else:
                p_b = next(i for i in range(d) if s1 in L[i])
                b_lo = sl_hit + forced_m2 - (1 if p_b in W_hit else 0)
                b_hi_s = sl_hit + min(m2, sum(cs[i] for i in W_hit) // 2) - (1 if p_b in W_hit else 0)
            assert b_lo <= len(S_both) <= b_hi_s
            for j in W_in:
                assert ((L[j] | C[j]) - {s1}).issubset(U_s1 & B2)
            wout_union = set()
            for i in W_not_hit:
                wout_union |= Q_sets[i]
            assert len(U_new) >= len(wout_union) - (k - h - c_sv)
            assert len(U_new) >= len(U_v) - (k - h - c_sv) - 6 * len(S_both)
            struct_stats["s1_checks"] += 1

            if len(S_v) >= 2:
                s2 = next(x for x in S_v if x != s1)
                k2 = len(out_adj[s2])
                c_sv2 = 1 if (v in out_adj[s2]) else 0
                _, S_s2, A_s2, _ = compute_S_init_U(n, out_adj, in_adj, s2)
                S_both2 = S_v & S_s2
                S_prime2 = S_v - A_s2
                U_new2 = set()
                for sp in S_prime2:
                    U_new2 |= (out_adj[sp] - A_v - A_s2)
                W_hit2 = [i for i, w in enumerate(W) if w in out_adj[s2]]
                inter_hit = [i for i in W_hit if i in W_hit2]
                both_inter_hi = sum(ls[i] for i in inter_hit) + min(m2, sum(cs[i] for i in inter_hit) // 2)
                assert len(S_both & S_both2) <= both_inter_hi
                rhs_cb = (k - h - c_sv + len(U_new)) + (k2 - len(W_hit2) - c_sv2 + len(U_new2)) + 6 * both_inter_hi
                assert len(U_v) <= rhs_cb
                struct_stats["cross_bucket_checks"] += 1

    print(f"  1B. Constructive Lifts (dense digons): Thm 3.B={thm3b_ok}, Thm 1.1++={thm11pp_ok} (0 failures)")
    print(f"      Digon graphs={digon_graphs}, v<->N+(v) hits={v_digon_hits}, s1<->N-(s1) hits={s1_digon_hits}")
    print(f"  1C. Structural Digon Audit (0 failures): {struct_stats}")
    assert thm3b_ok >= 1000 and thm11pp_ok >= 500 and digon_graphs >= 1000
    print("SUITE 1: PASS\n")


# =============================================================================
# Exact Integer Tuple Enumerator (Shared Engine for Suites 2, 3, 4, 5)
# =============================================================================

def super_u_lb_exact(lc, d_v, d_min, e, g_table, delta):
    S_min_11pp = min(k + 1 + e + g_table[k] for k in range(d_min, delta + 1))
    S_min_v = d_v + 1 + e + g_table[d_v]
    best = None
    for r in range(0, delta - lc + 1):
        dw = lc + r
        if dw < d_min or dw not in g_table:
            continue
        gdw = g_table[dw]
        val_no_v = max(gdw, S_min_11pp) - delta * r
        a_max = min(r, d_v - 1)
        val_with_v = max(gdw + (d_v - 1 - a_max), S_min_v, S_min_11pp) - 1 - delta * r
        val = max(0, min(val_no_v, val_with_v))
        if best is None or val < best:
            best = val
    return 0 if best is None else best

def run_exact_enum(d_v, d_min, e, delta, g_table, is_general=False,
                   use_bucket=True, use_cross_bucket=False, use_adaptive_cb=False,
                   collect_survivors=False):
    t0 = time.time()
    q_lb = [super_u_lb_exact(lc, d_v, d_min, e, g_table, delta) for lc in range(delta + 1)]
    g_dv = g_table[d_v]
    min_base_k = min(k + 1 + e + g_table[k] for k in range(d_min, delta + 1))
    S_min_cfg = max(g_dv, min_base_k)

    full_mask = (1 << d_v) - 1
    masks_by_pop = [[] for _ in range(d_v + 1)]
    submasks = [[] for _ in range(1 << d_v)]
    bits_of = [[] for _ in range(1 << d_v)]
    for m in range(1 << d_v):
        b = [i for i in range(d_v) if (m >> i) & 1]
        bits_of[m] = b
        masks_by_pop[len(b)].append(m)
    for m in range(1 << d_v):
        s = m
        subs = []
        while s:
            subs.append(s)
            s = (s - 1) & m
        subs.append(0)
        submasks[m] = subs

    pairs = [(l, c) for l in range(delta, -1, -1) for c in range(delta - l, -1, -1)]
    k_list = [(k, k + 1 + e + g_table[k]) for k in range(d_min, delta + 1)]

    total_configs = 0
    nsurv = 0
    survivors = []
    g_next = None

    def gen_tuples(idx, start_p, cur_ls, cur_cs, sum_l, sum_c, max_c):
        nonlocal total_configs, nsurv, g_next
        if idx == d_v:
            m2_lo = max_c
            m2_hi = sum_c // 2
            if m2_lo > m2_hi:
                return
            qs = [q_lb[cur_ls[i] + cur_cs[i]] for i in range(d_v)]
            pos_mask = 0
            for i in range(d_v):
                if qs[i] > 0:
                    pos_mask |= (1 << i)
            sum_l_m = sum_c_m = max_c_m = sum_q_m = None

            for m2 in range(m2_lo, m2_hi + 1):
                S = sum_l + m2
                if S < S_min_cfg:
                    continue
                total_configs += 1
                if sum_l_m is None:
                    sum_l_m = [0] * (1 << d_v)
                    sum_c_m = [0] * (1 << d_v)
                    max_c_m = [0] * (1 << d_v)
                    sum_q_m = [0] * (1 << d_v)
                    for m in range(1, 1 << d_v):
                        lb = m & -m
                        i = lb.bit_length() - 1
                        prev = m ^ lb
                        sum_l_m[m] = sum_l_m[prev] + cur_ls[i]
                        sum_c_m[m] = sum_c_m[prev] + cur_cs[i]
                        sum_q_m[m] = sum_q_m[prev] + qs[i]
                        ci = cur_cs[i]
                        mp = max_c_m[prev]
                        max_c_m[m] = ci if ci > mp else mp

                pack_val = {0: 0}
                U_lb = 0
                if pos_mask:
                    for s in submasks[pos_mask]:
                        if s == 0: continue
                        sc = sum_c_m[s]
                        mc = max_c_m[s]
                        comp = full_mask ^ s
                        sc_c = sum_c_m[comp]
                        mc_c = max_c_m[comp]
                        m0_max = min(sc_c >> 1, sc_c - mc_c)
                        t_min = max(mc, m2 - m0_max)
                        ov = sc - t_min
                        if ov < 0: ov = 0
                        v = sum_q_m[s] - delta * ov
                        if v < 0: v = 0
                        pack_val[s] = v
                        if v > U_lb: U_lb = v

                if S < U_lb + g_dv:
                    continue
                U_hi = S - g_dv

                best_pack = {}
                if pos_mask:
                    for m in submasks[pos_mask]:
                        bp = 0
                        for s in submasks[m]:
                            v = pack_val[s]
                            if v > bp: bp = v
                        best_pack[m] = bp
                else:
                    best_pack[0] = 0

                if use_bucket:
                    buckets = []
                    seen_lc = set()
                    for p in range(d_v - 1, -1, -1):
                        if cur_ls[p] > 0:
                            key = (cur_ls[p], cur_cs[p])
                            if key not in seen_lc:
                                seen_lc.add(key)
                                buckets.append(p)
                    if m2 > 0:
                        buckets.append(-1)
                else:
                    buckets = [-2]

                cfg_U_hi = U_hi
                cfg_alive = True

                for bucket in buckets:
                    best_U_bucket = -1
                    for k, base_k in k_list:
                        if S < base_k: continue
                        rem_k = S - base_k
                        for c_sv in (0, 1):
                            if is_general:
                                h_max = min(d_v, k - c_sv)
                            else:
                                h_max = min((d_v - 2 if bucket == -1 else d_v - 1), k - c_sv)
                            if h_max < 0: continue
                            for h in range(0, h_max + 1):
                                for h_mask in masks_by_pop[h]:
                                    if not is_general and bucket >= 0 and ((h_mask >> bucket) & 1): continue
                                    comp_mask = full_mask ^ h_mask
                                    sl_hit = sum_l_m[h_mask]
                                    sc_not_hit = sum_c_m[comp_mask]
                                    forced_m2 = m2 - sc_not_hit
                                    if forced_m2 < 0: forced_m2 = 0
                                    b_lo = sl_hit + forced_m2
                                    if is_general:
                                        if bucket == -2:
                                            if b_lo > 0: b_lo -= 1
                                        elif bucket >= 0 and ((h_mask >> bucket) & 1):
                                            b_lo -= 1
                                        elif bucket == -1 and forced_m2 > 0:
                                            b_lo -= 1
                                    if b_lo > rem_k: continue
                                    u_new_wout = best_pack[comp_mask & pos_mask] - (k - h - c_sv)
                                    if u_new_wout < 0: u_new_wout = 0
                                    if b_lo + u_new_wout > rem_k: continue

                                    sc_hit = sum_c - sc_not_hit
                                    b_hi_s = sl_hit + min(m2, sc_hit >> 1)
                                    if bucket >= 0 and ((h_mask >> bucket) & 1):
                                        b_hi_s -= 1

                                    win_masks = (0,) if c_sv == 0 else submasks[comp_mask]
                                    for win_mask in win_masks:
                                        if win_mask == 0:
                                            r = 0
                                            ub2_lo = 0
                                        else:
                                            r = len(bits_of[win_mask])
                                            ub2_lo = sum_l_m[win_mask] + max_c_m[win_mask]
                                            if bucket == -2:
                                                ub2_lo -= 1
                                            elif bucket >= 0 and ((win_mask >> bucket) & 1):
                                                ub2_lo -= 1
                                            elif bucket == -1 and max_c_m[win_mask] > 0:
                                                ub2_lo -= 1
                                            if ub2_lo < 0: ub2_lo = 0
                                        dfree = (1 - c_sv) + (d_v - h - r)
                                        rem = rem_k - dfree - ub2_lo
                                        if b_lo + u_new_wout > rem: continue
                                        b_hi = b_hi_s
                                        b_cap = S - 1 - ub2_lo
                                        if b_cap < b_hi: b_hi = b_cap
                                        b_rem = rem - u_new_wout
                                        if b_rem < b_hi: b_hi = b_rem
                                        if b_hi < b_lo: continue
                                        U_all = rem + (k - h - c_sv) + (delta - 1) * b_hi
                                        if U_all < U_lb: continue
                                        u_cap = cfg_U_hi if cfg_U_hi < U_all else U_all
                                        if u_cap > best_U_bucket:
                                            best_U_bucket = u_cap
                    if best_U_bucket < U_lb:
                        cfg_alive = False
                        break
                    if best_U_bucket < cfg_U_hi:
                        cfg_U_hi = best_U_bucket

                if cfg_alive and (use_cross_bucket or use_adaptive_cb):
                    all_b = [p for p in range(d_v) if cur_ls[p] > 0]
                    if m2 > 0: all_b.append(-1)
                    if len(all_b) >= 2:
                        b_states = {}
                        for bucket in all_b:
                            hm_map = {}
                            for k, base_k in k_list:
                                if S < base_k: continue
                                rem_k = S - base_k
                                for c_sv in (0, 1):
                                    h_max = min(d_v if is_general else (d_v - 2 if bucket == -1 else d_v - 1), k - c_sv)
                                    for h in range(0, h_max + 1):
                                        for h_mask in masks_by_pop[h]:
                                            if not is_general and bucket >= 0 and ((h_mask >> bucket) & 1): continue
                                            comp_mask = full_mask ^ h_mask
                                            sl_hit = sum_l_m[h_mask]
                                            sc_not_hit = sum_c_m[comp_mask]
                                            forced_m2 = max(0, m2 - sc_not_hit)
                                            b_lo = sl_hit + forced_m2
                                            if is_general:
                                                if bucket >= 0 and ((h_mask >> bucket) & 1): b_lo -= 1
                                                elif bucket == -1 and forced_m2 > 0: b_lo -= 1
                                            if b_lo > rem_k: continue
                                            u_new_wout = max(0, best_pack[comp_mask & pos_mask] - (k - h - c_sv))
                                            if b_lo + u_new_wout > rem_k: continue
                                            sc_hit = sum_c - sc_not_hit
                                            b_hi_s = sl_hit + min(m2, sc_hit >> 1)
                                            if bucket >= 0 and ((h_mask >> bucket) & 1): b_hi_s -= 1
                                            win_masks = (0,) if c_sv == 0 else submasks[comp_mask]
                                            for win_mask in win_masks:
                                                r = 0 if win_mask == 0 else len(bits_of[win_mask])
                                                if r == 0:
                                                    ub2_lo = 0
                                                else:
                                                    ub2_lo = sum_l_m[win_mask] + max_c_m[win_mask]
                                                    if bucket >= 0 and ((win_mask >> bucket) & 1): ub2_lo -= 1
                                                    elif bucket == -1 and max_c_m[win_mask] > 0: ub2_lo -= 1
                                                    if ub2_lo < 0: ub2_lo = 0
                                                dfree = (1 - c_sv) + (d_v - h - r)
                                                rem = rem_k - dfree - ub2_lo
                                                if b_lo + u_new_wout > rem: continue
                                                b_hi = min(b_hi_s, S - 1 - ub2_lo, rem - u_new_wout)
                                                if b_hi < b_lo: continue
                                                U_all = rem + (k - h - c_sv) + (delta - 1) * b_hi
                                                if U_all < U_lb: continue
                                                nb = (k - h - c_sv) + (rem - b_lo)
                                                us = min(cfg_U_hi, U_all)
                                                if h_mask not in hm_map:
                                                    hm_map[h_mask] = (nb, us)
                                                else:
                                                    onb, ous = hm_map[h_mask]
                                                    hm_map[h_mask] = (max(onb, nb), max(ous, us))
                            b_states[bucket] = list(hm_map.items())
                        if use_adaptive_cb:
                            for b1 in all_b:
                                best_b1 = -1
                                for hm1, (nb1, us1) in b_states[b1]:
                                    cap_hm1 = us1
                                    for b2 in all_b:
                                        if b2 == b1: continue
                                        best_b2 = -1
                                        for hm2, (nb2, us2) in b_states[b2]:
                                            inter = hm1 & hm2
                                            both_hi = sum_l_m[inter] + min(m2, sum_c_m[inter] >> 1)
                                            val = min(us1, us2, nb1 + nb2 + delta * both_hi)
                                            if val > best_b2: best_b2 = val
                                        if best_b2 < cap_hm1: cap_hm1 = best_b2
                                    if cap_hm1 > best_b1: best_b1 = cap_hm1
                                if best_b1 < cfg_U_hi:
                                    cfg_U_hi = best_b1
                        else:
                            for bi in range(len(all_b)):
                                for bj in range(bi + 1, len(all_b)):
                                    best_pair = -1
                                    for hm1, (nb1, us1) in b_states[all_b[bi]]:
                                        for hm2, (nb2, us2) in b_states[all_b[bj]]:
                                            inter = hm1 & hm2
                                            both_hi = sum_l_m[inter] + min(m2, sum_c_m[inter] >> 1)
                                            val = min(us1, us2, nb1 + nb2 + delta * both_hi)
                                            if val > best_pair: best_pair = val
                                    if best_pair < cfg_U_hi:
                                        cfg_U_hi = best_pair
                        if cfg_U_hi < U_lb:
                            cfg_alive = False

                if cfg_alive:
                    nsurv += 1
                    g_val = S - cfg_U_hi
                    if g_next is None or g_val < g_next:
                        g_next = g_val
                    if collect_survivors:
                        survivors.append((S, tuple(cur_ls), m2, tuple(cur_cs), U_lb, cfg_U_hi, g_val))
            return

        for p_idx in range(start_p, len(pairs)):
            l, c = pairs[p_idx]
            cur_ls.append(l)
            cur_cs.append(c)
            gen_tuples(idx + 1, p_idx, cur_ls, cur_cs, sum_l + l, sum_c + c, c if c > max_c else max_c)
            cur_ls.pop()
            cur_cs.pop()

    gen_tuples(0, 0, [], [], 0, 0, 0)
    return total_configs, nsurv, g_next, survivors, time.time() - t0


# =============================================================================
# SUITE 2: Independent Audit of Lane 211 Thm 3.G (Even-n General Delta^+ <= 6)
# =============================================================================

def suite2_audit_thm_3G():
    print("=== SUITE 2: Independent Audit of Lane 211 Theorem 3.G (Even-Order General Delta^+ <= 6) ===")
    expected = {1: 0, 2: 13, 3: 457, 4: 10908, 5: 146956, 6: 1360917}
    for d in range(1, 7):
        g_tbl = {k: k + 3 for k in range(d, 7)}
        tot, ns, _, _, dt = run_exact_enum(d, d, e=1, delta=6, g_table=g_tbl,
                                           is_general=True, use_bucket=False, use_cross_bucket=False)
        assert tot == expected[d] and ns == 0, f"Mismatch at d={d}: tot={tot}, ns={ns}"
        print(f"  d={d} (delta^+>={d}): {tot:,} configs -> {ns} survivors ({dt:.2f}s) PASS")
    print("  VERDICT: Lane 211 Theorem 3.G 100% CONFIRMED (0 even-order general Delta^+<=6 minimal CEs).")
    print("SUITE 2: PASS\n")


# =============================================================================
# SUITE 3: TARGET 2 BREAKTHROUGH — Full Odd-Order Sink-Free General Delta^+ <= 6
# =============================================================================

def suite3_odd_sf_general_d6_full():
    print("=== SUITE 3: TARGET 2 BREAKTHROUGH — Full Closure of Odd-Order Sink-Free General Delta^+ <= 6 (d=1..6) ===")
    for d in range(1, 7):
        g_tbl = {k: k + 2 for k in range(d, 7)}
        step = 0
        while True:
            step += 1
            tot, ns, gn, _, dt = run_exact_enum(
                d, d, e=0, delta=6, g_table=g_tbl,
                is_general=True, use_bucket=True, use_cross_bucket=True
            )
            print(f"  d={d} step {step} (g[{d}]={g_tbl[d]}): {tot:,} configs -> {ns} survivors, g_next={gn} ({dt:.2f}s)")
            if ns == 0:
                break
            assert gn is not None and gn > g_tbl[d], f"Stalled at d={d}!"
            g_tbl[d] = gn
    print("  CONCLUSION (Theorem 2.G): 0 odd-order sink-free general Delta^+<=6 minimal CEs can exist!")
    print("  COMBINED (Thm 3.G + Thm 2.G): Every order-minimal GENERAL Delta^+<=6 CE (arbitrary digons!)")
    print("  MUST have ODD order AND at least one SINK (delta^+(D) = 0).")
    print("SUITE 3: PASS\n")


# =============================================================================
# SUITE 4: Audit of Lane 211 Thm 2.1 + Target 3A Sink-Core & Strong-P Analysis
# =============================================================================

def suite4_sinks_audit_and_target3A():
    print("=== SUITE 4: Audit of Lane 211 Theorem 2.1 + Target 3A Sink-Core & Strong-P Analysis ===")

    # 4A. Explicit 9-vertex oriented Delta^+=3 witness refuting naive U(v)=empty on odd order
    out9 = [{1}, {2, 3, 4}, set(), set(), set(), {6, 0}, {7}, {8}, {5}]
    in9 = out_adj_to_in_adj(9, out9)
    assert is_source_free(9, in9)
    assert all(not (u in out9[w]) for u in range(9) for w in out9[u])
    assert max(len(out9[u]) for u in range(9)) == 3
    _, S0, _, U0 = compute_S_init_U(9, out9, in9, 0)
    assert S0 == {2, 3, 4} and U0 == set()
    Q_R9 = {5, 7}
    assert is_valid_qk(9, out9, Q_R9 | S0)
    assert (Q_R9 & in9[0]) == {5} and 2 * len(Q_R9 | S0) == 10 > 9
    print("  4A. 9v oriented Delta^+=3 witness refuting naive U(v)=empty on odd n: 2|Q_R U S_init(0)|=10>9 PASS")

    # 4B. 65-vertex odd-n oriented Delta^+=6 family (13v 2-regular K_{2,2}-free core + 4 private sinks/v)
    g13 = [7, 5, 9, 6, 0, 2, 1, 10, 12, 11, 3, 8, 4]
    n65 = 65
    out65 = [set() for _ in range(n65)]
    for i in range(13):
        out65[i].add((i + 1) % 13)
        out65[i].add(g13[i])
        for j in range(4):
            out65[i].add(13 + 4 * i + j)
    in65 = out_adj_to_in_adj(n65, out65)
    assert is_source_free(n65, in65)
    assert all(not (u in out65[w]) for u in range(n65) for w in out65[u])
    assert max(len(out65[u]) for u in range(n65)) == 6
    Z65 = set(range(13, 65))
    for v in range(13):
        _, Sv, _, Uv = compute_S_init_U(n65, out65, in65, v)
        assert Sv.issubset(Z65) and Uv == set() and len(Sv) - len(Uv) == 8 == len(out65[v]) + 2
    core_out = [out65[i] & set(range(13)) for i in range(13)]
    best_Q65 = None
    for mask in range(1, 1 << 13):
        qh = [i for i in range(13) if (mask >> i) & 1]
        if not is_valid_qk(13, core_out, qh):
            continue
        cov1 = set(qh)
        for u in qh:
            cov1 |= core_out[u]
        uncov = set(range(13)) - cov1
        q65 = set(qh)
        for u in uncov:
            for j in range(4):
                q65.add(13 + 4 * u + j)
        if best_Q65 is None or len(q65) < len(best_Q65):
            best_Q65 = q65
    Q65 = best_Q65
    assert is_valid_qk(n65, out65, Q65) and 2 * len(Q65) <= 65
    print(f"  4B. 65v family (13v 2-reg K22-free core+4 sinks/v): Thm 3.B holds & S_init<=Z everywhere, AND explicit QK |Q|={len(Q65)}<=32 PASS")

    # 4C. Re-verify Lane 211 Thm 2.1(iii) (oriented single-non-sink-s1 d_min=1..6 -> 0)
    for d in range(1, 7):
        g_tbl = {k: k + 2 for k in range(d, 7)}
        while True:
            _, ns, gn, _, _ = run_exact_enum(d, d, e=0, delta=6, g_table=g_tbl,
                                             is_general=False, use_bucket=False, use_cross_bucket=False)
            if ns == 0:
                break
            assert gn is not None and gn > g_tbl[d]
            g_tbl[d] = gn
    print("  4C. Thm 2.1(iii) oriented single-non-sink-s1 d_min=1..6 -> 0 (forces all-sink S_init & |Z|>=3) PASS")

    # 4D. General-digon single-non-sink-s1 d_min=1..4 -> 0
    for d in range(1, 5):
        g_tbl = {k: k + 2 for k in range(d, 7)}
        while True:
            _, ns, gn, _, _ = run_exact_enum(d, d, e=0, delta=6, g_table=g_tbl,
                                             is_general=True, use_bucket=False, use_cross_bucket=False)
            if ns == 0:
                break
            assert gn is not None and gn > g_tbl[d]
            g_tbl[d] = gn
    print("  4D. General-digon single-non-sink-s1 d_min=1..4 -> 0 (non-sink d_min>=5 if no all-sink S_init) PASS")
    print("SUITE 4: PASS\n")


# =============================================================================
# SUITE 5: Audit of Lane 211 Thm 3.1 + TARGET 3B BREAKTHROUGH (Delta^+<=7 => delta^+>=5!)
# =============================================================================

def suite5_even_oriented_d7_breakthrough():
    print("=== SUITE 5: Audit of L211 Thm 3.1 + TARGET 3B BREAKTHROUGH (Even-Order Oriented Delta^+ <= 7 => delta^+ >= 5!) ===")
    for d in (1, 2, 3):
        g_tbl = {k: k + 3 for k in range(d, 8)}
        step = 0
        while True:
            step += 1
            tot, ns, gn, _, dt = run_exact_enum(d, d, e=1, delta=7, g_table=g_tbl,
                                                is_general=False, use_bucket=True, use_cross_bucket=False)
            print(f"  d={d} step {step} (g[{d}]={g_tbl[d]}): {tot:,} configs -> {ns} survivors, g_next={gn} ({dt:.2f}s)")
            if ns == 0:
                break
            assert gn is not None and gn > g_tbl[d]
            g_tbl[d] = gn

    g_tbl = {4: 7, 5: 8, 6: 9, 7: 10}
    tot4_1, ns4_1, g4_1, _, dt4_1 = run_exact_enum(4, 4, e=1, delta=7, g_table=g_tbl, is_general=False, use_bucket=True)
    print(f"  d_v=4 step 1 (g={g_tbl}): {tot4_1:,} -> {ns4_1} surv, g4_next={g4_1} ({dt4_1:.2f}s)")
    assert g4_1 == 14
    g_tbl[4] = g4_1

    tot4_2, ns4_2, g4_2, _, dt4_2 = run_exact_enum(4, 4, e=1, delta=7, g_table=g_tbl, is_general=False, use_bucket=True)
    print(f"  d_v=4 step 2 (g={g_tbl}): {tot4_2:,} -> {ns4_2} surv, g4_next={g4_2} ({dt4_2:.2f}s)")
    assert ns4_2 == 3 and g4_2 == 15
    g_tbl[4] = g4_2

    tot5, ns5, g5_new, _, dt5 = run_exact_enum(5, 4, e=1, delta=7, g_table=g_tbl,
                                               is_general=False, use_bucket=True, use_adaptive_cb=True)
    print(f"  d_v=5 under d_min=4, g[4]=15 (Adaptive Cross-Bucket): {tot5:,} -> {ns5} surv, NEW g(5)={g5_new} ({dt5:.2f}s)")
    assert g5_new == 10
    g_tbl[5] = g5_new

    tot4_3, ns4_3, _, _, dt4_3 = run_exact_enum(4, 4, e=1, delta=7, g_table=g_tbl, is_general=False, use_bucket=True)
    print(f"  d_v=4 FINAL (g={g_tbl}): {tot4_3:,} configs -> {ns4_3} survivors ({dt4_3:.2f}s) PASS")
    assert ns4_3 == 0
    print("  CONCLUSION (Theorem 3.2): UNCONDITIONAL delta^+(D) >= 5 for ALL even-order oriented Delta^+ <= 7 minimal CEs!")
    print("SUITE 5: PASS\n")


if __name__ == "__main__":
    t_all = time.time()
    suite1_audit_digon_foundations()
    suite2_audit_thm_3G()
    suite3_odd_sf_general_d6_full()
    suite4_sinks_audit_and_target3A()
    suite5_even_oriented_d7_breakthrough()
    print(f"ALL 5/5 VERIFICATION SUITES PASSED (EXIT 0) in {time.time() - t_all:.2f}s.")
