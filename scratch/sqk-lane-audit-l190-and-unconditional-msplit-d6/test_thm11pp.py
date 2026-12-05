import random

def s_init(n, out_adj, in_adj, u):
    Np = out_adj[u] | {u}
    return {x for x in range(n) if x not in Np and in_adj[x] <= Np and len(in_adj[x]) > 0}

def u_set(n, out_adj, in_adj, u):
    Np = out_adj[u] | {u}
    S = s_init(n, out_adj, in_adj, u)
    U = set()
    for s in S:
        U |= out_adj[s]
    return U - Np

def is_qk(n, out_adj, Q):
    for u in Q:
        if out_adj[u] & Q:
            return False, f"not independent: {u} -> {out_adj[u] & Q}"
    cov = set(Q)
    n1 = set()
    for u in Q:
        n1 |= out_adj[u]
    cov |= n1
    for u in n1:
        cov |= out_adj[u]
    if len(cov) != n:
        return False, f"uncovered: {set(range(n)) - cov}"
    return True, "ok"

def find_small_qk(n, out_adj, in_adj, verts):
    V = set(verts)
    if not V:
        return set()
    V_list = list(V)
    sub_out = {u: out_adj[u] & V for u in V}
    sub_in = {u: in_adj[u] & V for u in V}
    for u in V:
        assert len(sub_in[u]) > 0, f"not source-free at {u}"
    limit = len(V) // 2
    for trial in range(200):
        order = V_list[:]
        if trial > 0:
            random.shuffle(order)
        else:
            order.sort(key=lambda x: -len(sub_out[x]))
        def cl_qk(S_set):
            if not S_set:
                return set()
            u = next(x for x in order if x in S_set)
            nxt = S_set - {u} - (sub_out[u] & S_set)
            Q_sub = cl_qk(nxt)
            if any(u in sub_out[q] for q in Q_sub):
                return Q_sub
            else:
                return Q_sub | {u}
        Q = cl_qk(V)
        if len(Q) <= limit:
            cov = set(Q)
            n1 = set()
            for u in Q:
                n1 |= sub_out[u]
            cov |= n1
            for u in n1:
                cov |= sub_out[u]
            if cov == V and all(not (sub_out[u] & Q) for u in Q):
                return Q
    return None

def test_thm_11pp(n, out_adj, in_adj, v, s1, require_3b=True):
    e = 1 if n % 2 == 0 else 0
    Np_v = out_adj[v] | {v}
    Sv = s_init(n, out_adj, in_adj, v)
    assert s1 in Sv
    Np_s1 = out_adj[s1] | {s1}
    Ss1 = s_init(n, out_adj, in_adj, s1)
    Us1 = u_set(n, out_adj, in_adj, s1)
    if require_3b and len(Ss1) - len(Us1) < len(out_adj[s1]) + 2 + e:
        return "skip_3B_s1", 0
    if len(out_adj[s1]) + e < 1:
        return "skip_odd_sink_s1", 0
    if v in Ss1:
        return "v_in_Ss1", 0
    Av = Np_v | Sv
    As1 = Np_s1 | Ss1
    R2 = set(range(n)) - (Av | As1)
    F = out_adj[v] - As1
    T = Ss1 - Np_v
    M_split = {
        x for x in R2
        if in_adj[x] <= (F | T) and (in_adj[x] & F) and (in_adj[x] & T)
    }

    S_prime = Sv - Ss1
    assert s1 in S_prime
    Nplus_Sp = set()
    for s in S_prime:
        Nplus_Sp |= out_adj[s]
    U_new = Nplus_Sp - (Av | As1)
    B2 = Av | As1 | U_new
    R_verts = set(range(n)) - B2

    S_peel = set()
    uncov_U = set(U_new)
    cands = list(S_prime - {s1})
    while uncov_U:
        best = max(cands, key=lambda s: len(out_adj[s] & uncov_U))
        hit = out_adj[best] & uncov_U
        assert hit
        S_peel.add(best)
        uncov_U -= hit
    for s in list(S_peel):
        others_cov = set()
        for t in S_peel - {s}:
            others_cov |= out_adj[t]
        if U_new <= others_cov:
            S_peel.remove(s)
    assert len(S_peel) <= len(U_new)
    assert len(S_peel) <= len(S_prime) - 1

    C0 = {s1} | S_peel
    Q0 = set()
    W = set(R_verts)
    I_bad = set()
    while True:
        sources = [x for x in W if len(in_adj[x] & W) == 0]
        if not sources:
            break
        x = sources[0]
        if len(out_adj[x] & W) >= 1:
            Q0.add(x)
            W -= ({x} | (out_adj[x] & W))
        else:
            n1 = set()
            for c in (C0 | Q0):
                n1 |= out_adj[c]
            in_n2 = any(y in n1 for y in in_adj[x])
            if in_n2:
                W.remove(x)
            else:
                Q0.add(x)
                I_bad.add(x)
                W.remove(x)

    assert I_bad <= (Us1 & R_verts), f"I_bad not in Us1! {I_bad - Us1}"

    Q_star = find_small_qk(n, out_adj, in_adj, W)
    if Q_star is None:
        return "skip_no_Qstar", len(M_split)
    Q_R = Q0 | Q_star
    assert 2 * len(Q_R) <= len(R_verts) + len(I_bad)

    Delta_free = len(Np_v - As1)
    overlap = len(Ss1 & Sv)
    if (S_prime | Q_R) & in_adj[v]:
        Q = S_prime | Q_R
        ok, msg = is_qk(n, out_adj, Q)
        assert ok, f"Case 1 invalid QK: {msg}"
        if 2 * len(Q) <= n:
            return "case1_solved_SQK", len(M_split)
        else:
            if require_3b:
                rhs = 2 * len(out_adj[s1]) + 3 + 2 * e + Delta_free + overlap + len(U_new) + (len(Us1) - len(I_bad))
                assert len(Sv) >= rhs, f"Case 1 bound failed: |Sv|={len(Sv)} < {rhs}"
            return "case1_bound_holds", len(M_split)
    else:
        Q = {v} | C0 | Q_R
        ok, msg = is_qk(n, out_adj, Q)
        assert ok, f"Case 2 invalid QK: {msg}"
        if require_3b:
            assert 2 * len(Q) <= n, f"Case 2 did NOT solve SQK! 2|Q|={2*len(Q)}, n={n}"
        return "case2_solved_SQK", len(M_split)

def build_adversarial_msplit(n_extra_msplit=5, s1_to_v=False, allow_digons=False):
    d_s1 = 2 + (1 if s1_to_v else 0)
    num_M = n_extra_msplit
    num_Ss1 = d_s1 + 3 + num_M + 2
    num_Sv_extra = 5
    idx = 0
    v = idx; idx += 1
    w1 = idx; idx += 1
    w2 = idx; idx += 1
    s1 = idx; idx += 1
    sv_others = list(range(idx, idx + num_Sv_extra)); idx += num_Sv_extra
    u1 = idx; idx += 1
    u2 = idx; idx += 1
    T_verts = list(range(idx, idx + num_Ss1)); idx += num_Ss1
    M_verts = list(range(idx, idx + num_M)); idx += num_M
    K = [idx, idx + 1, idx + 2]; idx += 3
    n = idx
    if n % 2 == 1:
        K.append(idx); idx += 1
        n = idx

    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    def add_arc(a, b):
        if a == b: return
        if not allow_digons and a in out_adj[b]: return
        out_adj[a].add(b); in_adj[b].add(a)

    add_arc(v, w1); add_arc(v, w2)
    add_arc(w1, s1)
    for s in sv_others:
        add_arc(w1, s)
    add_arc(s1, u1); add_arc(s1, u2)
    if s1_to_v:
        add_arc(s1, v)
    for i, t in enumerate(T_verts):
        add_arc(u1 if i % 2 == 0 else u2, t)
    for i, m in enumerate(M_verts):
        add_arc(w2, m)
        add_arc(T_verts[i], m)
        add_arc(m, w1)
    for s in sv_others:
        add_arc(s, w2)
    for t in T_verts:
        add_arc(t, u1)
        add_arc(t, u2)
    for i in range(len(K)):
        add_arc(K[i], K[(i + 1) % len(K)])
    add_arc(K[0], v)
    for x in range(n):
        assert len(in_adj[x]) > 0, f"source at {x}"
        assert len(out_adj[x]) > 0, f"sink at {x}"
    return n, out_adj, in_adj, v, s1

random.seed(42)
counts = {}
tested = 0
msplit_hits = 0

for num_M in range(1, 8):
    for s1_to_v in (False, True):
        for dig in (False, True):
            n, oa, ia, v, s1 = build_adversarial_msplit(num_M, s1_to_v, dig)
            res, msz = test_thm_11pp(n, oa, ia, v, s1, require_3b=True)
            assert res in ("case1_solved_SQK", "case1_bound_holds", "case2_solved_SQK"), f"Adversarial unexpected: {res}"
            counts["ADV_" + res] = counts.get("ADV_" + res, 0) + 1
            if msz > 0:
                msplit_hits += 1

for trial in range(4000):
    n = random.randint(8, 22)
    allow_digons = (trial % 2 == 0)
    allow_sinks = (trial % 3 == 0)
    p = random.uniform(0.10, 0.30)
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if allow_digons:
                if random.random() < p:
                    out_adj[i].add(j); in_adj[j].add(i)
                if random.random() < p:
                    out_adj[j].add(i); in_adj[i].add(j)
            else:
                r = random.random()
                if r < p:
                    out_adj[i].add(j); in_adj[j].add(i)
                elif r < 2 * p:
                    out_adj[j].add(i); in_adj[i].add(j)
    for i in range(n):
        if not in_adj[i]:
            cands = [x for x in range(n) if x != i and (allow_digons or x not in out_adj[i])]
            if not cands: continue
            u = random.choice(cands)
            out_adj[u].add(i); in_adj[i].add(u)
    if any(len(in_adj[i]) == 0 for i in range(n)):
        continue
    if not allow_sinks:
        for i in range(n):
            if not out_adj[i]:
                cands = [x for x in range(n) if x != i and (allow_digons or x not in in_adj[i])]
                if cands:
                    u = random.choice(cands)
                    out_adj[i].add(u); in_adj[u].add(i)
    for v in range(n):
        Sv = s_init(n, out_adj, in_adj, v)
        for s1 in Sv:
            res, msz = test_thm_11pp(n, out_adj, in_adj, v, s1, require_3b=True)
            if res not in ("skip_3B_s1", "skip_no_Qstar", "skip_odd_sink_s1", "v_in_Ss1"):
                counts[res] = counts.get(res, 0) + 1
                tested += 1
                if msz > 0:
                    msplit_hits += 1
            if tested >= 3000:
                break
        if tested >= 3000:
            break

print(f"Tested {tested} random + 28 adversarial (M_split hits: {msplit_hits}):")
for k, val in sorted(counts.items()):
    print(f"  {k}: {val}")
