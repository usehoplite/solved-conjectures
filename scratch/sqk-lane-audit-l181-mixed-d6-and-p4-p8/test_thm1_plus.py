import random

def is_indep_qk(n, adj, Q):
    Qset = set(Q)
    for u in Q:
        for v in adj[u]:
            if v in Qset:
                return False, f"arc {u}->{v} in Q"
    cov = set(Q)
    d1 = set()
    for u in Q:
        for v in adj[u]:
            d1.add(v)
    cov |= d1
    for u in d1:
        for v in adj[u]:
            cov.add(v)
    if len(cov) != n:
        return False, f"uncovered {set(range(n)) - cov}"
    return True, "ok"

def compute_sinit_u(n, adj, radj, y):
    Np = set(adj[y]) | {y}
    S_init = {s for s in range(n) if s not in Np and radj[s].issubset(Np)}
    U = set()
    for s in S_init:
        for u in adj[s]:
            if u not in Np and u not in S_init:
                U.add(u)
    return Np, S_init, U

def covered_source_peel(V_sub, adj, radj, initial_sources, covered_initial, sv_rem):
    H = set(V_sub)
    Q0 = set()
    I_bad = set()
    I_sv = set()
    I_cov = set()
    while True:
        sources = [x for x in H if not (radj[x] & H)]
        if not sources:
            break
        x = sources[0]
        out_H = adj[x] & H
        if out_H:
            Q0.add(x)
            H.remove(x)
            H -= out_H
        else:
            H.remove(x)
            if (x not in initial_sources) or (x in covered_initial):
                I_cov.add(x)
            elif x in sv_rem:
                I_sv.add(x)
            else:
                I_bad.add(x)
                Q0.add(x)
    return Q0, H, I_bad, I_sv, I_cov

def find_small_qk(V_sub, adj, radj):
    V_list = list(V_sub)
    m = len(V_list)
    if m == 0:
        return set()
    for trial in range(200):
        order = V_list[:]
        if trial > 0:
            random.shuffle(order)
        def cl_qk(nodes):
            if not nodes:
                return set()
            v = nodes[0]
            rest = [u for u in nodes[1:] if u not in adj[v]]
            Q_sub = cl_qk(rest)
            if any(v in adj[q] for q in Q_sub):
                return Q_sub
            return Q_sub | {v}
        Q = cl_qk(order)
        if 2 * len(Q) <= m:
            return Q
    return None

def test_lift_on_graph(n, adj, radj, v, s1, stats):
    Np_v, S_v, U_v = compute_sinit_u(n, adj, radj, v)
    Np_s1, S_s1, U_s1 = compute_sinit_u(n, adj, radj, s1)
    assert s1 in S_v

    c1_N = len(S_s1 & Np_v)
    c1_S = len(S_s1 & S_v)
    c1 = c1_N + c1_S
    if c1 > 0:
        stats['c1_pos'] += 1
    if c1_S > 0:
        stats['c1_S_pos'] += 1

    deleted = Np_v | Np_s1 | S_s1
    R2 = set(range(n)) - deleted
    sv_rem = (S_v - {s1}) & R2

    init_src = {x for x in R2 if not (radj[x] & R2)}
    N2_s1 = set()
    for u in adj[s1]:
        N2_s1 |= adj[u]
    cov_init = init_src & N2_s1

    Q0, H_star, I_bad, I_sv, I_cov = covered_source_peel(R2, adj, radj, init_src, cov_init, sv_rem)

    assert I_bad.issubset(U_s1), f"I_bad {I_bad} not subset of U_s1 {U_s1}!"
    if I_bad:
        stats['I_bad_pos'] += 1

    Q_star = find_small_qk(H_star, adj, radj)
    if Q_star is None:
        return
    assert 2 * len(Q_star) <= len(H_star)

    Q1 = Q0 | Q_star
    hit_v = any(v in adj[q] for q in (Q1 | {s1}))
    delta_free = len(Np_v - (Np_s1 | S_s1))

    if not hit_v:
        Q = Q1 | {s1, v}
        ok, msg = is_indep_qk(n, adj, Q)
        assert ok, f"Case A invalid QK: {msg}"
        rhs = 4 + (n - (len(adj[s1]) + 1) - len(S_s1) - delta_free) + len(U_s1)
        assert 2 * len(Q) <= rhs, f"Case A bound fail: {2*len(Q)} > {rhs}"
        stats['case_A'] += 1
    else:
        Q = Q1 | {s1} | I_sv
        ok, msg = is_indep_qk(n, adj, Q)
        assert ok, f"Case B invalid QK: {msg}"
        rhs = 2 + (n - (len(adj[s1]) + 1) - len(S_s1) - delta_free) + len(U_s1) + (len(S_v) - 1 - c1_S)
        assert 2 * len(Q) <= rhs, f"Case B bound fail: {2*len(Q)} > {rhs}"
        stats['case_B'] += 1

    stats['tested'] += 1

def main():
    rng = random.Random(42)
    stats = {'tested': 0, 'c1_pos': 0, 'c1_S_pos': 0, 'I_bad_pos': 0, 'case_A': 0, 'case_B': 0, 'digons': 0, 'sinks': 0}

    for trial in range(2500):
        n = rng.randint(8, 22)
        p = rng.uniform(0.12, 0.45)
        adj = [set() for _ in range(n)]
        radj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < p:
                    adj[i].add(j)
                    radj[j].add(i)
        if trial % 5 == 0:
            sink = rng.randrange(n)
            for j in list(adj[sink]):
                radj[j].remove(sink)
            adj[sink].clear()
        for i in range(n):
            if not radj[i]:
                u = rng.randrange(n)
                while u == i:
                    u = rng.randrange(n)
                adj[u].add(i)
                radj[i].add(u)

        digs = sum(1 for i in range(n) for j in adj[i] if i < j and i in adj[j])
        snks = sum(1 for i in range(n) if not adj[i])

        for v in range(n):
            Np_v, S_v, _ = compute_sinit_u(n, adj, radj, v)
            if S_v:
                s1 = next(iter(S_v))
                test_lift_on_graph(n, adj, radj, v, s1, stats)
                stats['digons'] += digs
                stats['sinks'] += snks
                break

    for trial in range(500):
        n = 16
        adj = [set() for _ in range(n)]
        radj = [set() for _ in range(n)]
        def add(u, w):
            if u != w:
                adj[u].add(w)
                radj[w].add(u)
        add(0, 1); add(0, 2)
        add(1, 3); add(3, 1); add(3, 0)
        add(1, 4)
        add(2, 5)
        add(3, 7)
        add(7, 6)
        add(6, 8)
        for i in range(9, 16):
            add(i, 9 + (i - 9 + 1) % 7)
        add(8, 0)
        if trial % 2 == 0:
            add(5, 9)
        if trial % 3 == 0:
            add(9, 0)
        for i in range(9, 16):
            for j in range(9, 16):
                if i != j and rng.random() < 0.25:
                    add(i, j)
        for i in range(n):
            if not radj[i]:
                add(9, i)
        test_lift_on_graph(n, adj, radj, 0, 3, stats)

    print("ALL TESTS PASSED:", stats)

if __name__ == "__main__":
    main()
