from fractions import Fraction
import random

def is_source_free(n, adj):
    indeg = [0]*n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    return all(d > 0 for d in indeg)

def is_sink_free(n, adj):
    return all(len(adj[u]) > 0 for u in range(n))

def is_qk(n, adj, Q):
    Qset = set(Q)
    for u in Qset:
        for v in adj[u]:
            if v in Qset:
                return False
    cov1 = set(Qset)
    for u in Qset:
        cov1.update(adj[u])
    cov2 = set(cov1)
    for u in cov1:
        cov2.update(adj[u])
    return len(cov2) == n

def all_qks(n, adj):
    qks = []
    undir = [set(adj[u]) for u in range(n)]
    for u in range(n):
        for v in adj[u]:
            undir[v].add(u)
    def bt(i, cur, forb):
        if i == n:
            if is_qk(n, adj, cur):
                qks.append(frozenset(cur))
            return
        bt(i+1, cur, forb)
        if i not in forb:
            bt(i+1, cur + [i], forb | undir[i] | {i})
    bt(0, [], set())
    return qks

def induced_subgraph(adj, verts):
    verts = sorted(verts)
    idx = {v: i for i, v in enumerate(verts)}
    sub = [[] for _ in verts]
    for v in verts:
        for w in adj[v]:
            if w in idx:
                sub[idx[v]].append(idx[w])
    return verts, sub

def nif_peel(adj, verts):
    rem = set(verts)
    I, J = set(), set()
    while True:
        indeg = {u: 0 for u in rem}
        outn = {u: [] for u in rem}
        for u in rem:
            for w in adj[u]:
                if w in rem:
                    indeg[w] += 1
                    outn[u].append(w)
        srcs = [u for u in rem if indeg[u] == 0]
        non_iso = [u for u in srcs if len(outn[u]) > 0]
        if not non_iso:
            W = set(srcs)
            R = rem - W
            return I, J, W, R
        u = min(non_iso)
        I.add(u)
        ju = set(outn[u])
        J.update(ju)
        rem.remove(u)
        rem -= ju

def get_A_S_U(n, adj, x):
    A = {x} | set(adj[x])
    rem = set(range(n)) - A
    indeg = {u: 0 for u in rem}
    for u in rem:
        for w in adj[u]:
            if w in rem:
                indeg[w] += 1
    S = {u for u in rem if indeg[u] == 0}
    U = set()
    for s in S:
        for w in adj[s]:
            if w not in A:
                U.add(w)
    return A, S, U

def build_lifts_for_pair(n, adj, v, s1, Q_R1, Q_R2):
    Av, Sv, Uv = get_A_S_U(n, adj, v)
    As1, Ss1, Us1 = get_A_S_U(n, adj, s1)
    assert s1 in Sv
    S_both = Sv & Ss1
    S_only = (Sv - {s1}) - S_both
    S_new = Ss1 - (Av | Sv)
    Ns1 = set(adj[s1])
    U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
    U_rem = (Uv - Ns1) - U_only
    Uv_keep = Uv - U_rem

    H1_verts = set(range(n)) - (Av | Sv | Uv | S_new)
    I1, J1, W1, R1 = nif_peel(adj, H1_verts)
    cov1_1 = set(Sv | I1)
    for u in list(cov1_1):
        cov1_1.update(adj[u])
    cov2_1 = set(cov1_1)
    for u in list(cov1_1):
        cov2_1.update(adj[u])
    W1_bad = {w for w in W1 if w not in cov2_1}
    Qpart1 = Sv | I1 | set(Q_R1) | W1_bad

    H2_verts = set(range(n)) - (Av | Sv | Uv_keep | S_new)
    I2, J2, W2, R2 = nif_peel(adj, H2_verts)
    Sv_keep = Sv - S_both
    cov1_2 = set(Sv_keep | I2)
    for u in list(cov1_2):
        cov1_2.update(adj[u])
    cov2_2 = set(cov1_2)
    for u in list(cov1_2):
        cov2_2.update(adj[u])
    W2_bad = {w for w in W2 if w not in cov2_2}
    Qpart2 = Sv_keep | I2 | set(Q_R2) | W2_bad

    in_v = {u for u in range(n) if v in adj[u]}
    sub2a = (v in Ss1) and (set(adj[v]) <= Ns1)

    def finish(Qpart):
        if Qpart & in_v:
            return frozenset(Qpart)
        if sub2a:
            return frozenset(Qpart)
        return frozenset(Qpart | {v})

    Q1 = finish(Qpart1)
    Q2 = finish(Qpart2)
    return {
        'Q1': Q1, 'Q2': Q2, 'R1': R1, 'R2': R2,
        'S_both': S_both, 'U_rem': U_rem, 'S_new': S_new,
        'W1': W1, 'W1_bad': W1_bad, 'W2': W2, 'W2_bad': W2_bad,
        'sub2a': sub2a
    }

def make_cycle(k):
    return [[(i+1)%k] for i in range(k)]

def make_paley7():
    qr = {1, 2, 4}
    return [[(i+r)%7 for r in qr] for i in range(7)]

for name, adj in [("C_4", make_cycle(4)), ("C_5", make_cycle(5)), ("C_6", make_cycle(6)), ("P_7", make_paley7())]:
    n = len(adj)
    fvals = {}
    for u in range(n):
        A, S, U = get_A_S_U(n, adj, u)
        fvals[u] = len(S) - len(U)
    v = min(range(n), key=lambda u: fvals[u])
    Av, Sv, Uv = get_A_S_U(n, adj, v)
    print(f"=== {name} (n={n}): min f({v})={fvals[v]}, Sv={Sv}, Uv={Uv} ===")
    if Sv:
        s1 = min(Sv)
        As1, Ss1, Us1 = get_A_S_U(n, adj, s1)
        S_new = Ss1 - (Av | Sv)
        S_both = Sv & Ss1
        S_only = (Sv - {s1}) - S_both
        Ns1 = set(adj[s1])
        U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
        U_rem = (Uv - Ns1) - U_only
        Uv_keep = Uv - U_rem
        H1_verts = set(range(n)) - (Av | Sv | Uv | S_new)
        _, _, _, R1 = nif_peel(adj, H1_verts)
        H2_verts = set(range(n)) - (Av | Sv | Uv_keep | S_new)
        _, _, _, R2 = nif_peel(adj, H2_verts)
        print(f"  s1={s1}, S_both={S_both}, U_rem={U_rem}, S_new={S_new}, R1={R1}, R2={R2}")
        verts1, sub1 = induced_subgraph(adj, R1)
        verts2, sub2 = induced_subgraph(adj, R2)
        qks1 = [frozenset(verts1[i] for i in q) for q in all_qks(len(verts1), sub1)] if verts1 else [frozenset()]
        qks2 = [frozenset(verts2[i] for i in q) for q in all_qks(len(verts2), sub2)] if verts2 else [frozenset()]
        qks1 = [q for q in qks1 if 2*len(q) <= len(R1)]
        qks2 = [q for q in qks2 if 2*len(q) <= len(R2)]
        res = build_lifts_for_pair(n, adj, v, s1, qks1[0], qks2[0])
        Q1, Q2 = res['Q1'], res['Q2']
        assert is_qk(n, adj, Q1) and is_qk(n, adj, Q2)
        cov = [Fraction(0)] * n
        for Q in [Q1, Q2]:
            c1 = set(Q)
            for u in Q:
                c1.update(adj[u])
            for x in c1:
                cov[x] += Fraction(1, 2)
        print(f"  Q1={sorted(Q1)}, Q2={sorted(Q2)}, E|Q|={Fraction(len(Q1)+len(Q2),2)} <= {Fraction(n,2)}")
        print(f"  1-cov under (Q1+Q2)/2: {[str(c) for c in cov]}")
