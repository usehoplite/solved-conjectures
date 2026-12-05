import random
from fractions import Fraction
from collections import deque

def get_S_init(n, adj, radj, x):
    Np = {x} | adj[x]
    return {u for u in range(n) if u not in Np and radj[u].issubset(Np)}

def get_U(n, adj, x, S):
    Np = {x} | adj[x]
    U = set()
    for s in S:
        U |= (adj[s] - Np)
    return U

def find_qk(adj, verts):
    if not verts:
        return set()
    u = next(iter(verts))
    sub = verts - ({u} | (adj[u] & verts))
    Q_sub = find_qk(adj, sub)
    if any(u in adj[q] for q in Q_sub):
        return Q_sub
    return Q_sub | {u}

def verify_lift_11plus(n, adj, radj, v, s1, isolated_first=False):
    Np_v = {v} | adj[v]
    S_v = get_S_init(n, adj, radj, v)
    assert s1 in S_v
    assert len(adj[s1]) >= 1
    Np_s1 = {s1} | adj[s1]
    S_s1 = get_S_init(n, adj, radj, s1)
    U_s1 = get_U(n, adj, s1, S_s1)

    B = Np_v | Np_s1 | S_s1
    delta_free = len(Np_v - (Np_s1 | S_s1))
    assert len(B) == len(adj[s1]) + 1 + len(S_s1) + delta_free

    H = set(range(n)) - B
    Q0, P0, I_cov, I_cov_s1, I_bad, S_rem = set(), set(), set(), set(), set(), set()

    while True:
        sources = [x for x in H if not (radj[x] & H)]
        if not sources:
            break
        if isolated_first:
            iso = [x for x in sources if not (adj[x] & H)]
            x = iso[0] if iso else sources[0]
        else:
            non_iso = [x for x in sources if (adj[x] & H)]
            x = non_iso[0] if non_iso else sources[0]
        out_H = adj[x] & H
        if out_H:
            Q0.add(x)
            P0 |= out_H
            H -= ({x} | out_H)
        else:
            H.remove(x)
            in_x = radj[x]
            if in_x & P0:
                I_cov.add(x)
            elif in_x & adj[s1]:
                I_cov_s1.add(x)
            elif in_x & S_s1:
                I_bad.add(x)
            else:
                assert (in_x & adj[v]) and in_x.issubset(adj[v])
                S_rem.add(x)

    R_sf = H
    for x in R_sf:
        assert radj[x] & R_sf

    assert I_bad.issubset(U_s1) and I_bad.isdisjoint(B)
    inter_S = S_s1 & S_v
    assert S_rem.issubset(S_v - ({s1} | inter_S))
    assert len(S_rem) <= len(S_v) - 1 - len(inter_S)
    assert len(P0) >= len(Q0)

    Q_R = find_qk(adj, R_sf)
    big_ind = {s1} | Q0 | Q_R | I_bad | S_rem
    for x in big_ind:
        assert not (adj[x] & big_ind)

    Q_base = {s1} | Q0 | Q_R | I_bad
    if any(v in adj[q] for q in Q_base):
        case = 1
        Q = Q_base | S_rem
        lhs = 2 * len(Q) - 2 * len(Q_R) + len(R_sf)
        rhs = n + 1 - len(adj[s1]) - delta_free + len(I_bad) - len(S_s1) + len(S_rem)
        assert lhs <= rhs
    else:
        case = 2
        Q = Q_base | {v}
        for x in Q:
            assert not (adj[x] & Q)
        lhs = 2 * len(Q) - 2 * len(Q_R) + len(R_sf)
        rhs = n + 3 - len(adj[s1]) - delta_free + len(I_bad) - len(S_s1)
        assert lhs <= rhs

    dist1 = set(Q)
    for q in Q:
        dist1 |= adj[q]
    dist2 = set(dist1)
    for u in dist1:
        dist2 |= adj[u]
    assert len(dist2) == n

    return {
        "case": case,
        "I_bad": len(I_bad),
        "inter_S": len(inter_S),
        "delta_free": delta_free,
        "c1_Np": len(S_s1 & Np_v),
        "digons": sum(1 for u in range(n) for w in adj[u] if u < w and u in adj[w]),
        "sinks": sum(1 for u in range(n) if len(adj[u]) == 0),
    }

def test_thm11plus():
    rng = random.Random(2026)
    stats = {"total": 0, "c1": 0, "c2": 0, "I_bad": 0, "inter_S": 0, "delta_free": 0, "c1_Np": 0, "digons": 0, "sinks": 0}
    for trial in range(2500):
        n = rng.randint(10, 26)
        p = rng.uniform(0.08, 0.28)
        adj = [set() for _ in range(n)]
        radj = [set() for _ in range(n)]
        for u in range(n):
            for w in range(n):
                if u != w and rng.random() < p:
                    adj[u].add(w)
                    radj[w].add(u)
        if trial % 2 == 0:
            adj[0] = {1, 2}
            if n > 12 and rng.random() < 0.5:
                adj[0].add(3)
            for u in range(n):
                radj[u].discard(0)
            for w in adj[0]:
                radj[w].add(0)
            s1 = 4
            for u in list(radj[s1]):
                adj[u].discard(s1)
            radj[s1] = {1}
            adj[1].add(s1)
            if rng.random() < 0.4:
                for w in list(adj[n-1]):
                    radj[w].discard(n-1)
                adj[n-1].clear()
            if rng.random() < 0.4:
                adj[s1].add(1)
                radj[1].add(s1)
            if rng.random() < 0.5:
                adj[s1].add(2)
                radj[2].add(s1)
                for u in list(radj[5]):
                    adj[u].discard(5)
                radj[5] = {2}
                adj[2].add(5)
            if rng.random() < 0.5 and 5 in get_S_init(n, adj, radj, s1):
                for u in list(radj[6]):
                    adj[u].discard(6)
                radj[6] = {5}
                adj[5].add(6)
                for w in list(adj[6]):
                    radj[w].discard(6)
                adj[6] = {0}
                radj[0].add(6)
        for u in range(n):
            if not radj[u]:
                w = rng.choice([x for x in range(n) if x != u])
                adj[w].add(u)
                radj[u].add(w)
        found = False
        for v_cand in range(n):
            Sv = get_S_init(n, adj, radj, v_cand)
            for s_cand in Sv:
                if len(adj[s_cand]) >= 1:
                    res = verify_lift_11plus(n, adj, radj, v_cand, s_cand, isolated_first=(trial % 3 == 0))
                    stats["total"] += 1
                    stats["c1" if res["case"] == 1 else "c2"] += 1
                    if res["I_bad"] > 0: stats["I_bad"] += 1
                    if res["inter_S"] > 0: stats["inter_S"] += 1
                    if res["delta_free"] > 0: stats["delta_free"] += 1
                    if res["c1_Np"] > 0: stats["c1_Np"] += 1
                    stats["digons"] += res["digons"]
                    stats["sinks"] += res["sinks"]
                    found = True
                    break
            if found:
                break
    print("[Thm 1.1+]", stats)

def all_in_qks(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            radj[w].add(u)
    qks = []
    nb = [adj[u] | radj[u] for u in range(n)]
    def bt(idx, cur, banned):
        if idx == n:
            d1 = set(cur)
            for r in cur:
                d1 |= radj[r]
            d2 = set(d1)
            for u in d1:
                d2 |= radj[u]
            if len(d2) == n:
                qks.append(frozenset(cur))
            return
        bt(idx + 1, cur, banned)
        if idx not in banned:
            cur.append(idx)
            bt(idx + 1, cur, banned | nb[idx])
            cur.pop()
    bt(0, [], set())
    return qks

def is_sc(n, adj):
    for s in range(n):
        vis = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in vis:
                    vis.add(w)
                    q.append(w)
        if len(vis) < n:
            return False
    return True

def is_oriented(n, adj):
    for u in range(n):
        for w in adj[u]:
            if u == w or u in adj[w]:
                return False
    return True

def test_bca_candidates():
    k = 2
    n = 6 + 3 * k
    A = [list(range(6 + i*k, 6 + (i+1)*k)) for i in range(3)]
    for b_cyc in [0, 1]:
        for c_cyc in [0, 1]:
            for bc in [0, 1, 2]:
                for ca in [0, 1, 2]:
                    for ba in [-1, 1, 2]:
                        for cb in [-1, 1, 2]:
                            adj = [set() for _ in range(n)]
                            for i in range(3):
                                for a in A[i]:
                                    adj[a].add(i)
                                if b_cyc:
                                    adj[i].add((i+1)%3)
                                if c_cyc:
                                    adj[3+i].add(3+(i+1)%3)
                                if bc == 0:
                                    adj[i].add(3+i)
                                elif bc == 1:
                                    adj[i].add(3+(i+1)%3)
                                else:
                                    adj[3+i].add(i)
                                for a in A[(i+ca)%3]:
                                    adj[3+i].add(a)
                                if ba != -1:
                                    for a in A[(i+ba)%3]:
                                        adj[i].add(a)
                                if cb != -1:
                                    adj[3+i].add((i+cb)%3)
                            if not is_oriented(n, adj) or not is_sc(n, adj):
                                continue
                            qks = all_in_qks(n, adj)
                            if not qks:
                                continue
                            max_exc = max(len(set().union(*(adj[r] for r in R))) - len(R) for R in qks)
                            if max_exc < 0:
                                max_rat = max(Fraction(len(set().union(*(adj[r] for r in R))), len(R)) for R in qks)
                                print(f"FOUND BCA_2! b_cyc={b_cyc} c_cyc={c_cyc} bc={bc} ca={ca} ba={ba} cb={cb} | #inQKs={len(qks)} max_exc={max_exc} max_rat={max_rat}")
                                return

test_thm11plus()
test_bca_candidates()
