import random
from fractions import Fraction

def Nplus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return frozenset(res)

def Npp_closed(adj, S):
    return Nplus_closed(adj, Nplus_closed(adj, S))

def all_qks(n, adj):
    full = frozenset(range(n))
    qks = []
    for u in range(n):
        if Npp_closed(adj, {u}) == full:
            qks.append(frozenset({u}))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                if Npp_closed(adj, {u, v}) == full:
                    qks.append(frozenset({u, v}))
    return qks

def get_blockers(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    return {x: in_adj[x] - Npp_closed(adj, {x}) for x in range(n)}

def solve_dh(n, adj, qks):
    cov_map = {Q: Nplus_closed(adj, Q) for Q in qks}
    mask_to_q = {}
    for Q, C in cov_map.items():
        if C not in mask_to_q:
            mask_to_q[C] = Q
    opts = {v: [C for C in mask_to_q if v in C] for v in range(n)}
    for v in range(n):
        if not opts[v]:
            return None
    assign = {}
    order = sorted(range(n), key=lambda v: len(opts[v]))
    def dfs(idx):
        if idx == n:
            return True
        v = order[idx]
        for C in opts[v]:
            if all((u in C or v in Cu) for u, Cu in assign.items()):
                assign[v] = C
                if dfs(idx + 1):
                    return True
                del assign[v]
        return False
    return {v: mask_to_q[assign[v]] for v in range(n)} if dfs(0) else None

def find_hard_cobip():
    rng = random.Random(42)
    n1, n2 = 5, 5
    n = 10
    adj = [set() for _ in range(n)]
    for u in range(n1):
        for v in range(u+1, n1):
            if rng.random() < 0.5: adj[u].add(v)
            else: adj[v].add(u)
    for u in range(n1, n):
        for v in range(u+1, n):
            if rng.random() < 0.5: adj[u].add(v)
            else: adj[v].add(u)
    for u in range(n1):
        for v in range(n1, n):
            r = rng.random()
            if r < 0.35: adj[u].add(v)
            elif r < 0.70: adj[v].add(u)

    def score(G):
        in_adj = [set() for _ in range(n)]
        for u in range(n):
            for v in G[u]:
                in_adj[v].add(u)
        if any(len(in_adj[v]) == 0 for v in range(n)):
            return (-100, 0, 0)
        qks = all_qks(n, G)
        if not qks:
            return (-100, 0, 0)
        covs = [Nplus_closed(G, Q) for Q in qks]
        fail_1oc = sum(1 for v in range(n) if not any(Nplus_closed(G, {v}) <= C for C in covs))
        uq = set().union(*qks)
        out_uq = n - len(uq)
        indom = sum(1 for u in range(n) for v in range(n) if u != v and (in_adj[u] | {u}) <= (in_adj[v] | {v}))
        return (-indom, fail_1oc, out_uq)

    cur = score(adj)
    best = (cur, [set(s) for s in adj])
    for step in range(800):
        u = rng.randrange(n)
        v = rng.randrange(n)
        if u == v: continue
        G2 = [set(s) for s in adj]
        same_side = (u < n1) == (v < n1)
        G2[u].discard(v); G2[v].discard(u)
        if same_side:
            if rng.random() < 0.5: G2[u].add(v)
            else: G2[v].add(u)
        else:
            m = rng.randrange(3)
            if m == 0: G2[u].add(v)
            elif m == 1: G2[v].add(u)
        sc = score(G2)
        if sc >= cur or rng.random() < 0.05:
            adj, cur = G2, sc
            if sc > best[0]:
                best = (sc, [set(s) for s in adj])
    return n1, n2, best[0], best[1]

def main():
    n1, n2, sc, adj = find_hard_cobip()
    n = n1 + n2
    qks = all_qks(n, adj)
    blockers = get_blockers(n, adj)
    uq = set().union(*qks)
    covs = [Nplus_closed(adj, Q) for Q in qks]
    fail_1oc = [v for v in range(n) if not any(Nplus_closed(adj, {v}) <= C for C in covs)]
    print(f"Found hard co-bipartite (5,5): score(neg_indom, fail_1oc, out_uq)={sc}")
    print(f"  |Q|={len(qks)}, outside UQ={sorted(set(range(n)) - uq)}, fail_1oc={fail_1oc}")
    print(f"  QKs: {[sorted(Q) for Q in qks]}")
    print(f"  Blockers: { {v: sorted(blockers[v]) for v in range(n) if blockers[v]} }")
    sol = solve_dh(n, adj, qks)
    print(f"  DH exists? {sol is not None}")
    if sol:
        for v in range(n):
            Q = sol[v]
            C = Nplus_closed(adj, Q)
            nv = Nplus_closed(adj, {v})
            missed = sorted(nv - C)
            side = "S1" if v < n1 else "S2"
            tag = "FAIL_1OC" if v in fail_1oc else "ok"
            in_uq = "inUQ" if v in uq else "OUT_UQ"
            print(f"  v={v} ({side}, {tag}, {in_uq}): Q_v={sorted(Q)} | N^+[v]\\N^+[Q_v]={missed} | N^+[Q_v]={sorted(C)}")
            for y in missed:
                assert v in Nplus_closed(adj, sol[y]), f"Handshake failed on ({v},{y})!"
                print(f"      -> missed out-nbr y={y} has Q_y={sorted(sol[y])} which covers v={v}!")

if __name__ == "__main__":
    main()
