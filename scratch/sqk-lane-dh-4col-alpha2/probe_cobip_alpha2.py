import random
from fractions import Fraction

def Nplus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return frozenset(res)

def Npp_closed(adj, S):
    n1 = Nplus_closed(adj, S)
    return Nplus_closed(adj, n1)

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
    blockers = {}
    for x in range(n):
        n2 = Npp_closed(adj, {x})
        blockers[x] = in_adj[x] - n2
    return blockers

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in adj[u]:
            in_deg[v] += 1
    return all(d > 0 for d in in_deg)

def solve_dh_backtrack(n, adj, qks):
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
            ok = True
            for u, Cu in assign.items():
                if u not in C and v not in Cu:
                    ok = False
                    break
            if ok:
                assign[v] = C
                if dfs(idx + 1):
                    return True
                del assign[v]
        return False

    if dfs(0):
        return {v: mask_to_q[assign[v]] for v in range(n)}
    return None

def random_cobip(n1, n2, p_cross=0.4, allow_digons=False, rng=None):
    n = n1 + n2
    adj = [set() for _ in range(n)]
    for u in range(n1):
        for v in range(u + 1, n1):
            r = rng.random()
            if allow_digons and r < 0.1:
                adj[u].add(v); adj[v].add(u)
            elif r < 0.55:
                adj[u].add(v)
            else:
                adj[v].add(u)
    for u in range(n1, n):
        for v in range(u + 1, n):
            r = rng.random()
            if allow_digons and r < 0.1:
                adj[u].add(v); adj[v].add(u)
            elif r < 0.55:
                adj[u].add(v)
            else:
                adj[v].add(u)
    for u in range(n1):
        for v in range(n1, n):
            r = rng.random()
            if r < p_cross / 2:
                adj[u].add(v)
            elif r < p_cross:
                adj[v].add(u)
            elif allow_digons and r < p_cross + 0.05:
                adj[u].add(v); adj[v].add(u)
    return adj

def main():
    rng = random.Random(20261204)
    print("=== Probing Blocked Co-Bipartite Digraphs (n=8, 10, 12) ===")
    total = 0
    dh_fail = 0
    hard_examples = []
    for (n1, n2) in [(4, 4), (5, 5), (6, 6)]:
        n = n1 + n2
        cnt_blocked = 0
        cnt_outside_uq = 0
        cnt_fail_1oc = 0
        for trial in range(400):
            adj = random_cobip(n1, n2, p_cross=rng.uniform(0.3, 0.8), allow_digons=(trial % 4 == 0), rng=rng)
            if not is_source_free(n, adj):
                continue
            qks = all_qks(n, adj)
            if not qks:
                continue
            total += 1
            blockers = get_blockers(n, adj)
            if any(blockers[v] for v in range(n)):
                cnt_blocked += 1
            uq = set().union(*qks)
            outside = [v for v in range(n) if v not in uq]
            if outside:
                cnt_outside_uq += 1
            covs = [Nplus_closed(adj, Q) for Q in qks]
            fail_1oc = [v for v in range(n) if not any(Nplus_closed(adj, {v}) <= C for C in covs)]
            if fail_1oc:
                cnt_fail_1oc += 1
            sol = solve_dh_backtrack(n, adj, qks)
            if sol is None:
                dh_fail += 1
                print(f"!!! DH FAILURE FOUND on co-bip ({n1},{n2}) !!!")
            elif len(fail_1oc) >= 2 and len(hard_examples) < 3 and n == 10:
                hard_examples.append((n1, n2, adj, qks, blockers, outside, fail_1oc, sol))
        print(f"Co-bip ({n1},{n2}): blocked={cnt_blocked}, outside_UQ={cnt_outside_uq}, fail_1oc={cnt_fail_1oc}, dh_fail={dh_fail}")

    print(f"\nTotal co-bipartite tested: {total}, DH failures: {dh_fail}")
    print("\n=== Inspecting Hard Co-Bipartite Instances (failing 1-out-coveredness) ===")
    for idx, (n1, n2, adj, qks, blockers, outside, fail_1oc, sol) in enumerate(hard_examples):
        n = n1 + n2
        print(f"\n--- Example #{idx+1} (S1=0..{n1-1}, S2={n1}..{n-1}) ---")
        print(f"  |Q|={len(qks)}, outside UQ={outside}, fail_1oc={fail_1oc}")
        print(f"  blockers: { {v: sorted(blockers[v]) for v in range(n) if blockers[v]} }")
        for v in range(n):
            Q = sol[v]
            C = Nplus_closed(adj, Q)
            nv = Nplus_closed(adj, {v})
            missed_out = sorted(nv - C)
            tag = "FAIL_1OC" if v in fail_1oc else "ok_1oc"
            side = "S1" if v < n1 else "S2"
            print(f"  v={v} ({side}, {tag}): Q_v={sorted(Q)} | N^+[v]\\N^+[Q_v]={missed_out} | |N^+[Q_v]|={len(C)}")

if __name__ == "__main__":
    main()
