from itertools import combinations

def Nplus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return frozenset(res)

def Npp_closed(adj, S):
    return Nplus_closed(adj, Nplus_closed(adj, S))

def all_qks(n, adj, subset=None):
    if subset is None:
        verts = list(range(n))
    else:
        verts = sorted(subset)
    vset = frozenset(verts)
    sub_adj = {v: adj[v] & vset for v in verts}
    res = []
    def dfs(idx, cur, banned, n2):
        if n2 == vset:
            res.append(frozenset(cur))
        if idx == len(verts):
            return
        for i in range(idx, len(verts)):
            v = verts[i]
            if v in banned:
                continue
            nn2 = set(n2) | {v} | sub_adj[v]
            for w in sub_adj[v]:
                nn2 |= sub_adj[w]
            nb = set(banned) | {v} | sub_adj[v]
            for u in verts:
                if v in sub_adj[u]:
                    nb.add(u)
            dfs(i + 1, cur | {v}, nb, nn2)
    dfs(0, set(), set(), set())
    return res

def all_dh_assignments(verts, adj, qks, limit=500):
    vset = frozenset(verts)
    sub_adj = {v: adj[v] & vset for v in verts}
    cov_map = {Q: frozenset(set(Q).union(*(sub_adj[u] for u in Q))) for Q in qks}
    # Deduplicate by cov mask
    mask_to_q = {}
    for Q, C in cov_map.items():
        if C not in mask_to_q:
            mask_to_q[C] = Q
    opts = {v: [C for C in mask_to_q if v in C] for v in verts}
    for v in verts:
        if not opts[v]:
            return []
    order = sorted(verts, key=lambda v: len(opts[v]))
    assign = {}
    sols = []
    def dfs(idx):
        if len(sols) >= limit:
            return
        if idx == len(order):
            sols.append({v: mask_to_q[assign[v]] for v in verts})
            return
        v = order[idx]
        for C in opts[v]:
            if all((u in C or v in Cu) for u, Cu in assign.items()):
                assign[v] = C
                dfs(idx + 1)
                del assign[v]
    dfs(0)
    return sols

def can_extend_dh(n, adj, qks_D, fixed_qr):
    # fixed_qr: dict r -> Qtilde_r (a QK of D)
    cov_D = {Q: Nplus_closed(adj, Q) for Q in qks_D}
    # Maximal cov masks
    all_covs = sorted(set(cov_D.values()), key=lambda s: -len(s))
    max_covs = []
    for C in all_covs:
        if not any(C < M for M in max_covs):
            max_covs.append(C)
    fixed_cov = {r: Nplus_closed(adj, Q) for r, Q in fixed_qr.items()}
    unass = [v for v in range(n) if v not in fixed_cov]
    dom = {}
    for v in unass:
        dom[v] = [M for M in max_covs if v in M and all((r in M or v in Cr) for r, Cr in fixed_cov.items())]
        if not dom[v]:
            return False
    order = sorted(unass, key=lambda v: len(dom[v]))
    assign = {}
    def dfs(idx):
        if idx == len(order):
            return True
        v = order[idx]
        for M in dom[v]:
            if all((u in M or v in Mu) for u, Mu in assign.items()):
                assign[v] = M
                if dfs(idx + 1):
                    return True
                del assign[v]
        return False
    return dfs(0)

def main():
    # best_ex from probe_4col_sparse.cpp (n=8, 4-colorable, source-free)
    n = 8
    adj = [
        {7},       # 0 (c0)
        {0, 6},    # 1 (c1)
        {4},       # 2 (c2)
        {2},       # 3 (c3)
        {3},       # 4 (c0)
        set(),     # 5 (c1)
        {5, 7},    # 6 (c2)
        {1, 2},    # 7 (c3)
    ]
    C = [{0, 4}, {1, 5}, {2, 6}, {3, 7}]
    qks_D = all_qks(n, adj)
    print(f"best_ex (n=8): |Q(D)| = {len(qks_D)}")
    for c in range(4):
        A = Nplus_closed(adj, C[c])
        R = set(range(n)) - A
        qks_R = all_qks(n, adj, R)
        dh_R_list = all_dh_assignments(sorted(R), adj, qks_R, limit=1000)
        ext_ok = 0
        for qr in dh_R_list:
            # Lift each Q_r via C[c]
            fixed_qt = {}
            for r, Qr in qr.items():
                Qt = set(Qr) | (C[c] - Nplus_closed(adj, Qr))
                fixed_qt[r] = frozenset(Qt)
            if can_extend_dh(n, adj, qks_D, fixed_qt):
                ext_ok += 1
        print(f"  Color c={c} (C_c={sorted(C[c])}, A={sorted(A)}, R={sorted(R)}): |Q(D[R])|={len(qks_R)}, #DH(D[R])={len(dh_R_list)}, extendable={ext_ok}/{len(dh_R_list)}")

if __name__ == "__main__":
    main()
