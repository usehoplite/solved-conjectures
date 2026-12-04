from fractions import Fraction

def build_g14():
    n = 14
    out = [set() for _ in range(n)]
    def add(u, v): out[u].add(v)
    B = [1, 2, 3]
    X = [[4, 5, 6], [7, 8, 9], [10, 11, 12]]
    w = 13
    for i in range(3):
        add(B[i], 0)
        add(B[i], B[(i + 1) % 3])
    add(0, w)
    for b in B: add(b, w)
    for grp in X:
        for x in grp: add(w, x)
    for grp in X:
        add(grp[0], grp[1]); add(grp[0], grp[2]); add(grp[1], grp[2])
    for i in range(3):
        for x in X[i]:
            for y in X[(i + 1) % 3]:
                add(x, y)
    for i in range(3):
        for x in X[i]:
            add(x, B[i])
            for j in range(3):
                if j != i: add(B[j], x)
    return n, out

def analyze_g14():
    n, out = build_g14()
    inn = [set(u for u in range(n) if v in out[u]) for v in range(n)]
    loopless = all(u not in out[u] for u in range(n))
    oriented = all(not (v in out[u] and u in out[v]) for u in range(n) for v in range(n))
    def reach(g):
        vis = {0}; st = [0]
        while st:
            x = st.pop()
            for y in g[x]:
                if y not in vis: vis.add(y); st.append(y)
        return len(vis) == n
    sc = reach(out) and reach(inn)
    alpha2 = True
    for u in range(n):
        M = set(range(n)) - {u} - out[u] - inn[u]
        for v in M:
            for w in M:
                if v < w and w not in out[v] and v not in out[w]:
                    alpha2 = False
    def N2(S):
        r = set(S)
        for u in S: r |= out[u]
        for u in list(r): r |= out[u]
        return r
    indegs = [len(inn[u]) for u in range(n)]
    delta_m = min(indegs)
    argmins = [u for u in range(n) if indegs[u] == delta_m]
    print(f"=== G14_AnyArgmin_alpha2_SC_delta3 (n={n}) ===")
    print(f"  loopless={loopless}, oriented={oriented}, SC={sc}, alpha<=2={alpha2}")
    print(f"  in-degrees={indegs}, delta^-={delta_m}, argmin d^-={argmins}")
    for u in argmins:
        M = set(range(n)) - {u} - out[u] - inn[u]
        Bu = inn[u] - N2({u})
        kings_M = []
        valid_M = []
        for x in sorted(M):
            r = {x} | (out[x] & M)
            for y in list(r): r |= (out[y] & M)
            if r >= M:
                kings_M.append(x)
                if Bu <= N2({x}): valid_M.append(x)
        print(f"  u={u}: B(u)={sorted(Bu)}, |M(u)|={len(M)}, kings(D[M])={kings_M}, valid_MComp={valid_M}")
    valid_seeds = 0
    for u in range(n):
        M = set(range(n)) - {u} - out[u] - inn[u]
        Bu = inn[u] - N2({u})
        ok = (not Bu) if not M else any(
            (({x} | (out[x] & M) | set().union(*(out[y] & M for y in ({x} | (out[x] & M))))) >= M) and (Bu <= N2({x}))
            for x in M
        )
        if ok: valid_seeds += 1
    print(f"  total valid M-Completion seeds in G14: {valid_seeds}/{n}")

def check_fsqk_exact(name, adj):
    n = len(adj)
    out = [set(v for v in range(n) if (adj[u] >> v) & 1) for u in range(n)]
    inn = [set(u for u in range(n) if v in out[u]) for v in range(n)]
    def N2(S):
        r = set(S)
        for u in S: r |= out[u]
        for u in list(r): r |= out[u]
        return r
    mcomp = set()
    for u in range(n):
        M = set(range(n)) - {u} - out[u] - inn[u]
        Bu = inn[u] - N2({u})
        if not M:
            if not Bu: mcomp.add(frozenset([u]))
        else:
            for x in M:
                r = {x} | (out[x] & M)
                for y in list(r): r |= (out[y] & M)
                if r >= M and Bu <= N2({x}):
                    mcomp.add(frozenset([u, x]))
    dp = set()
    for q in mcomp:
        if len(q) == 1: dp.add(q)
        else:
            u, v = tuple(q)
            ku = len(N2({u})) == n
            kv = len(N2({v})) == n
            if ku: dp.add(frozenset([u]))
            if kv: dp.add(frozenset([v]))
            if not ku and not kv: dp.add(q)
    dplist = list(dp)
    disj_pair = None
    for i in range(len(dplist)):
        for j in range(i + 1, len(dplist)):
            if dplist[i].isdisjoint(dplist[j]):
                disj_pair = (sorted(dplist[i]), sorted(dplist[j]))
                break
        if disj_pair: break
    print(f"FSQK check {name}: |mcomp|={len(mcomp)}, |dp|={len(dp)}, has_disjoint_pair={disj_pair is not None} ({disj_pair})")

analyze_g14()
check_fsqk_exact("n10_1", [860,116,256,70,332,324,640,813,512,52])
check_fsqk_exact("n12_1", [1088,577,2121,3218,1058,2126,1552,3122,2287,1433,2,593])
check_fsqk_exact("n14_1", [6752,6053,1249,449,3688,14472,768,16,4645,2220,6816,8392,2708,5087])
