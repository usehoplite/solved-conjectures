from itertools import combinations

def powerset(s, nonempty=True):
    s = list(s)
    start = 1 if nonempty else 0
    res = []
    for k in range(start, len(s)+1):
        for c in combinations(s, k):
            res.append(frozenset(c))
    return res

def max_antichain(elems):
    n = len(elems)
    adj = [[] for _ in range(n)]
    for i in range(n):
        A1, B1 = elems[i]
        for j in range(n):
            if i == j: continue
            A2, B2 = elems[j]
            if A1 >= A2 and B1 <= B2:
                adj[i].append(j)
    match_r = [-1]*n
    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False
    m = 0
    for i in range(n):
        if dfs(i, [False]*n):
            m += 1
    return n - m

print("=== V0 (r=0) ===")
for d in [1, 2, 3, 4]:
    W = [f"w{i}" for i in range(1, d+1)]
    for use_cleandom in [False, True]:
        for forbid_u in [False, True]:
            elems = []
            for A in powerset(W, True):
                avail = set(W + ["u"]) - set(A)
                for B in powerset(avail, True):
                    if use_cleandom and B.issubset(set(W)): continue
                    if forbid_u and B == frozenset(["u"]): continue
                    elems.append((A, B))
            print(f"V0 d={d} cd={int(use_cleandom)} no_u={int(forbid_u)}: |P|={len(elems)}, max_AC={max_antichain(elems)}")

print("\n=== B4: d=2, r=1 ===")
W = ["w1", "w2"]
for use_cleandom in [False, True]:
    for forbid_u in [False, True]:
        for forbid_r in [False, True]:
            elems = []
            for A in powerset(W, True):
                avail = set(W + ["u", "r"]) - set(A)
                for B in powerset(avail, True):
                    if use_cleandom and B.issubset(set(W)): continue
                    if forbid_u and B == frozenset(["u"]): continue
                    if forbid_r and B == frozenset(["r"]): continue
                    elems.append((A, B))
            print(f"B4 d=2,r=1 cd={int(use_cleandom)} no_u={int(forbid_u)} no_r={int(forbid_r)}: |P|={len(elems)}, max_AC={max_antichain(elems)}")

print("\n=== General d, r with CleanDom + no_u ===")
for d in [2, 3]:
    W = [f"w{i}" for i in range(1, d+1)]
    for r in [0, 1, 2]:
        R = [f"r{i}" for i in range(1, r+1)]
        elems = []
        for A in powerset(W, True):
            avail = set(W + ["u"] + R) - set(A)
            for B in powerset(avail, True):
                if B.issubset(set(W)): continue
                if B == frozenset(["u"]): continue
                elems.append((A, B))
        print(f"d={d}, r={r} (cd=1, no_u=1): |P|={len(elems)}, max_AC={max_antichain(elems)}")

print("\n=== Check V0 d=3 max antichains ===")
W = ["w1", "w2", "w3"]
for use_cleandom in [False, True]:
    for forbid_u in [False, True]:
        elems = []
        for A in powerset(W, True):
            avail = set(W + ["u"]) - set(A)
            for B in powerset(avail, True):
                if use_cleandom and B.issubset(set(W)): continue
                if forbid_u and B == frozenset(["u"]): continue
                elems.append((A, B))
        mac = max_antichain(elems)
        if len(elems) <= 30:
            n = len(elems)
            comp = [[False]*n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    if i != j and ((elems[i][0] >= elems[j][0] and elems[i][1] <= elems[j][1]) or
                                   (elems[j][0] >= elems[i][0] and elems[j][1] <= elems[i][1])):
                        comp[i][j] = True
            acs = []
            for comb in combinations(range(n), mac):
                ok = True
                for a in range(mac):
                    for b in range(a+1, mac):
                        if comp[comb[a]][comb[b]]:
                            ok = False
                            break
                    if not ok: break
                if ok:
                    acs.append(comb)
            print(f"V0 d=3 cd={int(use_cleandom)} no_u={int(forbid_u)}: |P|={n}, max_AC={mac}, #max_ACs={len(acs)}")
            for ac in acs[:5]:
                u_cnt = sum(1 for i in ac if "u" in elems[i][1])
                print("   AC:", [(sorted(elems[i][0]), sorted(elems[i][1])) for i in ac], "u_cnt=", u_cnt)
