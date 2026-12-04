from fractions import Fraction

def build_H10():
    n = 10
    edges = []
    for b in [1,2,3]: edges.append((0, b))
    edges += [(1,2),(2,3),(3,1)]
    for a in [4,5,6]: edges.append((a, 0))
    edges += [(4,5),(5,6),(6,4)]
    edges += [(7,8),(8,9),(9,7)]
    for b in [1,2,3]:
        for c in [7,8,9]:
            edges.append((b, c))
    edges += [(7,4),(8,5),(9,6)]
    return n, edges

def analyze(name, n, edges):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in edges:
        out[u].add(v); inn[v].add(u)
    sf = all(len(inn[u]) > 0 for u in range(n))
    indom = any(inn[w].issubset(inn[v]) for w in range(n) for v in out[w])
    qks = []
    def dfs(start, Q):
        if Q:
            N1 = set(Q)
            for u in Q: N1 |= out[u]
            N2 = set(N1)
            for u in N1: N2 |= out[u]
            if len(N2) == n:
                qks.append((frozenset(Q), frozenset(N1)))
        for v in range(start, n):
            if all(v not in out[u] and u not in out[v] for u in Q):
                dfs(v+1, Q + [v])
    dfs(0, [])
    in_union = set().union(*(Q for Q, _ in qks))
    blocked = [x for x in range(n) if x not in in_union]
    not_1out = [x for x in range(n) if not any(({x} | out[x]).issubset(N1) for _, N1 in qks)]
    print(f"{name}: n={n}, sf={sf}, indom_free={not indom}, |Q|={len(qks)}, blocked={blocked}, not_1out={not_1out}")
    C = [[i for i, (_, N1) in enumerate(qks) if x in N1] for x in range(n)]
    assign = [-1]*n
    def bt(x):
        if x == n: return True
        for qi in C[x]:
            N1x = qks[qi][1]
            ok = True
            for y in range(x):
                if (y not in N1x) and (x not in qks[assign[y]][1]):
                    ok = False; break
            if ok:
                assign[x] = qi
                if bt(x+1): return True
        return False
    dh = bt(0)
    print(f"  DH={dh}")
    if dh:
        for x in range(n):
            Q, N1 = qks[assign[x]]
            print(f"    x={x}: Q={sorted(Q)} -> N1={sorted(N1)}")

if __name__ == "__main__":
    analyze("H10", *build_H10())
