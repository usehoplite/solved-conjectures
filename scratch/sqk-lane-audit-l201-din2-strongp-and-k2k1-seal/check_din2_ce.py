from itertools import combinations
from fractions import Fraction

def analyze_digraph(name, n, ins):
    out = {u: set() for u in range(n)}
    for v, us in ins.items():
        for u in us:
            out[u].add(v)
    digons = [(u, v) for u in range(n) for v in range(u+1, n) if v in out[u] and u in out[v]]
    print(f"=== {name} (n={n}) ===")
    print("In-degrees:", {v: len(ins[v]) for v in range(n)})
    print("Out-degrees:", {u: len(out[u]) for u in range(n)})
    print("Digons:", digons)
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for w in out[u]:
                if w not in vis:
                    vis.add(w)
                    q.append(w)
        assert len(vis) == n, f"Not SC from {s}"
    print("Strongly connected: True")

    qks = []
    for r in range(1, n+1):
        for S in combinations(range(n), r):
            Sset = set(S)
            if any(v in out[u] for u in Sset for v in Sset):
                continue
            n1 = set(Sset)
            for u in Sset: n1 |= out[u]
            n2 = set(n1)
            for u in n1: n2 |= out[u]
            if len(n2) == n:
                qks.append((Sset, n1))
    print(f"Total QKs: {len(qks)}")
    for Q, n1 in qks:
        print(f"  Q={sorted(Q)}, N+[Q]={sorted(n1)}")
    sp_pairs = []
    for i in range(len(qks)):
        for j in range(i+1, len(qks)):
            if not (qks[i][0] & qks[j][0]):
                cov = qks[i][1] | qks[j][1]
                print(f"  Disjoint pair: {sorted(qks[i][0])} & {sorted(qks[j][0])} -> missing={sorted(set(range(n))-cov)}")
                if len(cov) == n:
                    sp_pairs.append((qks[i][0], qks[j][0]))
    print(f"Strong P pairs: {len(sp_pairs)}")
    m = len(qks)
    if m > 0:
        in_q = [Fraction(sum(1 for Q, _ in qks if v in Q), m) for v in range(n)]
        in_c = [Fraction(sum(1 for _, c in qks if v in c), m) for v in range(n)]
        print("Uniform over all QKs: max Pr[v in Q] =", max(in_q), ", min Pr[v in N+[Q]] =", min(in_c))

analyze_digraph("D7_din2_StrongP_CE", 7, {
    0: [6, 1],
    1: [3, 6],
    2: [1, 5],
    3: [1, 6],
    4: [3, 2],
    5: [4, 0],
    6: [1, 5],
})
