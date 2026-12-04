from fractions import Fraction
import build_t1_ce2 as m

n = m.n
out = m.out
in_n = [set() for _ in range(n)]
for u in range(n):
    for v in out[u]: in_n[v].add(u)
all_v = set(range(n))
M = [all_v - out[u] - in_n[u] - {u} for u in range(n)]
Npp = [{u} | out[u] | set().union(*(out[x] for x in out[u])) for u in range(n)]
B = [all_v - Npp[u] for u in range(n)]
for u in [0, 1, 10]:
    mqk = [x for x in sorted(M[u]) if B[u].issubset(Npp[x])]
    print(f"u={u}: B={sorted(B[u])}, M={sorted(M[u])}, M_QK={mqk}")
    for b in sorted(B[u]):
        for x in sorted(M[u]):
            if b in Npp[x]:
                paths = [y for y in out[x] if b in out[y]]
                if b in out[x]: paths = ['direct'] + paths
                print(f"   x={x} -> b={b} via {paths[:3]}")
