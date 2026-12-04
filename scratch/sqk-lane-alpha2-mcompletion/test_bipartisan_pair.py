from fractions import Fraction

# Inspect the n=7 CE from probe_alpha2_deep.cpp
out7 = [
    {3, 6},    # 0
    {3, 5},    # 1
    {0, 6},    # 2
    {4},       # 3
    {0, 1},    # 4
    {2, 3},    # 5
    {3, 4},    # 6
]
w7 = [Fraction(15826, 100000), Fraction(0), Fraction(36759, 100000), Fraction(8898, 100000),
      Fraction(15431, 100000), Fraction(0), Fraction(23086, 100000)]

def analyze(out, w=None, name="G"):
    n = len(out)
    in_n = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            in_n[v].add(u)
    npl = [{u} | out[u] for u in range(n)]
    npp = [{u} | out[u] | set().union(*(out[v] for v in out[u])) for u in range(n)]
    M = [set(range(n)) - {u} - out[u] - in_n[u] for u in range(n)]
    all_v = set(range(n))
    print(f"=== {name} (n={n}) ===")
    for u in range(n):
        phi = sum(w[v] for v in npl[u]) + Fraction(1, 2) * sum(w[v] for v in M[u]) if w else None
        # canonical x_u
        if not M[u]:
            su_ok = (npp[u] == all_v)
            x_u = None
        else:
            x_u = max(M[u], key=lambda x: (sum(w[v] for v in npl[x] & M[u]) if w else 0, len(npl[x] & M[u])))
            su_ok = ((npp[u] | npp[x_u]) == all_v)
        valid_xs = [x for x in M[u] if (npp[u] | npp[x]) == all_v]
        print(f"  u={u}: N+={sorted(out[u])}, N-={sorted(in_n[u])}, M={sorted(M[u])}, "
              f"I={sorted(all_v - npp[u])}, phi={float(phi):.4f}, x_u={x_u}, S_u_ok={su_ok}, valid_xs={sorted(valid_xs)}")

analyze(out7, w7, "G7_canon_phi_CE")

# Check perturbation w7_pos
eps = Fraction(1, 1000000)
w7_pos = [x + eps for x in w7]
s = sum(w7_pos)
w7_pos = [x / s for x in w7_pos]
analyze(out7, w7_pos, "G7_canon_phi_CE_pos")
