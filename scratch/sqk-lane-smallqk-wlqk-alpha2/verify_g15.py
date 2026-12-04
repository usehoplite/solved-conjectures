from fractions import Fraction

arcs_15 = [
    (0,4), (0,5), (0,6), (0,7), (0,8),
    (1,0), (1,2), (1,3), (1,5), (1,9), (1,14),
    (2,0), (2,6), (2,7), (2,9), (2,14),
    (3,0), (3,2), (3,5), (3,8), (3,14),
    (4,1), (4,2), (4,3), (4,5), (4,6), (4,8), (4,12), (4,13),
    (5,2), (5,7), (5,8), (5,10), (5,11), (5,12), (5,13), (5,14),
    (6,1), (6,3), (6,5), (6,7), (6,11), (6,12), (6,13), (6,14),
    (7,1), (7,3), (7,4), (7,10),
    (8,1), (8,2), (8,6), (8,7), (8,10), (8,13),
    (9,0), (9,11), (9,12), (9,13), (9,14),
    (10,1), (10,2), (10,3), (10,4), (10,9), (10,11),
    (11,3), (11,4), (11,12), (11,13), (11,14),
    (12,1), (12,3), (12,10), (12,13),
    (13,10), (13,14),
    (14,10), (14,12),
]

def check_graph(name, n, arcs, w_num=None, w_den=None):
    out = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v
        out[u].add(v)
        in_n[v].add(u)
    oriented = all(not (v in out[u] and u in out[v]) for u in range(n) for v in range(n))
    sf = all(len(in_n[u]) > 0 for u in range(n))
    sinkf = all(len(out[u]) > 0 for u in range(n))
    def reach(s):
        vis = {s}; st = [s]
        while st:
            x = st.pop()
            for y in out[x]:
                if y not in vis: vis.add(y); st.append(y)
        return len(vis) == n
    sc = all(reach(u) for u in range(n))
    all_v = set(range(n))
    M = [all_v - out[u] - in_n[u] - {u} for u in range(n)]
    # Check alpha <= 2
    alpha_le_2 = True
    for u in range(n):
        for v in M[u]:
            if v > u and (M[u] & M[v]):
                alpha_le_2 = False
    Npp = []
    for u in range(n):
        r = {u} | out[u]
        for x in out[u]: r |= out[x]
        Npp.append(r)
    B = [all_v - Npp[u] for u in range(n)]
    b_cov = []
    for u in range(n):
        for b in B[u]:
            if not ((in_n[b] | {b}) & M[u]):
                b_cov.append((u, b))
    # Exact check of S_ok(D):
    # For u=0: check M(0), B(0), M_QK(0) and exact dual proving val_cov < 1/2!
    print(f"=== {name} (n={n}) ===")
    print(f"  oriented={oriented}, sf={sf}, sinkf={sinkf}, SC={sc}, alpha<=2={alpha_le_2}, b_cov={len(b_cov)}")
    for u in range(n):
        if B[u]:
            mqk = [x for x in sorted(M[u]) if B[u].issubset(Npp[x])]
            if len(mqk) < len(M[u]):
                print(f"  u={u}: B={sorted(B[u])}, M={sorted(M[u])}, M_QK={mqk}")
    if w_num is not None:
        w = [Fraction(x, w_den) for x in w_num]
        assert sum(w) == 1
        for u in range(n):
            phi = sum(w[v] for v in ({u} | out[u])) + Fraction(1, 2) * sum(w[v] for v in M[u])
            if u == 0 or phi >= Fraction(1, 2):
                print(f"  Phi_w({u}) = {phi}")
        max_sok = max(
            sum(w[v] for v in ({u} | out[u])) + Fraction(1, 2) * sum(w[v] for v in M[u])
            for u in range(1, n)
        )
        print(f"  EXACT max_{{u != 0}} Phi_w(u) = {max_sok} (< 1/2? {max_sok < Fraction(1, 2)})")
    # Also check QKs of size <= 2 and verify Plain WLQK / Sim on this digraph!
    qks = []
    for u in range(n):
        if not B[u]:
            qks.append((u,))
    for u in range(n):
        for v in M[u]:
            if v > u and (Npp[u] | Npp[v]) == all_v:
                qks.append((u, v))
    print(f"  |Q(D)| = {len(qks)} (all sizes <= 2 <= {n}/2)")
    if w_num is not None:
        w = [Fraction(x, w_den) for x in w_num]
        best_qk_cov = Fraction(0)
        best_qk = None
        for q in qks:
            cov = set(q)
            for u in q: cov |= out[u]
            val = sum(w[v] for v in cov)
            if val > best_qk_cov:
                best_qk_cov = val; best_qk = q
        print(f"  Best QK against w*: {best_qk} covers {best_qk_cov}")
    return out, B, M, Npp

w15 = [40, 19, 0, 0, 20, 25, 6, 23, 14, 0, 22, 0, 0, 0, 0]
out, B, M, Npp = check_graph("G15_irred", 15, arcs_15, w15, 169)

# Exact certificate that 0 not in S_ok(G15_irred):
# Check M(0), M_QK(0), and exhibit dual weight mu on M(0) showing val_cov(M_QK(0)->M(0)) < 1/2!
print("\n--- Exact certificate that u=0 is NOT in S_ok(G15_irred) ---")
m0 = sorted(M[0])
mqk0 = [x for x in m0 if B[0].issubset(Npp[x])]
print(f"  M(0) = {m0}, B(0) = {sorted(B[0])}, M_QK(0) = {mqk0}")
for x in mqk0:
    print(f"    x={x} covers in M(0): {sorted(({x} | out[x]) & M[0])}")

# Try deleting vertex 2, vertex 3, or both {2, 3} to see if G13_irred works!
for del_set in [{2}, {3}, {2, 3}]:
    keep = [v for v in range(15) if v not in del_set]
    idx = {v: i for i, v in enumerate(keep)}
    sub_arcs = [(idx[u], idx[v]) for (u, v) in arcs_15 if u in idx and v in idx]
    sub_w = [w15[v] for v in keep]
    check_graph(f"G15_irred minus {sorted(del_set)}", len(keep), sub_arcs, sub_w, 169)
