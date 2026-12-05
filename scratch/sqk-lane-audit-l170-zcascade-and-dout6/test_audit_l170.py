#!/usr/bin/env python3
"""Test the exact k=1 isolated-out-neighbor obstruction to Lane 170's Z*-Cascade."""
import itertools

def reach2(n, out_n, Q):
    r0 = set(Q)
    r1 = set().union(*(out_n[q] for q in r0)) if r0 else set()
    r2 = set().union(*(out_n[q] for q in r1)) if r1 else set()
    return r0 | r1 | r2

def is_indep(out_n, Q):
    return all(u not in out_n[x] for x in Q for u in Q)

def test_counterexample():
    n = 16
    arcs = [
        (0,1),
        (1,2),(1,3),(1,4),(1,5),
        (2,6),
        (3,0),(4,0),(5,0),
        (6,7),(6,8),(6,9),
        (7,10),(8,11),(9,12),
        (10,1),(11,1),(12,1),
        (13,14),(14,15),(15,13),
        (13,0),(14,0),(15,0),
    ]
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v_ in arcs:
        assert u != v_
        assert (v_, u) not in arcs, f"digon {(u, v_)}"
        out_n[u].add(v_)
        in_n[v_].add(u)
    assert all(len(in_n[u]) >= 1 for u in range(n))
    assert all(len(out_n[u]) >= 1 for u in range(n))

    v = 0
    Npv = {v} | out_n[v]
    H0 = set(range(n)) - Npv
    S_init_v = {u for u in H0 if in_n[u] <= Npv}
    U_v = {u for u in H0 if any(s in in_n[u] for s in S_init_v)}
    R1 = H0 - S_init_v - U_v

    s1 = 2
    Nps1 = {s1} | out_n[s1]
    S_init_s1 = {u for u in set(range(n)) - Nps1 if in_n[u] <= Nps1}
    Z_star = S_init_s1 & R1
    R2 = R1 - Z_star

    print(f"n={n} (even), oriented, source-free, sink-free")
    print(f"S_init(v)={sorted(S_init_v)}, U(v)={sorted(U_v)}, |R1|={len(R1)}")
    print(f"S_init(s1)={sorted(S_init_s1)}, Z*={sorted(Z_star)}, R2={sorted(R2)}")

    best_lift = None
    for r in range(len(R1) + 1):
        for sub in itertools.combinations(sorted(R1), r):
            Q = S_init_v | set(sub)
            if is_indep(out_n, Q) and len(reach2(n, out_n, Q)) == n:
                best_lift = (len(Q), sorted(Q))
                break
        if best_lift:
            break

    print(f"Best QK of form S_init(v) u sub(R1): |Q|={best_lift[0]}, Q={best_lift[1]}")
    lhs = 2 * best_lift[0]
    claimed_with_Rsf_exact = 2 * len(S_init_v) + (len(R1) - 3) - len(Z_star) + 2
    claimed_general = 2 * len(S_init_v) + len(R1) - len(Z_star)
    print(f"Actual min 2|Q| (containing S_init(v)) = {lhs}")
    print(f"Lane 170 claimed <= 2|S_init(v)| + |R1| - |Z*| = {claimed_general}  --> VIOLATED ({lhs} > {claimed_general})!")
    print(f"Even with exact 2|Q_R|=2: claimed <= {claimed_with_Rsf_exact}  --> VIOLATED ({lhs} > {claimed_with_Rsf_exact})!")

    Q_naive = S_init_v | {13}
    uncov = set(range(n)) - reach2(n, out_n, Q_naive)
    print(f"Naive Z*-dropped Q={sorted(Q_naive)} leaves UNCOVERED vertices: {sorted(uncov)}!")

if __name__ == "__main__":
    test_counterexample()
