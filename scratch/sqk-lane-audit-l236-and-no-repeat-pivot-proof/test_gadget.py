from collections import defaultdict

def is_dag(verts, arcs):
    rem = set(verts)
    in_n = {v: set() for v in verts}
    for u, v in arcs:
        if u in rem and v in rem:
            in_n[v].add(u)
    while rem:
        srcs = [v for v in rem if not (in_n[v] & rem)]
        if not srcs:
            return False
        for v in srcs:
            rem.remove(v)
    return True

def source_kernel(verts, arcs):
    rem = set(verts)
    in_n = {v: set() for v in verts}
    out_n = {v: set() for v in verts}
    for u, v in arcs:
        if u in rem and v in rem:
            in_n[v].add(u)
            out_n[u].add(v)
    K = set()
    while rem:
        srcs = {v for v in rem if not (in_n[v] & rem)}
        K |= srcs
        killed = set(srcs)
        for u in srcs:
            killed |= (out_n[u] & rem)
        rem -= killed
    return K

def run_trace(V, arcs, V1_init, batch=False, pivot_order=None):
    in_n = {v: set() for v in V}
    out_n = {v: set() for v in V}
    for u, v in arcs:
        assert u != v
        in_n[v].add(u)
        out_n[u].add(v)

    V1 = set(V1_init)
    V2 = set(V) - V1
    assert is_dag(V1, arcs), "V1 not DAG"
    assert is_dag(V2, arcs), "V2 not DAG"
    for v in V:
        assert in_n[v], f"{v} is a source!"
    for v in V1:
        assert in_n[v] & V2, f"{v} in V1 not CIC!"

    pivoted = set()
    print(f"=== {'BATCH' if batch else 'SINGLE'} TRACE (n={len(V)}, m={len(arcs)}) ===")
    for step in range(20):
        K2 = source_kernel(V2, arcs)
        nplus_V1 = set()
        for u in V1:
            nplus_V1 |= out_n[u]
        X = V2 - nplus_V1
        srcX = {v for v in X if not (in_n[v] & X)}
        B = K2 & srcX
        ret_in_X = (pivoted & V2) & X
        rep_piv = pivoted & B
        print(f"t={step}: |V1|={len(V1)} |V2|={len(V2)} B={sorted(B)} ret_in_V2={sorted(pivoted & V2)} ret_in_X={sorted(ret_in_X)} rep_piv={sorted(rep_piv)}")
        if not B:
            print("TERMINATED!")
            break
        if batch:
            piv = B
        else:
            if pivot_order and step < len(pivot_order) and pivot_order[step] in B:
                piv = {pivot_order[step]}
            else:
                piv = {sorted(B)[0]}
        S = {v for v in V1 if (in_n[v] & V2) <= piv}
        print(f"   -> pivot {sorted(piv)}, S={sorted(S)}")
        pivoted |= piv
        V1 = (V1 - S) | piv
        V2 = (V2 - piv) | S
        assert is_dag(V1, arcs) and is_dag(V2, arcs)
        for v in V1:
            assert in_n[v] & V2

# Build the explicit gadget!
# V1_0 = {w1, w2, c1, c0, p0, z, g1, g2, h0}
# V2_0 = {s, a, k0, p1, r1, rk}
V1_0 = {"w1", "w2", "c1", "c0", "p0", "z", "g1", "g2", "h0"}
V2_0 = {"s", "a", "k0", "p1", "r1", "rk"}
V = V1_0 | V2_0

arcs = [
    # s <- a
    ("a", "s"),
    # a <- {w2, k0, z}  (WAIT: z is in V1_0! If z->a, then z stays in V1 until w2 pivots,
    # so at t=2 a wouldn't be in X! So don't put z->a yet, test Conjecture A first!)
    ("w2", "a"), ("k0", "a"),
    # k0 <- {c0, w1}
    ("c0", "k0"), ("w1", "k0"),
    # w1 -> w2 in S(p1), both in-covered ONLY by p1
    ("p1", "w1"), ("p1", "w2"), ("w1", "w2"),
    # p1 <- r1 (and r1 <- {rk, g2}, rk <- h0)
    ("r1", "p1"),
    ("rk", "r1"), ("g2", "r1"),
    ("h0", "rk"),
    # c1 -> c0 in S(a), c1 -> w1 (kills w1 from K2 after a pivots!)
    ("a", "c1"), ("a", "c0"), ("c1", "c0"), ("c1", "w1"),
    # g1 -> g2 in S(k0), g1 -> rk (kills rk from K2 after k0 pivots!)
    ("k0", "g1"), ("k0", "g2"), ("g1", "g2"), ("g1", "rk"),
    # p0 in S(r1) with p0 -> p1 (kills p1 from K2 after r1 pivots!)
    # Wait: p0 is in V1_0, so if p0 -> p1 then p1 not in X^(0)!
    # Instead, put p0 -> p1? No, p1 needs to be in X^(0)!
    # Wait: if p0 -> p1 is NOT present, then after r1 pivots, p1 moves to V2 and is in K2!
    # To kill p1 from K2 without blocking p1 in X^(0), we just need p0 in V2_0 that pivots BEFORE r1,
    # OR just let p1 have r1 -> p1 and NO p0 -> p1? Wait: if p1 in K2, then w2 (which has p1->w2) is killed from K2!
    # Aha! Put r1 -> p0 -> p1 where p0 is in V2_0? No, p0 in V1_0 -> p1 blocks p1 in X^(0).
    # Solution: let p1 ALSO have an in-neighbor r2 in V2_0, and pivot r2 -> V1 BEFORE r1, with r2 -> p1!
    # Then when r1 pivots, BOTH r2 and p1? No, r2 has its own in-neighbor.
    # WAIT: why not let p1 move to V2 at step 4, and we DON'T need p1 -> w2 to be blocked if we just put
    # w2's in-neighbor in V1_0 as p1, and p1 moves to V2 at step 4, and then p1 is killed by something in V2!
    # What in V2 can kill p1? ANYTHING in V2_0 that is NOT in K2^(0), e.g., r1's own trigger g1!
    # Wait: g1 is in V1_0, moves to V2 at step 3 (k0 pivots), so g1 -> p1? No, g1 in V1_0 would block p1 in X^(0)!
    # Instead: just add a vertex q in V2_0 with q -> p1, and q is killed in K2^(0) by rk (rk -> q), and h0 -> q!
    # Wait: if q in V2_0 and q -> p1, then p1 has N^-(p1) = {r1, q}, so to kick p1 back to V2 we pivot q AND r1!
    # Wait: we don't even need p1 to be killed if we just want Conjecture A (s in X) FIRST!
    # Wait: for w2 to pivot, we DO need p1 NOT in K2!
    # Let's add a 2-step killer for p1: just let p1 NOT be in X^(0) — let p1 pivot at step 1 AFTER s?
    # No, let's just check what happens if p1 is kicked by r1, and then we add u1 in V2_0 -> p1:
    # Wait: if p0 is in V2_0, p0 -> p1, and p0 pivots at step 1 (BEFORE r1), then at step 4 when r1 pivots,
    # p0 is in V1, and if r1 -> p0 (with N^-(p0) cap V2 = {r1}), then BOTH p0 and p1 move to V2 at step 4,
    # and p0 -> p1 kills p1 from K2!!
    # WAIT A SECOND! That's SO CLEAN: p0 starts in V2_0 (not V1_0)!!
    # Wait: for p0 to move to V2 at step 4, p0 just needs N^-(p0) = {r1}!!
    # Let's check: at step 0, p0 in V2_0, N^-(p0) = {r1}. Since r1 not in K2^(0) and r1 not in X^(0),
    # p0 IS IN B^(0)!!
    # Step 0: p0 pivots to V1! (Now p0 in V1, p0 -> p1, wait: then p1 not in X^(1)!)
    # So instead: pivot p1 FIRST (step 0 or 1), THEN pivot p0 (step 2), THEN pivot r1 (step 4) kicking BOTH p0 and p1!!
    ("r1", "p0"), ("p0", "p1"),
    # CIC for h0, z
    ("rk", "h0"), ("s", "z"),
]

# Move p0 to V2_0!
V1_0.remove("p0")
V2_0.add("p0")

run_trace(V, arcs, V1_0, batch=False, pivot_order=["s", "p1", "p0", "a", "k0", "r1", "w2", "s"])
run_trace(V, arcs, V1_0, batch=True)
