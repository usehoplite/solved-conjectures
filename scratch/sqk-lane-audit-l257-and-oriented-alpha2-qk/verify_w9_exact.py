from itertools import combinations
from probe_init import decode_adj, closed_out, two_out
from inspect_w9 import is_acyclic, is_sf, is_2dicolorable, is_indep, find_qks_in_sub
from trace_w9 import find_out_kernel

def run_iter_bwd_exact(n, out, Qw):
    # Direct: U = V \ N^{++}[Qw]. If U == empty -> direct_empty.
    # M = out-kernel of D[U]. B = {q in Qw : M -> q}.
    # If B == empty -> Direct: Qw | M.
    # Else Q^(0) = (Qw \ B) | M. If N^{++}[Q^(0)] == V -> Drop.
    # Else iterate:
    #   U^(t) = V \ N^{++}[Q^(t)]
    #   Y^(t) = N^-(U^(t)) cap (N^{++}[Q^(t)] \ N^+[Q^(t)])
    #   K^(t) = out-kernel of D[Y^(t)] (if none -> no_ok)
    #   C^(t) = {q in Q^(t) : K^(t) -> q}
    #   Q^(t+1) = (Q^(t) \ C^(t)) | K^(t)
    U = set(range(n)) - two_out(out, Qw)
    if not U:
        return ("direct_empty", sorted(Qw), [])
    M = find_out_kernel(U, out)
    if M is None:
        return ("no_ok_U", sorted(U), [])
    B = {q for q in Qw if any(q in out[m] for m in M)}
    if not B:
        Q = set(Qw) | M
        assert len(two_out(out, Q)) == n and is_indep(out, Q)
        return ("direct", sorted(Q), [])
    Q = (set(Qw) - B) | M
    if len(two_out(out, Q)) == n:
        return ("drop", sorted(Q), [])
    trace = [sorted(Q)]
    seen = {tuple(sorted(Q))}
    for step in range(20):
        U_t = set(range(n)) - two_out(out, Q)
        if not U_t:
            return ("closed", sorted(Q), trace)
        c1 = closed_out(out, Q)
        c2 = two_out(out, Q)
        layer2 = c2 - c1
        Y_t = {y for y in layer2 if (out[y] & U_t)}
        # Verify every u in U_t has an in-neighbor in Y_t (Invariant I2)
        assert all(any(u in out[y] for y in Y_t) for u in U_t), "Bridge invariant failed!"
        K_t = find_out_kernel(Y_t, out)
        if K_t is None:
            return ("no_ok", sorted(Y_t), trace)
        C_t = {q for q in Q if any(q in out[k] for k in K_t)}
        Q_next = (Q - C_t) | K_t
        assert is_indep(out, Q_next)
        trace.append((sorted(U_t), sorted(Y_t), sorted(K_t), sorted(C_t), sorted(Q_next)))
        tkey = tuple(sorted(Q_next))
        if tkey in seen:
            return ("cycle", sorted(Q_next), trace)
        seen.add(tkey)
        Q = Q_next
    return ("timeout", sorted(Q), trace)

def scan_w9(name, adj):
    n, out = decode_adj(adj)
    print(f"=== Exact Bridge-with-Drop Scan: {name} ===")
    found = 0
    for rsize in range(1, n - 1):
        for R in combinations(range(n), rsize):
            Rset = set(R)
            Wset = set(range(n)) - Rset
            if not is_acyclic(Rset, out): continue
            if not is_sf(Wset, out): continue
            if not is_2dicolorable(Wset, out): continue
            qks = find_qks_in_sub(Wset, out)
            for i in range(len(qks)):
                for j in range(i + 1, len(qks)):
                    q0, q1 = set(qks[i]), set(qks[j])
                    if q0 & q1: continue
                    c0 = set(q0)
                    for u in q0: c0 |= (out[u] & Wset)
                    c1 = set(q1)
                    for u in q1: c1 |= (out[u] & Wset)
                    if (c0 | c1) != Wset: continue
                    r0 = run_iter_bwd_exact(n, out, q0)
                    r1 = run_iter_bwd_exact(n, out, q1)
                    if r0[0] in ("cycle", "no_ok") or r1[0] in ("cycle", "no_ok"):
                        found += 1
                        if found <= 3:
                            print(f"  W={sorted(Wset)}, R={sorted(Rset)}, Q0={qks[i]}, Q1={qks[j]}")
                            print(f"    Side 0: {r0[0]} -> {r0[1]} | trace={r0[2]}")
                            print(f"    Side 1: {r1[0]} -> {r1[1]} | trace={r1[2]}")
    print(f"  Total cycle/no_ok SP pairs found: {found}")

scan_w9("W_9^cyc", [6,300,80,288,3,12,182,32,2])
scan_w9("W_9^noOK", [16,384,16,320,296,15,273,16,33])
