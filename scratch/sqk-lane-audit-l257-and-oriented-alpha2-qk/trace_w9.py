from itertools import combinations
from probe_init import decode_adj, closed_out, two_out
from inspect_w9 import is_acyclic, is_sf, is_2dicolorable, is_indep, find_qks_in_sub

def find_out_kernel(verts, out):
    # Out-kernel K of D[verts]: independent set K s.t. verts <= N^+_{verts}[K]
    verts = sorted(verts)
    vset = set(verts)
    for r in range(1, len(verts) + 1):
        for comb in combinations(verts, r):
            if not is_indep(out, comb):
                continue
            c1 = set(comb)
            for u in comb:
                c1 |= (out[u] & vset)
            if c1 == vset:
                return set(comb)
    return None

def run_iter_bwd(n, out, Qw, Rset):
    # Given Qw (QK of D[W]) and Rset = V \ W (acyclic):
    # U = V \ N^{++}_D[Qw] subset Rset.
    # M = unique out-kernel of D[U].
    # B = {q in Qw : M -> q} = blocked vertices in Qw.
    # Direct: if B == empty, Q = Qw | M.
    # Drop: if B != empty, let Q_drop = (Qw \ B) | M. If Q_drop is QK, done!
    # Iterated Y-Bridge-with-Drop:
    #   Start with Q^(0) = (Qw \ B) | M.
    #   At step t: Y^(t) = V \ N^{++}_D[Q^(t)].
    #   If Y^(t) == empty: closed!
    #   Find out-kernel K^(t) of D[Y^(t)]. If none: "no_ok", return Y^(t)!
    #   Conflict set C^(t) = {q in Q^(t) : K^(t) -> q} (note: no q -> K^(t) since K^(t) subset Y^(t) = V \ N^{++}[Q^(t)]!).
    #   Next Q^(t+1) = (Q^(t) \ C^(t)) | K^(t).
    U = set(range(n)) - two_out(out, Qw)
    if not U:
        return ("direct_empty", sorted(Qw), [])
    M = find_out_kernel(U, out)
    assert M is not None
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
        Y = set(range(n)) - two_out(out, Q)
        if not Y:
            return ("closed", sorted(Q), trace)
        K = find_out_kernel(Y, out)
        if K is None:
            return ("no_ok", sorted(Y), trace)
        C = {q for q in Q if any(q in out[k] for k in K)}
        Q_next = (Q - C) | K
        assert is_indep(out, Q_next)
        tkey = tuple(sorted(Q_next))
        trace.append((sorted(Y), sorted(K), sorted(C), sorted(Q_next)))
        if tkey in seen:
            return ("cycle", sorted(Q_next), trace)
        seen.add(tkey)
        Q = Q_next
    return ("timeout", sorted(Q), trace)

def scan_all_sfw(name, adj):
    n, out = decode_adj(adj)
    print(f"=== Scanning {name} ===")
    hits = []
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
                    r0 = run_iter_bwd(n, out, q0, Rset)
                    r1 = run_iter_bwd(n, out, q1, Rset)
                    if r0[0] in ("cycle", "no_ok") or r1[0] in ("cycle", "no_ok"):
                        hits.append((sorted(Wset), sorted(Rset), qks[i], qks[j], r0, r1))
    print(f"  Found {len(hits)} cycle/no_ok SP configurations.")
    for h in hits[:5]:
        W, R, q0, q1, r0, r1 = h
        print(f"  W={W}, R={R}, Q0={q0}, Q1={q1}")
        print(f"    Side 0: {r0[0]} -> {r0[1]} | trace={r0[2]}")
        print(f"    Side 1: {r1[0]} -> {r1[1]} | trace={r1[2]}")

scan_all_sfw("W_9^cyc", [6,300,80,288,3,12,182,32,2])
scan_all_sfw("W_9^noOK", [16,384,16,320,296,15,273,16,33])
