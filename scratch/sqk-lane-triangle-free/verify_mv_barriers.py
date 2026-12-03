#!/usr/bin/env python3
"""Exact zero-dependency verifier for M(v) Type-1 barriers on triangle-free circulants."""
from fractions import Fraction

def make_circulant(n, S):
    out = [0] * n
    inn = [0] * n
    adj = [0] * n
    for i in range(n):
        for s in S:
            j = (i + s) % n
            out[i] |= (1 << j)
            inn[j] |= (1 << i)
            adj[i] |= (1 << j)
            adj[j] |= (1 << i)
    return out, inn, adj

def is_triangle_free(n, adj):
    for u in range(n):
        nb = adj[u]
        for v in range(u + 1, n):
            if (nb >> v) & 1:
                if nb & adj[v]:
                    return False
    return True

def is_bipartite(n, adj):
    color = [-1] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(n):
                if (adj[u] >> v) & 1:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    elif color[v] == color[u]:
                        return False
    return True

def is_strongly_connected(n, out):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = out[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                nxt ^= lsb
        if vis != (1 << n) - 1:
            return False
    return True

def closed_out(Q, out, sub):
    c = Q
    tmp = Q
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        c |= (out[u] & sub)
        tmp ^= lsb
    return c

def dist2_out(Q, out, sub):
    return closed_out(closed_out(Q, out, sub), out, sub)

def enumerate_qks(n, out, inn, adj, sub):
    verts = [v for v in range(n) if (sub >> v) & 1]
    in2 = [0] * n
    out2 = [0] * n
    for v in verts:
        i1 = (inn[v] & sub) | (1 << v)
        i2 = i1
        tmp = i1
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            i2 |= (inn[u] & sub)
            tmp ^= lsb
        in2[v] = i2
        o1 = (out[v] & sub) | (1 << v)
        o2 = o1
        tmp = o1
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            o2 |= (out[u] & sub)
            tmp ^= lsb
        out2[v] = o2

    qks = []
    def dfs(Q, rem, cov2):
        uncov = sub & ~cov2
        if uncov == 0:
            qks.append(Q)
            if rem == 0:
                return
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            nrem = rem ^ lsb
            dfs(Q | lsb, nrem & ~adj[v], cov2 | out2[v])
            dfs(Q, nrem, cov2)
            return
        best_u = -1
        best_cnt = 1000
        tmp = uncov
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            cnt = (in2[u] & rem).bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt = cnt
                best_u = u
                if cnt == 1:
                    break
            tmp ^= lsb
        cands = in2[best_u] & rem
        excl = 0
        while cands:
            lsb = cands & -cands
            v = lsb.bit_length() - 1
            dfs(Q | lsb, (rem & ~excl & ~lsb) & ~adj[v], cov2 | out2[v])
            excl |= lsb
            cands ^= lsb

    dfs(0, sub, 0)
    return qks

def mask_to_list(m):
    res = []
    while m:
        lsb = m & -m
        res.append(lsb.bit_length() - 1)
        m ^= lsb
    return res

def analyze(name, n, S):
    print(f"=== {name} ===")
    out, inn, adj = make_circulant(n, S)
    tf = is_triangle_free(n, adj)
    bip = is_bipartite(n, adj)
    sc = is_strongly_connected(n, out)
    # oriented check
    oriented = all((out[u] & inn[u]) == 0 for u in range(n))
    print(f"n={n}, S={S}, oriented={oriented}, triangle_free={tf}, bipartite={bip}, strongly_connected={sc}")
    assert oriented and tf and sc

    full = (1 << n) - 1
    M0 = full & ~(adj[0] | 1)
    print(f"|M(0)| = {M0.bit_count()}, M(0) = {mask_to_list(M0)}")
    qks = enumerate_qks(n, out, inn, adj, M0)
    bad = []
    for Qp in qks:
        S0 = Qp | 1
        d2 = dist2_out(S0, out, full)
        if d2 != full:
            uncov = full & ~d2
            co = closed_out(Qp, out, M0)
            bad.append((Qp, co, uncov))
    print(f"Total QKs of D[M(0)]: {len(qks)}, Type-1 bad: {len(bad)}")

    # Check if TWO bad QKs cover all of M(0)!
    pair_found = None
    for i in range(len(bad)):
        for j in range(i + 1, len(bad)):
            if (bad[i][1] | bad[j][1]) == M0:
                inter = bad[i][1] & bad[j][1]
                pair_found = (bad[i], bad[j], inter)
                break
        if pair_found:
            break
    if pair_found:
        (q1, c1, u1), (q2, c2, u2), inter = pair_found
        print(f"EXACT 2-QK COVER OF M(0) FOUND!")
        print(f"  Q'_1 = {mask_to_list(q1)}, N^+_M[Q'_1] = {mask_to_list(c1)}, uncovered U_0 = {mask_to_list(u1)}")
        print(f"  Q'_2 = {mask_to_list(q2)}, N^+_M[Q'_2] = {mask_to_list(c2)}, uncovered U_0 = {mask_to_list(u2)}")
        print(f"  Intersection N^+_M[Q'_1] & N^+_M[Q'_2] = {mask_to_list(inter)} (size {inter.bit_count()})")
        print(f"  => Uniform 1/2-1/2 mixture on {{Q'_1, Q'_2}} covers EVERY x in M(0) with prob >= 1/2")
        print(f"     (and strictly > 1/2 on intersection), so val_{{M(0)}}(B_0^Type1) >= 1/2!")
        # Check Repair A on Q'_1 and Q'_2!
        for idx, (Qp, co, U0) in enumerate([(q1, c1, u1), (q2, c2, u2)], 1):
            out_U0 = closed_out(U0, out, full) ^ U0
            Qpp = U0 | (Qp & ~out_U0)
            d2_pp = dist2_out(Qpp, out, full)
            cov_pp = closed_out(Qpp, out, full)
            print(f"  Repair A on Q'_{idx}: Q'' = {mask_to_list(Qpp)}, is_QK_of_D={d2_pp == full}, |N^+_D[Q'']|={cov_pp.bit_count()}/{n}, missed={mask_to_list(full & ~d2_pp)}")
    else:
        print("No 2-QK cover found (needs >= 3 QKs).")

    # Check if Repair A works on ALL bad QKs
    repair_a_ok = 0
    for Qp, co, U0 in bad:
        out_U0 = closed_out(U0, out, full) ^ U0
        Qpp = U0 | (Qp & ~out_U0)
        if dist2_out(Qpp, out, full) == full:
            repair_a_ok += 1
    print(f"Repair A produces a valid QK of D on {repair_a_ok}/{len(bad)} Type-1 bad QKs.\n")

if __name__ == "__main__":
    analyze("C_24(1, 21, 19, 9) [BIPARTITE]", 24, [1, 21, 19, 9])
    analyze("C_25(1, 4, 6, 14) [NON-BIPARTITE TRIANGLE-FREE]", 25, [1, 4, 6, 14])
