#!/usr/bin/env python3
from fractions import Fraction
import random
from probe_blocked_alpha2 import all_qks, closed_out, maximal_qk_covs, exact_fh_lp, is_alpha_le2, blocked_info

def solve_dh_py(n, max_covs):
    dom = [[i for i, m in enumerate(max_covs) if (m >> x) & 1] for x in range(n)]
    if any(not d for d in dom):
        return None
    chosen = [-1] * n
    def bt(cur_dom, cnt):
        if cnt == n:
            return [max_covs[chosen[x]] for x in range(n)]
        bx = min((x for x in range(n) if chosen[x] == -1), key=lambda x: len(cur_dom[x]))
        if not cur_dom[bx]:
            return None
        for cid in cur_dom[bx]:
            chosen[bx] = cid
            mc = max_covs[cid]
            nd = [list(d) for d in cur_dom]
            ok = True
            for y in range(n):
                if chosen[y] != -1 or ((mc >> y) & 1):
                    continue
                nd[y] = [j for j in nd[y] if (max_covs[j] >> bx) & 1]
                if not nd[y]:
                    ok = False
                    break
            if ok:
                res = bt(nd, cnt + 1)
                if res is not None:
                    return res
            chosen[bx] = -1
        return None
    return bt(dom, 0)

def build_h10_gadget(rng):
    """
    Construct n=10 alpha<=2 digraph:
      0: target blocked vertex
      1,2,3: C_3 in N+(0)  (1->2->3->1)
      4: blocker w of 0 (4->0, and 4 nonadjacent to 1,2,3! Wait: {4,1}, {4,2}, {4,3} are non-edges,
         and since 1,2,3 is a triangle, alpha({1,2,3,4}) = 2!)
      5,6,7: another C_3 or tournament in N-(0) or M(0)?
    Let's test:
      V = {0} U P={1,2,3} U W={4,5,6} (blockers/in-neighbors of 0) U M={7,8,9} (non-neighbors of 0)
    Since alpha<=2:
      - M must be a tournament (nonadjacent to 0).
      - For each w in B subset W: w nonadjacent to P={1,2,3} => since alpha<=2, w must be adjacent to ALL other vertices not in P!
        In particular, w must be adjacent to all of M and all of W\{w}!
      - To prevent {0, u} (u in M) from being a QK, make w not in N++[u]:
        so w -> u (for all u in M), and no out-neighbor of u in M U P U W beats w!
    """
    n = 10
    out = [0] * n
    P = [1, 2, 3]
    B = [4]       # blocker nonadjacent to P
    N_other = [5, 6] # other in-neighbors of 0
    M = [7, 8, 9] # M(0)

    # 0 -> P, (B U N_other) -> 0
    for p in P: out[0] |= (1 << p)
    for w in B + N_other: out[w] |= (1 << 0)

    # P is C_3: 1->2->3->1
    out[1] |= (1 << 2); out[2] |= (1 << 3); out[3] |= (1 << 1)

    # B = {4} is nonadjacent to P={1,2,3}
    # Make 4 -> M so M doesn't directly beat 4
    for u in M: out[4] |= (1 << u)
    # Make M a C_3: 7->8->9->7
    out[7] |= (1 << 8); out[8] |= (1 << 9); out[9] |= (1 << 7)

    # Connect remaining pairs to keep alpha<=2 and prevent 0 from being 1-out-covered!
    # Pairs left:
    #   (4, 5), (4, 6), (5, 6)
    #   (5, P), (6, P)
    #   (5, M), (6, M)
    #   (M, P)
    # For 4 not to be in N++[u] (u in M): we need 4 to beat anyone that u beats!
    # Or just randomize these edges!
    rem_pairs = []
    for u in range(1, n):
        for v in range(u + 1, n):
            if u in P and v in P: continue
            if u in M and v in M: continue
            if (u == 4 and v in P) or (v == 4 and u in P): continue
            if (u == 4 and v in M) or (v == 4 and u in M): continue
            rem_pairs.append((u, v))
    for u, v in rem_pairs:
        # Keep dense so alpha<=2
        if u == 4:
            # 4 vs {5,6}: must be adjacent to keep alpha<=2 (Wait: 4 is nonadj to P)
            if rng.random() < 0.7: out[v] |= (1 << u)
            else: out[u] |= (1 << v)
        elif u in P and v in M:
            # Bias P -> M so M doesn't reach 4 via P (4 has no in-neighbors in P anyway)
            if rng.random() < 0.5: out[u] |= (1 << v)
            else: out[v] |= (1 << u)
        else:
            r = rng.random()
            if r < 0.48: out[u] |= (1 << v)
            elif r < 0.96: out[v] |= (1 << u)
    if not is_alpha_le2(n, out):
        return None
    return out

def main():
    rng = random.Random(2026)
    not1_cnt = 0
    outqk_cnt = 0
    dh_fail = 0
    min_fh = Fraction(999)
    sample = None

    for _ in range(3000):
        out = build_h10_gadget(rng)
        if out is None: continue
        n = 10
        in_m = [0] * n
        for u in range(n):
            for v in range(n):
                if (out[u] >> v) & 1: in_m[v] |= (1 << u)
        if any(in_m[v] == 0 for v in range(n)): continue
        indom = False
        for w in range(n):
            for v in range(n):
                if ((out[w] >> v) & 1) and ((in_m[w] & ~in_m[v]) == 0):
                    indom = True; break
            if indom: break
        if indom: continue

        qks = all_qks(n, out)
        max_covs, cov_to_q = maximal_qk_covs(n, out)
        req0 = out[0] | 1
        cov1 = any((m & req0) == req0 for m in max_covs)
        inq0 = any((q & 1) != 0 for q in qks)
        if not cov1:
            not1_cnt += 1
            if not inq0: outqk_cnt += 1
            dh = solve_dh_py(n, max_covs)
            if dh is None:
                dh_fail += 1
                print("DH FAILURE FOUND!")
            val, mu = exact_fh_lp(n, max_covs)
            if val < min_fh: min_fh = val
            if sample is None and (not inq0 or not1_cnt <= 2):
                sample = (out, qks, max_covs, cov_to_q, dh, val, mu, inq0)

    print(f"H10-gadget trials: not_1out={not1_cnt}, outside_QK={outqk_cnt}, dh_fail={dh_fail}, min_exact_FH={min_fh}")
    if sample:
        out, qks, max_covs, cov_to_q, dh, val, mu, inq0 = sample
        n = 10
        print(f"Sample (0 in QK = {inq0}, |Q|={len(qks)}, val_FH={val}):")
        for v in range(n):
            nb = [u for u in range(n) if (out[v] >> u) & 1]
            q_dh = [u for u in range(n) if (cov_to_q[dh[v]] >> u) & 1]
            print(f"  v={v}: N+={nb}  |  DH Q_v={q_dh}")
        print("  Exact FH mu[0]:", [([u for u in range(n) if (cov_to_q[m] >> u) & 1], str(p)) for m, p in mu[0].items()])

if __name__ == "__main__":
    main()
