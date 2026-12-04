#!/usr/bin/env python3
"""Find and dissect hard blocked co-bipartite digraphs with vertices outside union(Q(D))."""
from fractions import Fraction
import random
from exact_dual_lp import get_qks, qk_cov1, blockers, solve_fh_exact

def is_indom_free(n, out_m, in_m):
    for u in range(n):
        nu = in_m[u] | (1 << u)
        for v in range(n):
            if u == v: continue
            nv = in_m[v] | (1 << v)
            if (nu & nv) == nu:
                return False
    return True

def mask_to_list(m, n):
    return [i for i in range(n) if (m >> i) & 1]

def find_hard_cobip(k=4, trials=4000, req_indom=True):
    rng = random.Random(2026)
    n = 2 * k
    found = []
    for t in range(trials):
        out_m = [0] * n; in_m = [0] * n
        arcs = []
        for a, b in [(0, k), (k, n)]:
            for i in range(a, b):
                for j in range(i + 1, b):
                    if rng.random() < 0.5:
                        arcs.append((i, j))
                    else:
                        arcs.append((j, i))
        p_cross = 0.40 + 0.45 * (t % 5) / 4.0
        for i in range(k):
            for j in range(k, n):
                r = rng.random()
                if r < p_cross / 2:
                    arcs.append((i, j))
                elif r < p_cross:
                    arcs.append((j, i))
        for u, v in arcs:
            out_m[u] |= (1 << v); in_m[v] |= (1 << u)
        if any(in_m[x] == 0 for x in range(n)):
            continue
        if req_indom and not is_indom_free(n, out_m, in_m):
            continue
        qks = get_qks(n, out_m, in_m)
        union_q = 0
        for q in qks:
            union_q |= q
        outside = [x for x in range(n) if not ((union_q >> x) & 1)]
        if not outside:
            continue
        # Check if any outside vertex has opposite-side blockers
        has_opp = False
        for x in outside:
            bx = blockers(x, out_m, in_m)
            side_x = 0 if x < k else 1
            for w in mask_to_list(bx, n):
                if (0 if w < k else 1) != side_x:
                    has_opp = True
        if has_opp:
            covs = [qk_cov1(q, out_m) for q in qks]
            q1 = [[c for c in covs if (c >> x) & 1] for x in range(n)]
            cx = []
            for x in range(n):
                bx = blockers(x, out_m, in_m)
                cx.append([c for q, c in zip(qks, covs) if ((q >> x) & 1) or (q & bx)])
            val_q1, mu_q1, W_q1 = solve_fh_exact(n, q1)
            val_cx, mu_cx, W_cx = solve_fh_exact(n, cx)
            found.append((val_cx, val_q1, len(outside), outside, n, arcs, qks, out_m, in_m, mu_cx, W_cx))
            if len(found) >= 15:
                break
    found.sort(key=lambda x: (x[0], -x[2]))
    print(f"Found {len(found)} co-bip({k},{k}) (req_indom={req_indom}) with outside-union-Q vertices + opp-side blockers:")
    for idx, (vcx, vq1, nout, outside, n, arcs, qks, out_m, in_m, mu_cx, W_cx) in enumerate(found[:2]):
        print(f"\n--- Witness #{idx+1}: val_Q1={vq1}, val_Cx={vcx}, |Q|={len(qks)}, outside={outside} ---")
        print("  QKs:", [mask_to_list(q, n) for q in qks])
        for x in range(n):
            bx = mask_to_list(blockers(x, out_m, in_m), n)
            side = "S1" if x < k else "S2"
            in_q = "IN" if any((q >> x) & 1 for q in qks) else "OUT"
            # Show which QKs are used in mu_cx[x]
            used = []
            for cov, prob in mu_cx[x].items():
                # find matching QK in C_x
                bx_m = blockers(x, out_m, in_m)
                qs = [mask_to_list(q, n) for q in qks if qk_cov1(q, out_m) == cov and (((q >> x) & 1) or (q & bx_m))]
                used.append(f"{qs[0]}:{prob}")
            print(f"  v={x}({side},{in_q}): B={bx} out={mask_to_list(out_m[x], n)} | mu_cx={', '.join(used)}")
        nz = [(i, j, W_cx[i][j]) for i in range(n) for j in range(i + 1, n) if W_cx[i][j] > 0]
        print("  Dual W*_Cx:", ", ".join(f"({i},{j}):{w}" for i, j, w in nz))

if __name__ == "__main__":
    find_hard_cobip(4, 3000, req_indom=False)
    find_hard_cobip(5, 4000, req_indom=True)
