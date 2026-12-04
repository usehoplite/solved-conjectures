import random
from fractions import Fraction
from exact_alpha2_fh_test import Nplus_closed, Npp_closed, all_qks_alpha2, get_blockers, simplex_max
from test_4col_rl_refutation import all_qks, all_dh_assignments, can_extend_dh

def test_single_blocker_half_cov():
    print("=== TEST 1: Single-Blocker (|B(x)|=1) Half-Coverage on M(x) via K_w ===")
    rng = random.Random(20261204)
    checked_verts = 0
    fails = 0
    min_val = Fraction(10)
    for mode in ["cb44", "cb55", "c5"]:
        for trial in range(200):
            if mode in ("cb44", "cb55"):
                n1 = 4 if mode == "cb44" else 5
                n = 2 * n1
                adj = [set() for _ in range(n)]
                for u in range(n1):
                    for v in range(u+1, n1):
                        if rng.random() < 0.5: adj[u].add(v)
                        else: adj[v].add(u)
                for u in range(n1, n):
                    for v in range(u+1, n):
                        if rng.random() < 0.5: adj[u].add(v)
                        else: adj[v].add(u)
                p = rng.uniform(0.25, 0.75)
                for u in range(n1):
                    for v in range(n1, n):
                        r = rng.random()
                        if r < p/2: adj[u].add(v)
                        elif r < p: adj[v].add(u)
            else:
                blobs = [[0,1],[2,3],[4,5],[6],[7]]
                n = 8
                adj = [set() for _ in range(n)]
                for i in range(5):
                    for a in range(len(blobs[i])):
                        for b in range(a+1, len(blobs[i])):
                            u, v = blobs[i][a], blobs[i][b]
                            if rng.random() < 0.5: adj[u].add(v)
                            else: adj[v].add(u)
                    j = (i + 2) % 5
                    for u in blobs[i]:
                        for v in blobs[j]:
                            if rng.random() < 0.5: adj[u].add(v)
                            else: adj[v].add(u)
                    j2 = (i + 1) % 5
                    for u in blobs[i]:
                        for v in blobs[j2]:
                            r = rng.random()
                            if r < 0.25: adj[u].add(v)
                            elif r < 0.5: adj[v].add(u)
            in_adj = [set() for _ in range(n)]
            for u in range(n):
                for v in adj[u]: in_adj[v].add(u)
            if any(len(in_adj[v]) == 0 for v in range(n)): continue
            # Check in-dom-free (no u!=v with N^-[u] <= N^-[v])
            if any((in_adj[u] | {u}) <= (in_adj[v] | {v}) for u in range(n) for v in range(n) if u != v):
                continue
            bl = get_blockers(n, adj)
            qks = set(all_qks_alpha2(n, adj))
            for x in range(n):
                if len(bl[x]) != 1: continue
                M_x = sorted(set(range(n)) - ({x} | adj[x] | in_adj[x]))
                if not M_x: continue
                K_w = [k for k in M_x if frozenset({x, k}) in qks]
                checked_verts += 1
                if not K_w:
                    fails += 1
                    continue
                # Solve LP: max t s.t. sum_{k in K_w} p_k = 1, forall y in M_x: sum_{k in K_w: y in N^+[k]} p_k >= t
                m = len(K_w)
                A, b = [[1]*m + [0], [-1]*m + [0]], [1, -1]
                for y in M_x:
                    row = [(-1 if (y == k or y in adj[k]) else 0) for k in K_w] + [1]
                    A.append(row); b.append(0)
                val, _ = simplex_max(A, b, [0]*m + [1])
                if val is None or val < Fraction(1, 2):
                    fails += 1
                    min_val = min(min_val, val if val is not None else Fraction(0))
                else:
                    min_val = min(min_val, val)
    print(f"Checked {checked_verts} single-blocker vertices (in-dom-free alpha<=2): fails={fails}, min_val={min_val}")

def test_connected_d16():
    print("\n=== TEST 2: Connected 16-vertex 4-Colorable 0/4 Color-Class RL Refutation ===")
    adj8 = [{7}, {0, 6}, {4}, {2}, {3}, set(), {5, 7}, {1, 2}]
    # Copy 1: 0..7, colors: 0,4->c0; 1,5->c1; 2,6->c2; 3,7->c3
    # Copy 2: 8..15, colors (swap c0 and c3): 8,12->c3; 9,13->c1; 10,14->c2; 11,15->c0
    C16 = [{0, 4, 11, 15}, {1, 5, 9, 13}, {2, 6, 10, 14}, {3, 7, 8, 12}]
    # Try adding arc 6 -> 13 (c2 -> c1, 13 is a sink in copy 2!) to make it weakly connected!
    # Wait: if 6 -> 13, 13 still has no out-arcs, so R for c2 loses 13, while copy 1 is untouched!
    adj = [set(adj8[u]) for u in range(8)] + [{v + 8 for v in adj8[u]} for u in range(8)]
    adj[6].add(13) # c2 -> c1 (weakly connects copy 1 and copy 2!)
    # Check if 0/4 colors are extendable under Theorem 3 Color-Class RL!
    from test_4col_f12_and_0of4 import bipartite_out_kernel
    def thm3_dh_single(adj, R, C1, C2, C3):
        rem = set(R)
        layers = []
        while rem:
            srcs = {u for u in rem if not any(u in adj[v] for v in rem)}
            if not srcs: break
            layers.append(srcs)
            rem -= (Nplus_closed(adj, srcs) & rem)
        c1, c2, c3 = C1 & rem, C2 & rem, C3 & rem
        def lift(K):
            K = set(K)
            for L in reversed(layers): K |= L
            return frozenset(K)
        Q12 = lift(bipartite_out_kernel(adj, c1, c2))
        Q23 = lift(bipartite_out_kernel(adj, c2, c3))
        Q31 = lift(bipartite_out_kernel(adj, c3, c1))
        qr = {}
        for r in R:
            if r in c1: qr[r] = Q12
            elif r in c2: qr[r] = Q23
            elif r in c3: qr[r] = Q31
            else: qr[r] = Q12
        return qr

    qks_D = all_qks(16, adj)
    print(f"Connected D16+arc(6->13): |Q(D)|={len(qks_D)}")
    for c in range(4):
        A = Nplus_closed(adj, C16[c])
        R = set(range(16)) - A
        others = [C16[j] & R for j in range(4) if j != c]
        qr = thm3_dh_single(adj, R, others[0], others[1], others[2])
        fixed_qt = {r: frozenset(set(Q) | (C16[c] - Nplus_closed(adj, Q))) for r, Q in qr.items()}
        ok = can_extend_dh(16, adj, qks_D, fixed_qt)
        print(f"  Color c={c}: Thm3 RL extendable = {ok}")

if __name__ == "__main__":
    test_single_blocker_half_cov()
    test_connected_d16()
