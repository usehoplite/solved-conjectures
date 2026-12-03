#!/usr/bin/env python3
"""
Detailed 2-ball audit (ALL vertices of Y, not just Y_{i..t/2}) and Cross-Layer QK
test on D_collapse^{iter}(p, s=6).
"""
from verify_reverse_lifting import (
    make_D_collapse_iter,
    verify_digraph_basic,
    is_independent,
    is_qk,
    closed_out_nbr,
    greedy_qk,
)


def audit_full_2balls_and_crosslayer():
    for p in [2, 3]:
        s = 6
        n, d, t, m, b, out_adj, Q_layers, Y_layers = make_D_collapse_iter(p, s=s)
        in_adj, _, _ = verify_digraph_basic(n, out_adj, require_oriented=True, require_regular_d=d)
        print(f"=== D_collapse^{{iter}}(p={p}, s={s}): n={n}, d={d}, t={t}, m={m} ===")

        rem = set(range(n))
        for i in range(t):
            Qi = Q_layers[i]
            if i in (0, 1, t // 2 - 1):
                def ball_sz(w):
                    in1 = in_adj[w] & rem
                    ball = {w} | in1
                    for u in in1:
                        ball |= (in_adj[u] & rem)
                    return len(ball)

                max_Qi = max(ball_sz(q) for q in Qi)
                min_Q_later = min(ball_sz(q) for j in range(i + 1, t) for q in Q_layers[j])
                # Check ALL layers Y_j (j = i .. t-1), sampling 10 per layer for p=3 or all for p=2
                layer_mins = []
                for j in range(i, t):
                    Ys = sorted(Y_layers[j])
                    sample = Ys if p == 2 else Ys[::12]
                    layer_mins.append((j, min(ball_sz(y) for y in sample)))
                min_Y_all = min(val for _, val in layer_mins)
                worst_layer = min(layer_mins, key=lambda kv: kv[1])
                print(
                    f"  Step i={i}: |D_i|={len(rem)}, max|N^{{--}}[Q_i]|={max_Qi} ({max_Qi/d:.2f}d), "
                    f"min|N^{{--}}[Q_{{>i}}]|={min_Q_later} ({min_Q_later/len(rem):.3f}|D_i|), "
                    f"min|N^{{--}}[ALL Y]|={min_Y_all} ({min_Y_all/len(rem):.3f}|D_i|, worst at Y_{worst_layer[0]})"
                )
            rem = rem - (Qi | Y_layers[i])

        # Test Cross-Layer Independent Set from U = union Q_i:
        # Pick 1 vertex from Q_r cap S_r for r = 0 .. p-1!
        Q_cross = set()
        for r in range(p):
            # q_id(i, a) = i * m + a
            Q_cross.add(r * m + r * s)
        assert is_independent(Q_cross, out_adj), "Q_cross not independent!"
        cov_cross = closed_out_nbr(Q_cross, out_adj)
        # Extend Q_cross to a full QK of D by taking W = V \ N^{pm}[Q_cross]:
        in_cross = set(Q_cross)
        for q in Q_cross:
            in_cross |= in_adj[q]
        W_cross = set(range(n)) - (cov_cross | in_cross)
        Q_cross_ext = Q_cross | greedy_qk(out_adj, W_cross)
        is_valid_qk = is_qk(Q_cross_ext, out_adj)
        cov_ext = len(closed_out_nbr(Q_cross_ext, out_adj))
        print(
            f"  Cross-Layer Q_cross (size {len(Q_cross)}): |N^+_D[Q_cross]|={len(cov_cross)} ({len(cov_cross)/n:.3f}n), "
            f"extended QK valid={is_valid_qk}, |N^+_D[Q_cross_ext]|={cov_ext} ({cov_ext/n:.3f}n)"
        )


if __name__ == "__main__":
    audit_full_2balls_and_crosslayer()
