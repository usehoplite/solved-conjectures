"""Find exact ALL-opt-pi refutations for G1..G5 and inspect hardest SA alpha<=3 digraphs."""
import random
from fractions import Fraction
from wlqk_exact import (
    find_all_qks,
    build_qk_game,
    solve_wlqk_exact,
    max_wlqk_over_all_skew_opt,
    is_source_free,
    is_indom_free,
    alpha_number,
    blockers_of,
    in_neighbors,
)


def main():
    print("=== 1. Searching for ALL-opt-pi counterexamples for G2, G3, G4, G5 ===")
    rng = random.Random(2026)
    found = {}
    for n in [4, 5, 6, 7]:
        for trial in range(500):
            if len(found) == 4:
                break
            adj = [0] * n
            p = rng.uniform(0.35, 0.85)
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < p:
                        if rng.random() < 0.5:
                            adj[u] |= (1 << v)
                        else:
                            adj[v] |= (1 << u)
            qks = find_all_qks(n, adj)
            if not qks or len(qks) > 25:
                continue
            for kind in ["G2", "G3", "G4", "G5"]:
                if kind in found:
                    continue
                A = build_qk_game(n, adj, qks, kind)
                t, _, _ = max_wlqk_over_all_skew_opt(n, adj, qks, A)
                if t < Fraction(1, 2):
                    found[kind] = (n, adj, t, len(qks), is_source_free(n, adj), is_indom_free(n, adj))
                    print(
                        f"  [{kind}] ALL-OPT FAIL: n={n}, |Q|={len(qks)}, max_over_all_opt={t}, "
                        f"sf={is_source_free(n, adj)}, indom={is_indom_free(n, adj)}, adj={adj}"
                    )
    for kind in ["G2", "G3", "G4", "G5"]:
        if kind not in found:
            print(f"  [{kind}] none found yet")

    print("\n=== 2. Exact inspection of hardest alpha<=3 SA digraphs ===")
    hard_list = [
        ("alpha3_n8_SA", 8, [28, 145, 42, 98, 140, 145, 149, 9]),
        ("alpha3_n9_SA", 9, [206, 476, 192, 52, 69, 471, 264, 64, 13]),
        ("alpha2_n8_SA", 8, [8, 176, 194, 16, 193, 21, 35, 97]),
        ("G1_n8_sf_indom", 8, [64, 12, 24, 32, 11, 215, 128, 1]),
    ]
    for name, n, adj in hard_list:
        val, mu, w, qks = solve_wlqk_exact(n, adj)
        in_adj = in_neighbors(n, adj)
        wbal = []
        for x in range(n):
            wp = sum(w[v] for v in range(n) if (adj[x] >> v) & 1)
            wm = sum(w[v] for v in range(n) if (in_adj[x] >> v) & 1)
            if wp >= wm:
                B = blockers_of(n, adj, x)
                wbal.append((x, str(w[x]), B.bit_count()))
        print(
            f"  {name:15s}: n={n}, alpha={alpha_number(n, adj)}, sf={is_source_free(n, adj)}, "
            f"indom={is_indom_free(n, adj)}, |Q|={len(qks)}, val={val}"
        )
        print(f"    w* = {[str(x) for x in w]}")
        print(f"    w*-balanced (x, w[x], |B(x)|): {wbal}")


if __name__ == "__main__":
    main()
