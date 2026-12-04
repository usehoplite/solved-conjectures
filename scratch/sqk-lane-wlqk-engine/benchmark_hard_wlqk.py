"""Exact Fraction WLQK benchmark on hard non-4-colorable alpha<=3, 5-colorable, and SA digraphs."""
import random
from fractions import Fraction
from wlqk_exact import (
    find_all_qks,
    closed_out_mask,
    solve_wlqk_exact,
    is_source_free,
    is_indom_free,
    alpha_number,
    blockers_of,
    in_neighbors,
    build_qk_game,
    max_wlqk_over_all_skew_opt,
)


def make_paley_tournament(p):
    qr = {(x * x) % p for x in range(1, p)}
    adj = [0] * p
    for u in range(p):
        for v in range(p):
            if u != v and ((v - u) % p) in qr:
                adj[u] |= (1 << v)
    return adj


def make_c5_strong_k2(seed=0):
    """C_5 strong product K_2 (10 vertices, alpha=2, chi=5!)."""
    rng = random.Random(seed)
    n = 10
    # Vertices (i, a) for i in 0..4, a in 0..1 -> idx = 2*i + a
    # Adjacent iff i == j (a != b) or (i - j) % 5 in {1, 4}
    adj = [0] * n
    for u in range(n):
        i, a = divmod(u, 2)
        for v in range(u + 1, n):
            j, b = divmod(v, 2)
            if i == j or (i - j) % 5 in (1, 4):
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
    return adj


def make_paley13_orientation(seed=0):
    """Random orientation of the undirected Paley(13) graph (n=13, alpha=3, chi=5!)."""
    rng = random.Random(seed)
    p = 13
    qr = {(x * x) % p for x in range(1, p)}  # {1, 3, 4, 9, 10, 12}
    adj = [0] * p
    for u in range(p):
        for v in range(u + 1, p):
            if ((v - u) % p) in qr:
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
    return adj


def make_ramsey_r34_9(seed=0):
    """
    9-vertex graph with alpha=3 (complement of K_4-free 9-vertex graph with omega=3).
    Specifically, complement of C_9^+ where non-edges are circulant(9, {1, 3})?
    Check: diff {1, 3} in Z_9 has triangles (0,3,6), no K_4 (since 0,1,3,4 has 0-4 diff 4 not in {1,3}).
    So complement G has non-edges diff {1, 3} -> alpha(G) = 3!
    """
    rng = random.Random(seed)
    n = 9
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            d = min((v - u) % n, (u - v) % n)
            if d not in (1, 3):
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
    return adj


def make_k22221_star(seed=0):
    """Complete 5-partite K_{2,2,2,2,1} (9 vertices, alpha=2, chi=5)."""
    rng = random.Random(seed)
    n = 9
    parts = [0, 0, 1, 1, 2, 2, 3, 3, 4]
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if parts[u] != parts[v]:
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
    return adj


def main():
    print("=== Exact Fraction WLQK Benchmark on Hard Non-4-Colorable Families ===")
    families = [
        ("Paley_7", [(7, make_paley_tournament(7))]),
        ("C5_box_K2 (n=10, chi=5)", [(10, make_c5_strong_k2(s)) for s in range(15)]),
        ("Ramsey9 (n=9, alpha=3)", [(9, make_ramsey_r34_9(s)) for s in range(15)]),
        ("K_{2,2,2,2,1} (n=9, chi=5)", [(9, make_k22221_star(s)) for s in range(15)]),
        ("Paley13_orient (n=13, alpha=3, chi=5)", [(13, make_paley13_orientation(s)) for s in range(10)]),
    ]
    for label, graphs in families:
        min_val = Fraction(1)
        max_val = Fraction(0)
        alphas = set()
        sfi_cnt = 0
        for n, adj in graphs:
            a = alpha_number(n, adj)
            alphas.add(a)
            qks = find_all_qks(n, adj)
            if len(qks) > 120:
                continue
            val, mu, w, _ = solve_wlqk_exact(n, adj)
            if val < min_val:
                min_val = val
            if val > max_val:
                max_val = val
            if is_source_free(n, adj) and is_indom_free(n, adj):
                sfi_cnt += 1
        print(
            f"  {label:38s}: alpha={sorted(alphas)}, sf+indom={sfi_cnt}/{len(graphs)}, "
            f"val_WLQK in [{min_val} ({float(min_val):.4f}), {max_val} ({float(max_val):.4f})]"
        )

    print("\n=== Finding sf=True, indom=True ALL-opt-pi counterexamples for G2 and G3 ===")
    rng = random.Random(777)
    found = {}
    for n in [5, 6, 7]:
        for trial in range(1200):
            if len(found) == 2:
                break
            adj = [0] * n
            p = rng.uniform(0.45, 0.85)
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < p:
                        if rng.random() < 0.5:
                            adj[u] |= (1 << v)
                        else:
                            adj[v] |= (1 << u)
            if not is_source_free(n, adj) or not is_indom_free(n, adj):
                continue
            qks = find_all_qks(n, adj)
            if not qks or len(qks) > 25:
                continue
            for kind in ["G2", "G3"]:
                if kind in found:
                    continue
                A = build_qk_game(n, adj, qks, kind)
                t, _, _ = max_wlqk_over_all_skew_opt(n, adj, qks, A)
                if t < Fraction(1, 2):
                    found[kind] = (n, adj, t, len(qks))
                    print(f"  [{kind}] sf+indom ALL-OPT FAIL: n={n}, |Q|={len(qks)}, max_over_all_opt={t}, adj={adj}")


if __name__ == "__main__":
    main()
