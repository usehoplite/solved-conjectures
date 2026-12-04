"""Initial exact-rational test of Targets 1, 2, 3 on key digraphs and small random samples."""
import random
from fractions import Fraction
from wlqk_exact import (
    find_all_qks,
    closed_out_mask,
    alpha_number,
    solve_wlqk_exact,
    build_qk_game,
    max_wlqk_over_skew_opt,
)


def make_paley(p):
    qr = {(x * x) % p for x in range(1, p)}
    adj = [0] * p
    for u in range(p):
        for v in range(p):
            if u != v and ((v - u) % p) in qr:
                adj[u] |= (1 << v)
    return adj


def make_circulant(n, shifts):
    adj = [0] * n
    for u in range(n):
        for s in shifts:
            v = (u + s) % n
            if v != u:
                adj[u] |= (1 << v)
    return adj


def make_alpha3_10v(seed=0):
    rng = random.Random(seed)
    n = 10
    non_edges = [(0,1),(1,2),(0,2), (3,4),(4,5),(3,5), (6,7),(7,8),(6,8), (0,9),(3,9),(6,9)]
    ne_set = {(min(u, v), max(u, v)) for u, v in non_edges}
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in ne_set:
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
    return adj


def test_games_on_small():
    print("=== Testing QK-vs-QK Skew Games G1..G5 on small oriented/digraphs ===")
    rng = random.Random(42)
    games = ["G1", "G2", "G3", "G4", "G5"]
    fails = {g: None for g in games}

    for n in [4, 5, 6, 7]:
        for trial in range(150):
            adj = [0] * n
            p = rng.uniform(0.3, 0.8)
            digon_p = rng.choice([0.0, 0.0, 0.15])
            for u in range(n):
                for v in range(u + 1, n):
                    r = rng.random()
                    if r < p:
                        if rng.random() < digon_p:
                            adj[u] |= (1 << v)
                            adj[v] |= (1 << u)
                        elif rng.random() < 0.5:
                            adj[u] |= (1 << v)
                        else:
                            adj[v] |= (1 << u)
            qks = find_all_qks(n, adj)
            if len(qks) > 40:
                continue
            for g in games:
                if fails[g] is not None:
                    continue
                A = build_qk_game(n, adj, qks, g)
                min_cov, pi = max_wlqk_over_skew_opt(n, adj, qks, A)
                if min_cov < Fraction(1, 2):
                    fails[g] = (n, adj, min_cov, len(qks))
                    print(f"  [{g}] FAIL at n={n}, |Q|={len(qks)}, min_cov={min_cov}, adj={adj}")

    for g in games:
        if fails[g] is None:
            print(f"  [{g}] 0 fails so far on n=4..7 random digraphs!")


def test_named_hard():
    print("\n=== Exact val_WLQK and Skew Games on named hard digraphs ===")
    named = [
        ("C5", 5, make_circulant(5, [1])),
        ("Paley_7", 7, make_paley(7)),
        ("C7(1,2)", 7, make_circulant(7, [1, 2])),
        ("C9(1,4)", 9, make_circulant(9, [1, 4])),
        ("alpha3_10v_s0", 10, make_alpha3_10v(0)),
        ("alpha3_10v_s1", 10, make_alpha3_10v(1)),
    ]
    for name, n, adj in named:
        a = alpha_number(n, adj)
        val, mu, w, qks = solve_wlqk_exact(n, adj)
        print(f"  {name:15s}: n={n}, alpha={a}, |Q|={len(qks):3d}, val_WLQK={val} ({float(val):.4f})")
        for g in ["G1", "G2", "G3", "G5"]:
            if len(qks) <= 50:
                A = build_qk_game(n, adj, qks, g)
                mc, _ = max_wlqk_over_skew_opt(n, adj, qks, A)
                print(f"      {g}: min_cov={mc} ({float(mc):.4f})")


if __name__ == "__main__":
    test_games_on_small()
    test_named_hard()
