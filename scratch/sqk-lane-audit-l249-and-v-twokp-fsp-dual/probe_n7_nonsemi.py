import random
from fractions import Fraction
from explore import all_qks, is_sf, solve_fsp_exact
from probe_structure import has_strong_p, is_two_kp

def make_p7():
    adj = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            adj[i] |= (1 << ((i + d) % 7))
    return adj

def test_p7_minus_edges():
    print("=== Testing P_7 minus 1, 2, 3 edges ===")
    p7 = make_p7()
    # Remove 1 edge (0 -> 1) -> non-edge {0, 1}
    adj1 = list(p7)
    adj1[0] &= ~(1 << 1)
    tkp1, part1 = is_two_kp(7, adj1)
    sp1, pair1 = has_strong_p(7, adj1)
    t1, _ = solve_fsp_exact(7, adj1)
    print(f"P_7 - (0->1): Two-KP={tkp1} (part={part1}), Strong-P={sp1} (pair={pair1}), FSP t={t1}")

    # Test ALL 456 tournaments on 7 vertices? Or random dense non-semi n=7
    # Wait: test P_7 with 1 edge reversed or 1 digon added
    adj_dig = list(p7)
    adj_dig[1] |= (1 << 0)
    tkp_d, part_d = is_two_kp(7, adj_dig)
    sp_d, pair_d = has_strong_p(7, adj_dig)
    print(f"P_7 + (1->0) [digon]: Two-KP={tkp_d}, Strong-P={sp_d}")

def test_random_nonsemi_n7():
    print("\n=== Testing 3000 dense non-semicomplete n=7 SF digraphs (missing 1..4 edges from tournaments) ===")
    rng = random.Random(12345)
    non_2kp = 0
    non_sp = 0
    for trial in range(3000):
        # Start from a random tournament (or P_7-like tournament) and delete 1..3 edges
        adj = [0] * 7
        if trial < 1000:
            adj = make_p7()
            # randomly flip 0..2 edges and delete 1..3 edges
            for _ in range(rng.randint(0, 2)):
                u, v = rng.sample(range(7), 2)
                if (adj[u] >> v) & 1:
                    adj[u] &= ~(1 << v)
                    adj[v] |= (1 << u)
            for _ in range(rng.randint(1, 3)):
                u, v = rng.sample(range(7), 2)
                adj[u] &= ~(1 << v)
                adj[v] &= ~(1 << u)
        else:
            for i in range(7):
                for j in range(i + 1, 7):
                    if rng.random() < 0.5:
                        adj[i] |= (1 << j)
                    else:
                        adj[j] |= (1 << i)
            # Add some random digons optionally
            if trial >= 2000:
                for _ in range(rng.randint(1, 3)):
                    u, v = rng.sample(range(7), 2)
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
            # Delete 1..4 edges so non-semicomplete
            for _ in range(rng.randint(1, 4)):
                u, v = rng.sample(range(7), 2)
                adj[u] &= ~(1 << v)
                adj[v] &= ~(1 << u)
        if not is_sf(7, adj):
            continue
        # Ensure non-semicomplete
        if all(((adj[i] >> j) & 1) or ((adj[j] >> i) & 1) for i in range(7) for j in range(i+1, 7)):
            continue
        tkp, _ = is_two_kp(7, adj)
        if not tkp:
            non_2kp += 1
            sp, _ = has_strong_p(7, adj)
            if not sp:
                non_sp += 1
                t, sol = solve_fsp_exact(7, adj)
                print(f"  FOUND non-semi non-2KP non-SP n=7! t_opt={t}, adj={adj}")
            elif non_2kp <= 3:
                print(f"  Found non-semi non-2KP (but SP=True) n=7: adj={adj}")
    print(f"Out of 3000 dense non-semi n=7: non_2kp={non_2kp}, non_sp={non_sp}")

if __name__ == '__main__':
    test_p7_minus_edges()
    test_random_nonsemi_n7()
