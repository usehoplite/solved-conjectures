import random
from fractions import Fraction
from check_k2k1_thm31 import kings, unreached, alpha_le_2, is_sf, all_qks, generate_remaining_k2k1

def test_pair_sos_alpha2():
    print("=== Testing (x,y)~p*p 0-FP SoS on random alpha<=2 digraphs ===")
    rng = random.Random(99)
    min_val = Fraction(1)
    tested = 0
    for n in [4, 5, 6, 7]:
        for _ in range(500):
            # Generate random alpha<=2 digraph (start with complete graph, remove a triangle-free set of edges)
            adj = [0] * n
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            # Remove some edges while keeping alpha<=2
            pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
            rng.shuffle(pairs)
            for u, v in pairs:
                if rng.random() < 0.35:
                    old_u, old_v = adj[u], adj[v]
                    adj[u] &= ~(1 << v)
                    adj[v] &= ~(1 << u)
                    if not alpha_le_2(n, adj):
                        adj[u], adj[v] = old_u, old_v
            # Random weights p summing to 1
            ws = [rng.randint(0, 10) for _ in range(n)]
            if sum(ws) == 0:
                ws[0] = 1
            S = sum(ws)
            p = [Fraction(w, S) for w in ws]
            # Compute E_{(x,y)~p*p}[p(N^+[Q(x,y)])]
            # where Q(x,y) = {x} if x==y or x~y, else {x, y}
            exp_cov = Fraction(0)
            for x in range(n):
                if p[x] == 0:
                    continue
                for y in range(n):
                    if p[y] == 0:
                        continue
                    if x == y or ((adj[x] >> y) & 1) or ((adj[y] >> x) & 1):
                        cov = (1 << x) | adj[x]
                    else:
                        cov = (1 << x) | (1 << y) | adj[x] | adj[y]
                    cval = sum(p[z] for z in range(n) if (cov >> z) & 1)
                    exp_cov += p[x] * p[y] * cval
            tested += 1
            if exp_cov < min_val:
                min_val = exp_cov
            if exp_cov < Fraction(1, 2):
                print(f"  COUNTEREXAMPLE! n={n}, exp_cov={exp_cov}, p={ws}")
                return
    print(f"  Tested {tested} random alpha<=2 digraphs + weights: min E[cov] = {min_val} >= 1/2! (0 failures!)")

def test_pair_sos_adversarial():
    # Specifically test C_5 of non-edges, K_{a,b} of non-edges, and extreme weights!
    print("=== Testing adversarial non-edge structures for (x,y)~p*p ===")
    # Example: a -> c, b -> c? Wait: c -> a, c -> b, a not~ b, and what if c is split into C1, C2?
    # Let's test 2000 random extreme/Dirichlet-like weights on n=5,6 with max non-edges (C5, K_{3,3}, etc.)
    rng = random.Random(777)
    # C5 of non-edges: 0~2, 2~4, 4~1, 1~3, 3~0 (non-edges: (i, i+1))
    n = 5
    adj = [0] * n
    for i in range(n):
        adj[i] |= (1 << ((i + 2) % n))
    min_val = Fraction(1)
    for _ in range(1000):
        ws = [rng.choice([0, 1, 2, 5, 20]) for _ in range(n)]
        if sum(ws) == 0:
            continue
        S = sum(ws)
        p = [Fraction(w, S) for w in ws]
        exp_cov = Fraction(0)
        for x in range(n):
            for y in range(n):
                if x == y or ((adj[x] >> y) & 1) or ((adj[y] >> x) & 1):
                    cov = (1 << x) | adj[x]
                else:
                    cov = (1 << x) | (1 << y) | adj[x] | adj[y]
                cval = sum(p[z] for z in range(n) if (cov >> z) & 1)
                exp_cov += p[x] * p[y] * cval
        if exp_cov < min_val:
            min_val = exp_cov
    print(f"  C5 of non-edges (1000 extreme weights): min E[cov] = {min_val}")

if __name__ == "__main__":
    test_pair_sos_alpha2()
    test_pair_sos_adversarial()
