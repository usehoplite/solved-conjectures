import random
from test_targets23 import classify_hierarchy, has_out_kernel

def main():
    rng = random.Random(2709)
    # Try n=9 and n=10 tournaments with V1={0..4} (0->1..4, {1..4} OK-free 4-tourn) and V2={5..n-1} (5->6..n-1)
    for n in (9, 10):
        for trial in range(500):
            adj = [0] * n
            s = n // 2
            # V1: 0 -> 1..s-1; make {1..s-1} OK-free
            for v in range(1, s):
                adj[0] |= (1 << v)
            # V2: s -> s+1..n-1
            for v in range(s + 1, n):
                adj[s] |= (1 << v)
            # Fill rest as tournament
            for u in range(n):
                for v in range(u + 1, n):
                    if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                        continue
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
                continue
            # Fast check: since it's a tournament (alpha=1), in 2A iff exists v with V\N^+[v] having an OK!
            full = (1 << n) - 1
            in_2a = False
            for v in range(n):
                rem = full ^ ((1 << v) | adj[v])
                if has_out_kernel(n, adj, rem):
                    in_2a = True
                    break
            if not in_2a:
                ok, iok, c2c, c2a, c2b = classify_hierarchy(n, adj)
                print(f"FOUND {n}v tournament in 2B \\ 2A! hier={(ok, iok, c2c, c2a, c2b)}")
                print("adj =", adj)
                return

if __name__ == "__main__":
    main()
