from fractions import Fraction
import random

def check_lemma35_random(trials=300):
    rng = random.Random(77)
    fails = 0
    for t in range(trials):
        n0 = rng.randint(3, 8)
        n = n0 + 3 # last 3 are sinks T = {n0, n0+1, n0+2}
        # Build alpha <= 3 digraph with T as 3 sinks:
        # First assign each core vertex u in 0..n0-1 a non-empty subset of T
        out = [0]*n
        # Ensure each sink has at least one in-neighbor
        for i in range(3):
            out[i % n0] |= (1 << (n0 + i))
        for u in range(n0):
            if (out[u] >> n0) == 0:
                out[u] |= (1 << (n0 + rng.randint(0, 2)))
            for i in range(3):
                if rng.random() < 0.25:
                    out[u] |= (1 << (n0 + i))
        # Ensure B_i are semicomplete, and random edges elsewhere until alpha <= 3
        for u in range(n0):
            for v in range(u+1, n0):
                # check if u, v share no sink? No, if u, v are both missing 2 common sinks, they must be adjacent
                # Even simpler: just add random edges, then fix any IS of size 4
                r = rng.random()
                if r < 0.35: out[u] |= (1 << v)
                elif r < 0.7: out[v] |= (1 << u)
                elif r < 0.8: out[u] |= (1 << v); out[v] |= (1 << u)
        # Fix source-free on core
        for u in range(n0):
            has_in = any((out[x] >> u) & 1 for x in range(n0))
            if not has_in:
                x = (u + 1) % n0
                out[x] |= (1 << u)
        # Fix any IS of size 4
        while True:
            adj = [out[i] | (1 << i) for i in range(n)]
            for i in range(n):
                for j in range(n):
                    if (out[i] >> j) & 1: adj[j] |= (1 << i)
            found = None
            for a in range(n):
                for b in range(a+1, n):
                    if (adj[a] >> b) & 1: continue
                    for c in range(b+1, n):
                        if ((adj[a] | adj[b]) >> c) & 1: continue
                        for d in range(c+1, n):
                            if ((adj[a] | adj[b] | adj[c]) >> d) & 1: continue
                            found = (a, b, c, d)
                            break
                        if found: break
                    if found: break
                if found: break
            if not found: break
            # pick two core vertices in found (at least one must be core, actually if 3 are sinks, wait - T is only 3, so at least 1 core; if 2 core, add arc between them)
            cores = [x for x in found if x < n0]
            if len(cores) >= 2:
                out[cores[0]] |= (1 << cores[1])
            else:
                # 1 core and 3 sinks: add arc from core to a sink
                out[cores[0]] |= (1 << n0)

        # Check all QKs of D_0: does there exist a QK Q_0 of D_0 whose N^+[Q_0] hits >= 2 sinks?
        r2_0 = [0]*n0
        for u in range(n0):
            r = (1 << u) | (out[u] & ((1 << n0) - 1))
            for v in range(n0):
                if (out[u] >> v) & 1:
                    r |= (out[v] & ((1 << n0) - 1))
            r2_0[u] = r
        all0 = (1 << n0) - 1
        ok = False
        for mask in range(1, 1 << n0):
            ind = True
            r = 0
            np = 0
            for u in range(n0):
                if (mask >> u) & 1:
                    if out[u] & mask: ind = False; break
                    r |= r2_0[u]
                    np |= (1 << u) | (out[u] & all0)
            if ind and r == all0:
                sinks_hit = 0
                for u in range(n0):
                    if (np >> u) & 1:
                        sinks_hit |= (out[u] >> n0)
                if sinks_hit.bit_count() >= 2:
                    ok = True
                    break
        if not ok:
            fails += 1
            print("LEMMA 3.5 FAIL!", n0, out)
    print(f"Lemma 3.5 random test: {trials - fails}/{trials} passed")

check_lemma35_random(300)
