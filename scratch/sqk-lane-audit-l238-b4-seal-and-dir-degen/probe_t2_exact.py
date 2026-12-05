from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf, mwu_adversary, random_b4_c4_instance

def test_single_qk_half_cov():
    rng = random.Random(31415)
    min_ratio = 2.0
    fails = 0
    tested = 0
    for n in [5, 6, 7, 8, 9]:
        for _ in range(100):
            adj = [set() for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.5:
                        adj[i].add(j)
                    else:
                        adj[j].add(i)
            for _ in range(n):
                u = rng.randrange(n)
                v = rng.randrange(n)
                if u == v:
                    continue
                s1, s2 = (v in adj[u]), (u in adj[v])
                adj[u].discard(v)
                adj[v].discard(u)
                if not check_alpha2_and_sf(n, adj):
                    if s1: adj[u].add(v)
                    if s2: adj[v].add(u)
            if not check_alpha2_and_sf(n, adj):
                continue
            tested += 1
            qks, out1 = get_all_qks_alpha2(n, adj)
            p = [1.0] * n
            eta = 0.25
            best_r = 2.0
            for _ in range(80):
                tot = sum(p)
                best_v = -1.0
                best_cov = None
                for q in qks:
                    cov = set().union(*(out1[u] for u in q))
                    val = sum(p[x] for x in cov)
                    if val > best_v:
                        best_v = val
                        best_cov = cov
                r = best_v / tot
                if r < best_r:
                    best_r = r
                for x in best_cov:
                    p[x] *= (1.0 - eta)
                s = sum(p)
                p = [x / s for x in p]
            if best_r < min_ratio:
                min_ratio = best_r
            if best_r < 0.5 - 1e-9:
                fails += 1
    print(f"[Single QK half-cov on alpha<=2 SF] tested={tested}, fails(<1/2)={fails}, min_ratio={min_ratio:.6f}")

def adversarial_b4_search():
    rng = random.Random(24242)
    min_ratio = 2.0
    worst_case = None
    tested = 0
    for ub_size in [0, 1, 2]:
        for nAK in [0, 1, 2]:
            for nR0 in [1, 2, 3]:
                for nS0 in [0, 1, 3, 5]:
                    for trial in range(15):
                        n = 4 + 1 + nAK + nR0 + nS0
                        adj = [set() for _ in range(n)]
                        for i in range(4):
                            adj[i].add((i + 1) % 4)
                        z0 = 4
                        z0_B = set(range(4 - ub_size))
                        U_B = set(range(4)) - z0_B
                        for b in z0_B:
                            adj[z0].add(b)
                        AK = list(range(5, 5 + nAK))
                        R0 = list(range(5 + nAK, 5 + nAK + nR0))
                        S0 = list(range(5 + nAK + nR0, n))
                        for a in AK:
                            adj[z0].add(a)
                        for r in R0:
                            adj[r].add(z0)
                        SUB = S0 + list(U_B)
                        for i in range(len(SUB)):
                            for j in range(i + 1, len(SUB)):
                                u, v = SUB[i], SUB[j]
                                if u < 4 and v < 4:
                                    continue
                                if rng.random() < 0.5:
                                    adj[u].add(v)
                                else:
                                    adj[v].add(u)
                        for r in R0:
                            adj[r].add(rng.choice([0, 2]))
                            adj[r].add(rng.choice([1, 3]))
                            for b in range(4):
                                if rng.random() < 0.4:
                                    adj[r].add(b)
                        for b in z0_B:
                            for s in S0:
                                if rng.random() < 0.8:
                                    adj[b].add(s)
                                else:
                                    adj[s].add(b)
                        for a in AK:
                            for b in range(4):
                                r = rng.random()
                                if r < 0.4: adj[a].add(b)
                                elif r < 0.8: adj[b].add(a)
                        KP = AK + R0 + S0
                        for i in range(len(KP)):
                            for j in range(i + 1, len(KP)):
                                u, v = KP[i], KP[j]
                                if u in S0 and v in S0:
                                    continue
                                r = rng.random()
                                if r < 0.45: adj[u].add(v)
                                elif r < 0.90: adj[v].add(u)
                        undir = [set() for _ in range(n)]
                        for u in range(n):
                            for v in adj[u]:
                                undir[u].add(v); undir[v].add(u)
                        for a in range(n):
                            for b in range(a + 1, n):
                                if b in undir[a]: continue
                                for c in range(b + 1, n):
                                    if c not in undir[a] and c not in undir[b]:
                                        for x, y in [(a, b), (a, c), (b, c)]:
                                            if (x < 4 and y < 4) or x == z0 or y == z0:
                                                continue
                                            if x < 4 and y in R0:
                                                adj[y].add(x)
                                            elif y < 4 and x in R0:
                                                adj[x].add(y)
                                            else:
                                                adj[x].add(y)
                                            undir[x].add(y); undir[y].add(x)
                                            break
                        if not check_alpha2_and_sf(n, adj):
                            continue
                        out1_I0 = {0, 1, 2, 3} | adj[0] | adj[2]
                        out2_I0 = set(out1_I0)
                        for w in out1_I0: out2_I0 |= adj[w]
                        if z0 in out2_I0:
                            continue
                        tested += 1
                        ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=100)
                        if ratio < min_ratio:
                            min_ratio = ratio
                            worst_case = (n, ub_size, nAK, nR0, nS0, ratio, nav, nhit, adj, bp)
    print(f"[Hostile B4-C4 structured] tested={tested}, min_ratio={min_ratio:.6f}")
    if worst_case:
        n, ub_size, nAK, nR0, nS0, ratio, nav, nhit, adj, bp = worst_case
        print(f"  Tightest: n={n}, |U_B|={ub_size}, |AK|={nAK}, |R0|={nR0}, |S0|={nS0}, "
              f"ratio={ratio:.6f}, |av|={nav}, |hit|={nhit}")

if __name__ == "__main__":
    test_single_qk_half_cov()
    adversarial_b4_search()
