import itertools
import random

def kings(n, adj):
    all_v = (1 << n) - 1
    ks = []
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            reach |= adj[v]
            m ^= lsb
        if reach == all_v:
            ks.append(u)
    return ks

def unreached(n, adj, b):
    reach = (1 << b) | adj[b]
    m = adj[b]
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        reach |= adj[v]
        m ^= lsb
    return [x for x in range(n) if not (reach & (1 << x))]

def is_sf(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def is_sc(n, adj):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                m ^= lsb
        if vis != (1 << n) - 1:
            return False
    return True

def is_semicomplete(adj, subset):
    for i in range(len(subset)):
        u = subset[i]
        for j in range(i + 1, len(subset)):
            v = subset[j]
            if not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                return False
    return True

def main():
    rng = random.Random(12345)
    ce_ge2K = None
    ce_semiB = None
    ce_semiB_sf = None
    ce_semiB_sf_S_in_B = None
    ce_semiB_ge2K = None

    tested_semiB_sf = 0

    for n in range(4, 10):
        for trial in range(8000):
            adj = [0] * n
            # Mix of general random and semicomplete-biased graphs
            if trial % 2 == 0:
                p = rng.choice([0.35, 0.5, 0.65])
                for u in range(n):
                    for v in range(n):
                        if u != v and rng.random() < p:
                            adj[u] |= (1 << v)
            else:
                # make a tournament on first k vertices to encourage semicomplete B
                k = rng.randint(1, n - 1)
                for u in range(n):
                    for v in range(u + 1, n):
                        if u < k and v < k:
                            r = rng.random()
                            if r < 0.45:
                                adj[u] |= (1 << v)
                            elif r < 0.9:
                                adj[v] |= (1 << u)
                            else:
                                adj[u] |= (1 << v)
                                adj[v] |= (1 << u)
                        else:
                            if rng.random() < 0.45:
                                adj[u] |= (1 << v)
                            if rng.random() < 0.45:
                                adj[v] |= (1 << u)
            ks = kings(n, adj)
            if not ks:
                continue
            sf = is_sf(n, adj)
            B = [v for v in range(n) if v not in ks]
            semiB = is_semicomplete(adj, B)
            if semiB and sf:
                tested_semiB_sf += 1
            U = [set(unreached(n, adj, b)) for b in range(n)]
            for vstar in range(n):
                S_B = [b for b in B if vstar in U[b]]
                if not S_B:
                    continue
                for S in [S_B]:
                    ok = False
                    for w in ks:
                        if w == vstar:
                            continue
                        if all(not ((adj[b] >> w) & 1) for b in S):
                            ok = True
                            break
                    if not ok:
                        info = (n, adj[:], vstar, S, ks, B, sf, is_sc(n, adj), semiB)
                        if len(ks) >= 2 and sf and ce_ge2K is None:
                            ce_ge2K = info
                        if semiB and ce_semiB is None:
                            ce_semiB = info
                        if semiB and sf and ce_semiB_sf is None:
                            ce_semiB_sf = info
                        if semiB and sf and len(ks) >= 2 and ce_semiB_ge2K is None:
                            ce_semiB_ge2K = info

    print(f"Tested {tested_semiB_sf} SF semicomplete-B digraphs.")
    for name, ce in [
        ("SF + |K|>=2", ce_ge2K),
        ("Semicomplete-B (any)", ce_semiB),
        ("SF + Semicomplete-B", ce_semiB_sf),
        ("SF + Semicomplete-B + |K|>=2", ce_semiB_ge2K),
    ]:
        if ce is None:
            print(f"  {name}: NONE FOUND")
        else:
            n, adj, vstar, S, ks, B, sf, sc, semiB = ce
            edges = [(u, v) for u in range(n) for v in range(n) if (adj[u] >> v) & 1]
            print(f"  {name}: FOUND CE! n={n}, v*={vstar}, S={S}, K={ks}, B={B}, sf={sf}, sc={sc}, semiB={semiB}")
            print(f"    edges={edges}")

if __name__ == "__main__":
    main()
