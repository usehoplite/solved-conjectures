import itertools
import random
from fractions import Fraction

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

def alpha_le_2(n, adj):
    undir = [adj[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                undir[v] |= (1 << u)
    for a, b, c in itertools.combinations(range(n), 3):
        if not ((undir[a] >> b) & 1) and not ((undir[a] >> c) & 1) and not ((undir[b] >> c) & 1):
            return False
    return True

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

def check_thm32a_pp():
    print("=== Checking Theorem 3.2A'' (Unconditional Outcome II) ===")
    c4 = [1 << 1, 1 << 2, 1 << 3, 1 << 0]
    print("C4: alpha<=2:", alpha_le_2(4, c4), "SC:", is_sc(4, c4), "K:", kings(4, c4), "U(0):", unreached(4, c4, 0))

    rng = random.Random(42)
    ce_sf = None
    ce_sc_a2 = None
    ce_sc_vstar_in_K = None
    ce_sc_a2_vstar_in_K = None

    for n in range(4, 9):
        for trial in range(4000):
            adj = [0] * n
            p = rng.choice([0.3, 0.45, 0.6])
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < p:
                        adj[u] |= (1 << v)
            ks = kings(n, adj)
            if not ks:
                continue
            sf = is_sf(n, adj)
            sc = is_sc(n, adj)
            a2 = alpha_le_2(n, adj)
            U = [set(unreached(n, adj, b)) for b in range(n)]
            for vstar in range(n):
                S_max = [b for b in range(n) if vstar in U[b]]
                if not S_max:
                    continue
                for S in [S_max] + [[b] for b in S_max]:
                    ok = False
                    for w in ks:
                        if w == vstar:
                            continue
                        has_arc = False
                        for b in S:
                            if (adj[b] >> w) & 1:
                                has_arc = True
                                break
                        if not has_arc:
                            ok = True
                            break
                    if not ok:
                        info = (n, adj[:], vstar, S, ks, sf, sc, a2, vstar in ks)
                        if sf and ce_sf is None:
                            ce_sf = info
                        if sc and a2 and ce_sc_a2 is None:
                            ce_sc_a2 = info
                        if sc and (vstar in ks) and ce_sc_vstar_in_K is None:
                            ce_sc_vstar_in_K = info
                        if sc and a2 and (vstar in ks) and ce_sc_a2_vstar_in_K is None:
                            ce_sc_a2_vstar_in_K = info

    for name, ce in [
        ("SF + K!=empty", ce_sf),
        ("SC + alpha<=2 + K!=empty", ce_sc_a2),
        ("SC + v* in K", ce_sc_vstar_in_K),
        ("SC + alpha<=2 + v* in K", ce_sc_a2_vstar_in_K),
    ]:
        if ce is None:
            print(f"  {name}: NONE FOUND")
        else:
            n, adj, vstar, S, ks, sf, sc, a2, vinK = ce
            edges = [(u, v) for u in range(n) for v in range(n) if (adj[u] >> v) & 1]
            print(f"  {name}: FOUND CE! n={n}, v*={vstar} (in K={vinK}), S={S}, K={ks}, sf={sf}, sc={sc}, a2={a2}")
            print(f"    edges={edges}")

if __name__ == "__main__":
    check_thm32a_pp()
