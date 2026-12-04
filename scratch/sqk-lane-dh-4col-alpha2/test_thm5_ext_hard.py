import random
from fractions import Fraction
from exact_alpha2_fh_test import (
    Nplus_closed, Npp_closed, all_qks_alpha2, get_blockers, check_thm5_extension
)
from test_alpha2_cobip_theory import build_H10_star

def build_H10_lane30():
    # Build a source-free, in-domination-free, alpha=2 digraph where vertex 0 has |B(0)|>=2 AND fails 1-out-coveredness!
    # How? Start with H10_star (where 4 and 9 fail 1-out-coveredness!) and test it first!
    n, adj = build_H10_star()
    return n, adj

def test_sa_thm5_ext():
    n, adj = build_H10_lane30()
    qks = all_qks_alpha2(n, adj)
    bl = get_blockers(n, adj)
    val, mu = check_thm5_extension(n, adj, qks)
    print(f"H10_sym (fail_1oc=[4,9], outside_UQ=[0,4,8,9]): exact Thm5 Ext val = {val}")
    for v in range(n):
        if bl[v]:
            print(f"  blocked v={v} (B={sorted(bl[v])}): { {tuple(sorted(Q)): str(p) for Q, p in mu[v].items()} }")

    # Now run SA on co-bipartite (4,4), (5,5) and C5-blowup (n=9,10) trying to break Thm5 Extension!
    rng = random.Random(2026)
    fails = 0
    tested = 0
    min_val = Fraction(10)
    for (n1, n2) in [(4, 4), (5, 5)]:
        nn = n1 + n2
        for rep in range(15):
            G = [set() for _ in range(nn)]
            for u in range(n1):
                for v in range(u+1, n1):
                    if rng.random() < 0.5: G[u].add(v)
                    else: G[v].add(u)
            for u in range(n1, nn):
                for v in range(u+1, nn):
                    if rng.random() < 0.5: G[u].add(v)
                    else: G[v].add(u)
            for u in range(n1):
                for v in range(n1, nn):
                    r = rng.random()
                    if r < 0.35: G[u].add(v)
                    elif r < 0.70: G[v].add(u)
            # Ensure sf
            for v in range(nn):
                if not any(v in G[u] for u in range(nn)):
                    G[(v+1)%nn].add(v)
            cur_val = Fraction(10)
            for st in range(30):
                u = rng.randrange(nn); v = rng.randrange(nn)
                if u == v: continue
                G2 = [set(s) for s in G]
                same = (u < n1) == (v < n1)
                G2[u].discard(v); G2[v].discard(u)
                if same:
                    if rng.random() < 0.5: G2[u].add(v)
                    else: G2[v].add(u)
                else:
                    m = rng.randrange(3)
                    if m == 0: G2[u].add(v)
                    elif m == 1: G2[v].add(u)
                if not all(any(x in G2[y] for y in range(nn)) for x in range(nn)):
                    continue
                bl2 = get_blockers(nn, G2)
                if not any(bl2.values()): continue
                qs2 = all_qks_alpha2(nn, G2)
                if not qs2: continue
                v2, _ = check_thm5_extension(nn, G2, qs2)
                tested += 1
                if v2 is None or v2 < 1:
                    fails += 1
                    print(f"  !!! THM5 EXT REFUTED on co-bip ({n1},{n2}): val={v2} !!!")
                    for i in range(nn):
                        print(f"    {i} -> {sorted(G2[i])}")
                    return
                min_val = min(min_val, v2)
                if v2 <= cur_val or rng.random() < 0.1:
                    G, cur_val = G2, v2
    print(f"SA on co-bipartite Thm5 Ext: tested={tested}, fails={fails}, min_val={min_val}")

if __name__ == "__main__":
    test_sa_thm5_ext()
