from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf

def build_paley(m):
    # Paley tournament for m = 3 or 7
    qr = {1} if m == 3 else {1, 2, 4}
    adj = [set() for _ in range(m)]
    for i in range(m):
        for d in qr:
            adj[i].add((i + d) % m)
    return adj

def build_hostile_r0_s0_graph(mR, mS, ub_size, r0_to_s0_mode):
    # B = {0,1,2,3}, z0 = 4, R0 = T_{mR}, S0 = T_{mS}
    # z0 -> B \ U_B, R0 -> z0, R0 -> B, B -> S0 (for b in B\U_B), U_B -> S0
    # We want best_av to be as small as possible AND B-cov + hit to be as small as possible!
    n = 5 + mR + mS
    adj = [set() for _ in range(n)]
    for i in range(4): adj[i].add((i + 1) % 4)
    z0 = 4
    z0_B = set(range(4 - ub_size))
    U_B = set(range(4)) - z0_B
    for b in z0_B: adj[z0].add(b)
    R0 = list(range(5, 5 + mR))
    S0 = list(range(5 + mR, n))
    tR = build_paley(mR)
    for i in range(mR):
        for j in tR[i]: adj[R0[i]].add(R0[j])
    tS = build_paley(mS)
    for i in range(mS):
        for j in tS[i]: adj[S0[i]].add(S0[j])
    for r in R0:
        adj[r].add(z0)
        for b in range(4): adj[r].add(b)
    for b in range(4):
        for s in S0: adj[b].add(s)
    if r0_to_s0_mode == "S0->R0":
        for s in S0:
            for r in R0: adj[s].add(r)
    elif r0_to_s0_mode == "R0->S0":
        for r in R0:
            for s in S0: adj[r].add(s)
    elif r0_to_s0_mode == "half":
        for i, r in enumerate(R0):
            for j, s in enumerate(S0):
                if (i + j) % 2 == 0: adj[r].add(s)
                else: adj[s].add(r)
    return n, adj, z0, R0, S0

def test_weights_on_graph(name, n, adj, z0, R0, S0):
    assert check_alpha2_and_sf(n, adj), f"{name} invalid"
    qks, out1 = get_all_qks_alpha2(n, adj)
    B = {0, 1, 2, 3}
    av = [q for q in qks if z0 not in q]
    hit = [q for q in qks if z0 in q]
    bcov_av = [q for q in av if B.issubset(set().union(*(out1[u] for u in q)))]

    # Grid over block weights (wB, wR, wS) with uniform within each block
    min_msafe = Fraction(2, 1)
    escaped_ef = 0
    best_esc = None
    for wB in range(0, 11):
        for wR in range(0, 11):
            for wS in range(0, 11):
                if wB + wR + wS == 0: continue
                p = {}
                for b in B: p[b] = Fraction(wB, 4)
                for r in R0: p[r] = Fraction(wR, len(R0))
                for s in S0: p[s] = Fraction(wS, len(S0))
                tot = Fraction(wB + wR + wS)
                bav = max(sum(p[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in av)
                bhit = max((sum(p[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in hit), default=Fraction(-1))
                bbcov = max((sum(p[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in bcov_av), default=Fraction(-1))
                msafe = max(bav, (bav + bhit) / 2) / tot
                if msafe < min_msafe:
                    min_msafe = msafe
                if bav < tot / 2 and bbcov + bhit < tot:
                    escaped_ef += 1
                    if best_esc is None or msafe < best_esc[0]:
                        best_esc = (msafe, (wB, wR, wS), bav/tot, bbcov/tot, bhit/tot)
    print(f"{name:28s}: |av|={len(av):2d}, |hit|={len(hit):2d}, |bcov|={len(bcov_av):2d}, "
          f"min_msafe={float(min_msafe):.5f} ({min_msafe}), esc(e&f)={escaped_ef}")
    if best_esc:
        ms, w, bav, bbc, bhit = best_esc
        print(f"   Escaped (e)&(f): w(B,R,S)={w}, bav={bav}, bbcov={bbc}, bhit={bhit}, msafe={ms}")

if __name__ == "__main__":
    for mR, mS in [(3, 3), (3, 7), (7, 7)]:
        for ub in [0, 1, 2]:
            for mode in ["S0->R0", "R0->S0", "half"]:
                n, adj, z0, R0, S0 = build_hostile_r0_s0_graph(mR, mS, ub, mode)
                test_weights_on_graph(f"R{mR}_S{mS}_ub{ub}_{mode}", n, adj, z0, R0, S0)
