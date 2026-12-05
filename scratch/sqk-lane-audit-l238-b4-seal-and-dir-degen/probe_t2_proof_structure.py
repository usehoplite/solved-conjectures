from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf, mwu_adversary, random_b4_c4_instance

def build_hostile_b4_families():
    """Build explicit hostile |B|=4 alpha<=2 C4-proxy-cycle graphs where best_av < 1/2!"""
    graphs = []

    # 1. W13_PaleyS0: B={0,1,2,3}, z0=4 -> B, r=5 -> z0, r -> B, S0={6..12}=T7, B -> S0, S0 -> r
    n = 13
    adj = [set() for _ in range(n)]
    for i in range(4): adj[i].add((i + 1) % 4)
    z0, r = 4, 5
    for b in range(4): adj[z0].add(b); adj[r].add(b)
    adj[r].add(z0)
    for i in range(7):
        for d in (1, 2, 4): adj[6 + i].add(6 + (i + d) % 7)
    for b in range(4):
        for s in range(6, 13): adj[b].add(s)
    for s in range(6, 13): adj[s].add(r)
    graphs.append(("W13_PaleyS0", n, adj, z0))

    # 2. W9_L234_AK: B={0,1,2,3}, z0=4 -> B U AK, r=5 -> z0, r -> B, AK={6,7,8}=C3
    # Make AK -> r? No, if AK -> r then a in AK covers r and 2 of AK; if B -> AK and r -> B and AK -> B?
    # Put z0 -> B, z0 -> AK={6,7,8}(C3), r=5 -> z0, r -> B, B -> AK, AK -> r (no, make AK -> r so a in AK is QK covering 2 of AK + r)
    # Wait: if r -> AK then r covers B U AK = everything! So AK -> r!
    # And B -> AK so a in AK doesn't cover B!
    # Check: r covers B (weight 4 if p(B)=4, p(r)=0, p(AK)=6 -> r covers 4/10!), a in AK covers 2 of AK (weight 4/10 if p(a)=2)!
    # And {z0} covers B U AK = 10/10!!
    n = 9
    adj = [set() for _ in range(n)]
    for i in range(4): adj[i].add((i + 1) % 4)
    z0, r = 4, 5
    AK = [6, 7, 8]
    for b in range(4): adj[z0].add(b); adj[r].add(b)
    adj[r].add(z0)
    for i in range(3):
        adj[z0].add(AK[i])
        adj[AK[i]].add(AK[(i + 1) % 3])
        adj[AK[i]].add(r)
        for b in range(4): adj[b].add(AK[i])
    graphs.append(("W9_L234_AK", n, adj, z0))

    # 3. W9_L234_S0: B={0,1,2,3}, z0=4 -> B, r=5 -> z0, r -> B, S0={6,7,8}=C3, B -> S0, S0 -> r
    n = 9
    adj = [set() for _ in range(n)]
    for i in range(4): adj[i].add((i + 1) % 4)
    z0, r = 4, 5
    S0 = [6, 7, 8]
    for b in range(4): adj[z0].add(b); adj[r].add(b)
    adj[r].add(z0)
    for i in range(3):
        adj[S0[i]].add(S0[(i + 1) % 3])
        adj[S0[i]].add(r)
        for b in range(4): adj[b].add(S0[i])
    graphs.append(("W9_L234_S0", n, adj, z0))

    # 4. Try to build a 4-block hostile graph with AK, R0, S0 ALL nonempty and p(R0) > 0!
    # B={0,1,2,3}, z0=4 -> {0,1} (U_B={2,3}), AK={5,6,7}(C3), R0={8,9,10}(C3), S0={11,12,13}(C3)
    n = 14
    adj = [set() for _ in range(n)]
    for i in range(4): adj[i].add((i + 1) % 4)
    z0 = 4
    adj[z0].update([0, 1])  # U_B = {2, 3}
    AK, R0, S0 = [5, 6, 7], [8, 9, 10], [11, 12, 13]
    for grp in [AK, R0, S0]:
        for i in range(3): adj[grp[i]].add(grp[(i + 1) % 3])
    for a in AK: adj[z0].add(a)
    for r in R0:
        adj[r].add(z0)
        adj[r].update([0, 1, 2, 3])  # R0 -> B (no B -> R0)
    # S0 U U_B semicomplete: U_B -> S0
    for b in [2, 3]:
        for s in S0: adj[b].add(s)
    for b in [0, 1]:
        for s in S0: adj[b].add(s)
    # B -> AK
    for b in range(4):
        for a in AK: adj[b].add(a)
    # Between AK, R0, S0: AK -> R0 (so z0 reaches R0), R0 -> S0? No, S0 -> R0 (so S0 reaches z0), AK -> S0
    for a in AK:
        for r in R0: adj[a].add(r)
        for s in S0: adj[a].add(s)
    for s in S0:
        for r in R0: adj[s].add(r)
    graphs.append(("Hostile_14v_4block_A", n, adj, z0))

    # 5. Same 14v but reverse AK <-> R0 to R0 -> AK, and S0 -> AK!
    adj2 = [set(s) for s in adj]
    for a in AK:
        for r in R0:
            adj2[a].discard(r)
            adj2[r].add(a)
    graphs.append(("Hostile_14v_4block_B", n, adj2, z0))

    return graphs

def test_conjecture_on_graph(name, n, adj, z0):
    assert check_alpha2_and_sf(n, adj), f"{name} failed alpha2/sf"
    qks, out1 = get_all_qks_alpha2(n, adj)
    av = [q for q in qks if z0 not in q]
    hit = [q for q in qks if z0 in q]
    ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=200)
    # Check best_av alone under bp
    tot = sum(bp.values())
    bav = max(sum(bp[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in av) / tot
    bhit = max((sum(bp[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in hit), default=0.0) / tot
    print(f"{name:22s}: n={n:2d}, |av|={nav:2d}, |hit|={nhit:2d}, "
          f"MWU_m_safe={ratio:.5f} (best_av={bav:.4f}, best_hit={bhit:.4f})")

if __name__ == "__main__":
    for name, n, adj, z0 in build_hostile_b4_families():
        test_conjecture_on_graph(name, n, adj, z0)
