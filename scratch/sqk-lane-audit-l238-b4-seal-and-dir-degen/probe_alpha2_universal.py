from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf, mwu_adversary

def build_paley_t7():
    # QR mod 7: {1, 2, 4}
    qr = {1, 2, 4}
    adj = [set() for _ in range(7)]
    for i in range(7):
        for d in qr:
            adj[i].add((i + d) % 7)
    return adj

def build_w13_paleys0():
    # 13 vertices: B={0,1,2,3}, z0=4 (z0=z1), r=5 in R0, S0={6..12} = Paley T7
    # z0 -> B (0,1,2,3); r -> z0; r -> B (0,1,2,3); S0 -> r; S0 -> B (0,1,2,3)??
    # Wait: if S0 -> r and S0 -> B, then each s in S0 beats r and B, so {s} covers B + r + 4 of S0!
    # To make best_av small (= 4/11), S0 must NOT beat B! So B -> S0 (or r -> S0? No, if r -> S0 then r covers S0!)
    # Let's test: B -> S0, r -> B, S0 -> r (no, then s covers r), r -> z0, z0 -> B, z0 non-adj S0.
    # Wait: if B -> S0, then {0,2} covers B and S0, only misses z0 and r; and {r} -> B -> S0 so r is a QK covering {r} U B (weight 4 if p(r)=0)!
    # And {s} for s in S0: if S0 -> r -> z0 -> B, then {s} is a QK! Its 1-cover is N+[s] in S0 (weight 4) + r (weight 0) = 4!
    # And {z0, s} is a QK! Its 1-cover is B (weight 4) + N+[s] in S0 (weight 4) = 8!
    # Let's check!
    n = 13
    adj = [set() for _ in range(n)]
    # B = {0,1,2,3}
    for i in range(4):
        adj[i].add((i + 1) % 4)
    z0 = 4
    r = 5
    S0 = list(range(6, 13))
    # z0 -> B
    for b in range(4):
        adj[z0].add(b)
    # r -> z0, r -> B
    adj[r].add(z0)
    for b in range(4):
        adj[r].add(b)
    # Paley T7 on S0
    t7 = build_paley_t7()
    for i in range(7):
        for j in t7[i]:
            adj[6 + i].add(6 + j)
    # B -> S0 (so S0 doesn't beat B, and I0, I1 still miss z0 and r!)
    for b in range(4):
        for s in S0:
            adj[b].add(s)
    # S0 -> r (so each s in S0 is a QK: s -> r -> z0 and s -> T7 -> T7 and r -> B? wait: s -> r -> B is 2-step!)
    for s in S0:
        adj[s].add(r)

    assert check_alpha2_and_sf(n, adj)
    # Check z0 not in N++[I0] and not in N++[I1]
    for I in [{0, 2}, {1, 3}]:
        out1 = set(I)
        for u in I:
            out1 |= adj[u]
        out2 = set(out1)
        for u in out1:
            out2 |= adj[u]
        assert z0 not in out2
    qks, out1 = get_all_qks_alpha2(n, adj)
    av = [q for q in qks if z0 not in q]
    hit = [q for q in qks if z0 in q]
    # Weight p: uniform 1 on B U S0 (total 11), p(r) = 0
    p = {v: Fraction(0) for v in range(n) if v != z0}
    for b in range(4):
        p[b] = Fraction(1)
    for s in S0:
        p[s] = Fraction(1)
    tot = sum(p.values())
    best_av = max(sum(p[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in av)
    best_hit = max(sum(p[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in hit)
    print(f"[W13_PaleyS0 (B->S0)] tot={tot}, |av|={len(av)}, |hit|={len(hit)}, "
          f"best_av={best_av}/{tot}, best_hit={best_hit}/{tot}, 50/50={(best_av+best_hit)/(2*tot)}")
    # Also test p(r)=1, p(B)=3, p(S0)=7 -> tot=11? Or p(B)=4, p(r)=0, p(S0)=7
    # Wait: what if r has weight 1 and B has weights (1,1,1,0)? Let's check MWU on W13_PaleyS0!
    ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=200)
    print(f"  MWU on W13_PaleyS0: min_ratio={ratio:.6f}")

def random_general_alpha2_sf(n, rng):
    # Build a random alpha(D) <= 2 source-free digraph by starting from a random tournament
    # and deleting a random matching (or sparse set of edges) while keeping alpha <= 2!
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            r = rng.random()
            if r < 0.48:
                adj[i].add(j)
            elif r < 0.96:
                adj[j].add(i)
            else:
                adj[i].add(j)
                adj[j].add(i)
    # Delete some random edges while preserving alpha <= 2
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for i, j in pairs[:n]:
        saved_ij = j in adj[i]
        saved_ji = i in adj[j]
        adj[i].discard(j)
        adj[j].discard(i)
        if not check_alpha2_and_sf(n, adj):
            if saved_ij:
                adj[i].add(j)
            if saved_ji:
                adj[j].add(i)
    if not check_alpha2_and_sf(n, adj):
        return None
    return adj

if __name__ == "__main__":
    build_w13_paleys0()
    rng = random.Random(24200)
    tested = 0
    min_ratio = 2.0
    fails = 0
    worst = None
    for n in [5, 6, 7, 8, 9, 10]:
        for _ in range(80):
            adj = random_general_alpha2_sf(n, rng)
            if adj is None:
                continue
            for z0 in range(min(n, 3)):
                tested += 1
                ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=80)
                if ratio < min_ratio:
                    min_ratio = ratio
                    worst = (n, adj, z0, ratio, nav, nhit)
                if ratio < 0.5 - 1e-9:
                    fails += 1
    print(f"[General alpha(D)<=2 SF, M={{z0}}] tested={tested}, fails(<1/2)={fails}, min_ratio={min_ratio:.6f}")
    if worst:
        n, adj, z0, ratio, nav, nhit = worst
        print(f"  Tightest general alpha<=2: n={n}, ratio={ratio:.6f}, |av|={nav}, |hit|={nhit}")
