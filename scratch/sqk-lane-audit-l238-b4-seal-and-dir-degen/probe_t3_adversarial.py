import itertools
import random
from probe_t3_lifts import has_strong_p

def build_t7_minus_1():
    # Paley T7 minus vertex 6: vertices 0..5
    qr = {1, 2, 4}
    adj = [set() for _ in range(6)]
    for i in range(6):
        for j in range(6):
            if i != j and ((j - i) % 7) in qr:
                adj[i].add(j)
    return 6, adj

def test_d1_on_t7_minus_1():
    nH, H = build_t7_minus_1()
    okH, pairH = has_strong_p(nH, H)
    print(f"H = T7 - 1: n={nH}, Strong-P={okH}, pair={pairH}")

    # Exhaustively test ALL d^-(v) = 1 attachments to H = T7 - 1 (6 choices of u, 2^6 choices of N^+(v))
    ce_dminus_nodig = None
    ce_dminus_dig = None
    for u in range(nH):
        for mask in range(1 << nH):
            adj = [set(s) for s in H] + [set()]
            v = nH
            adj[u].add(v)
            for w in range(nH):
                if (mask >> w) & 1:
                    adj[v].add(w)
            has_dig = (u in adj[v])
            ok, _ = has_strong_p(nH + 1, adj)
            if not ok:
                if has_dig and ce_dminus_dig is None:
                    ce_dminus_dig = (nH + 1, adj)
                elif not has_dig and ce_dminus_nodig is None:
                    ce_dminus_nodig = (nH + 1, adj)
    print(f"  d^-(v)=1 on T7-1: CE_nodigon={ce_dminus_nodig is not None}, CE_digon={ce_dminus_dig is not None}")
    if ce_dminus_nodig:
        print(f"    CE_dminus_nodig: {[sorted(s) for s in ce_dminus_nodig[1]]}")
    if ce_dminus_dig:
        print(f"    CE_dminus_dig: {[sorted(s) for s in ce_dminus_dig[1]]}")

    # Exhaustively test ALL d^+(v) = 1 attachments to H = T7 - 1 (6 choices of w, 2^6 - 1 nonempty N^-(v))
    ce_dplus_nodig = None
    ce_dplus_dig = None
    for w in range(nH):
        for mask in range(1, 1 << nH):
            adj = [set(s) for s in H] + [set()]
            v = nH
            adj[v].add(w)
            for u in range(nH):
                if (mask >> u) & 1:
                    adj[u].add(v)
            has_dig = (v in adj[w])
            ok, _ = has_strong_p(nH + 1, adj)
            if not ok:
                if has_dig and ce_dplus_dig is None:
                    ce_dplus_dig = (nH + 1, adj)
                elif not has_dig and ce_dplus_nodig is None:
                    ce_dplus_nodig = (nH + 1, adj)
    print(f"  d^+(v)=1 on T7-1: CE_nodigon={ce_dplus_nodig is not None}, CE_digon={ce_dplus_dig is not None}")
    if ce_dplus_nodig:
        print(f"    CE_dplus_nodig: {[sorted(s) for s in ce_dplus_nodig[1]]}")
    if ce_dplus_dig:
        print(f"    CE_dplus_dig: {[sorted(s) for s in ce_dplus_dig[1]]}")

def test_small_ce_search():
    # Search for SMALLEST n (n = 4, 5, 6) where H = D - v is SF Strong-P, D is SF, d^-(v)=1 or d^+(v)=1, and D NOT Strong-P!
    # Start from known small Strong-P SF digraphs H (nH = 3, 4, 5)
    # Try H = C4 (4v), K2+K2, etc.
    # Also test 2-dicolorable sink-part R (E(R -> H) == empty) on H = T7 - 1 and H = C4, C5!
    # Wait: if R = C3 (a directed 3-cycle!) with E(R -> H) == empty and some arcs H -> R:
    # Notice C3 is 2-dicolorable (V1={r0,r1}, V2={r2})!!
    # Test H = C4 (4v) + R = C3 (3v) with E(R -> H) == empty!
    nH = 4
    H = [{1}, {2}, {3}, {0}]  # C4
    rng = random.Random(42)
    fails_2dicol_sink = 0
    ce_sink = None
    for trial in range(500):
        # R = 3-cycle {4->5->6->4} (2-dicolorable!) with random arcs H -> R (0 arcs R -> H)
        adj = [set(s) for s in H] + [{5}, {6}, {4}]
        for u in range(4):
            for r in [4, 5, 6]:
                if rng.random() < 0.3:
                    adj[u].add(r)
        ok, _ = has_strong_p(7, adj)
        if not ok:
            fails_2dicol_sink += 1
            if ce_sink is None:
                ce_sink = adj
    print(f"[2-dicolorable sink-part R=C3 on H=C4] 500 trials, fails={fails_2dicol_sink}")
    if ce_sink:
        print(f"  CE: {[sorted(s) for s in ce_sink]}")

    # Test R = C3 with E(R->H) == empty on H = T7 - 1 (6v + 3v = 9v)!
    nH, H = build_t7_minus_1()
    fails_t7 = 0
    ce_t7 = None
    for trial in range(200):
        adj = [set(s) for s in H] + [{7}, {8}, {6}]
        for u in range(nH):
            for r in [6, 7, 8]:
                if rng.random() < 0.35:
                    adj[u].add(r)
        ok, _ = has_strong_p(9, adj)
        if not ok:
            fails_t7 += 1
            if ce_t7 is None:
                ce_t7 = adj
    print(f"[2-dicolorable sink-part R=C3 on H=T7-1] 200 trials, fails={fails_t7}")
    if ce_t7:
        print(f"  CE: {[sorted(s) for s in ce_t7]}")

if __name__ == "__main__":
    test_d1_on_t7_minus_1()
    test_small_ce_search()
