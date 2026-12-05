from fractions import Fraction
import itertools
from explore import all_qks, exact_wlqk_lp
from probe_all import exact_lp_with_constraint
from audit_t1_t3 import is_two_okp

def find_N7_star_and_verify():
    """
    Find N_7^* directly: every 7-vertex oriented non-Two-OKP non-tournament digraph.
    First check all 4 non-isomorphic 7-tournaments? Actually, how to get N_7^*:
    Take a 7-vertex oriented digraph with 1 non-edge {2, 5} (from Lane 269 brief!).
    Wait: in a 7-vertex digraph with 1 non-edge {2,5}, deleting 2 or 5 leaves a 6-tournament.
    For it to be non-Two-OKP, EVERY partition V = V1 u V2 (sizes 3+4) must have a C3 in V1 or V2!
    Notice: if {2, 5} are in the SAME part of size 4, that part has 1 non-edge; for it to be non-OKP,
    the remaining 3 vertices (or 2+1) must form an oriented C3 with no external dominating vertex!
    Let's just search random 1-non-edge 7-vertex oriented digraphs (or Paley-7 with 2 arcs flipped + 1 deleted) to find N_7^*!
    """
    import random
    rng = random.Random(42)
    n = 7
    # Start from Paley-7, try deleting 1 arc and flipping k arcs
    qr = {1, 2, 4}
    paley7 = [0]*n
    for i in range(n):
        for j in range(n):
            if i != j and ((j - i) % 7) in qr:
                paley7[i] |= (1 << j)
    # Actually, let's check ALL 2-arc-flips from Paley-7 minus (2->5)?
    # Better: just sample random regular-ish 1-non-edge oriented digraphs (degrees ~ 3,3)!
    found = None
    for trial in range(5000):
        adj = [0]*n
        for i in range(n):
            for j in range(i+1, n):
                if (i, j) == (2, 5):
                    continue
                if rng.randrange(2): adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        # Require delta^+ >= 2 and delta^- >= 2 (necessary for non-Two-OKP on 7v? Yes, by Lemma 2.1, since 6v are all Two-OKP!)
        if any(bin(adj[u]).count("1") < 2 for u in range(n)):
            continue
        if any(sum((adj[u] >> v) & 1 for u in range(n)) < 2 for v in range(n)):
            continue
        if not is_two_okp(n, adj):
            found = adj
            break
    if found:
        print(f"Found N_7^* in {trial+1} trials!")
        out_degs = [bin(found[u]).count("1") for u in range(n)]
        in_degs = [sum((found[u] >> v) & 1 for u in range(n)) for v in range(n)]
        print("  out_degs:", out_degs, "in_degs:", in_degs)
        # Verify vertex-criticality (every 6-vertex induced subgraph is Two-OKP)
        vc = True
        for v in range(n):
            adj6 = []
            verts = [u for u in range(n) if u != v]
            for u in verts:
                m = 0
                for idx, w in enumerate(verts):
                    if (found[u] >> w) & 1:
                        m |= (1 << idx)
                adj6.append(m)
            if not is_two_okp(6, adj6):
                vc = False
                break
        print("  N_7^* is vertex-critical non-Two-OKP:", vc)
        # Check that adding ANY arc (2->5 or 5->2) gives Paley-7 or another non-Two-OKP 7-tournament
        g1 = list(found); g1[2] |= (1 << 5)
        g2 = list(found); g2[5] |= (1 << 2)
        print("  N_7^* + (2->5) Two-OKP:", is_two_okp(n, g1), "N_7^* + (5->2) Two-OKP:", is_two_okp(n, g2))
        qks = all_qks(n, found)
        t, _, _ = exact_wlqk_lp(n, qks)
        print(f"  N_7^* t_WLQK = {t}, #QKs = {len(qks)}")
    else:
        print("N_7^* not found in 5000 random trials")

def audit_33_non_C3():
    """
    Audit Theorem 2.7: H_tilde(3, 3) with B = C3 and M^- NOT isomorphic to C3!
    The 5 non-C3 oriented 3-vertex graphs on M^- = {5, 6, 7} with at least 1 arc (Wait: M^- could also be I_3?
    Wait: in D, alpha(D) <= 2, so M^- CANNOT be I_3! Every 3-vertex graph with alpha <= 2 has >= 1 edge!):
    The 5 oriented graphs on 3 vertices with alpha <= 2 and not C3 are:
      1. T3: 5->6, 5->7, 6->7
      2. P3: 5->6->7 (non-edge 5,7)
      3. OutStar: 5->6, 5->7 (non-edge 6,7)
      4. InStar: 5->7, 6->7 (non-edge 5,6)
      5. K2+v: 5->6 (non-edges 5,7 and 6,7) -- wait: {5,7} and {6,7} non-edges, alpha=2!
    Wait: if M^- has a non-edge {m_a, m_b}, then in D, since alpha(D)<=2, every b in B MUST be adjacent to m_a or m_b!
    Let's check ALL 5 non-C3 M^- shapes under w(u*)+w(M^-) <= 1/2 (and unconstrained)!
    """
    m_shapes = {
        "T3": [(5,6), (5,7), (6,7)],
        "P3": [(5,6), (6,7)],
        "OutStar": [(5,6), (5,7)],
        "InStar": [(5,7), (6,7)],
        "K2+v": [(5,6)],
    }
    c_uM = [1, 0, 0, 0, 0, 1, 1, 1]
    total_all = 0
    fails_uM_all = 0
    fails_unc_all = 0
    for name, arcs in m_shapes.items():
        # Non-edges in M^-
        m_adj = {5:0, 6:0, 7:0}
        for u, v in arcs:
            m_adj[u] |= (1 << v)
        m_nonedges = []
        for i in range(3):
            for j in range(i+1, 3):
                u, v = 5+i, 5+j
                if not ((m_adj[u] >> v) & 1) and not ((m_adj[v] >> u) & 1):
                    m_nonedges.append((i, j))
        cnt = 0
        f_uM = 0
        f_unc = 0
        for bm in itertools.product((0, 1, 2), repeat=9):
            # C3 canonicalization on B
            r1 = bm[3:6] + bm[6:9] + bm[0:3]
            r2 = bm[6:9] + bm[0:3] + bm[3:6]
            if bm > r1 or bm > r2:
                continue
            # alpha(D) <= 2 check: for each non-edge (j1, j2) in M^-, no b_i can be non-adj to both!
            bad = False
            for j1, j2 in m_nonedges:
                for i in range(3):
                    if bm[3*i + j1] == 0 and bm[3*i + j2] == 0:
                        bad = True; break
                if bad: break
            if bad:
                continue
            # Test with a* -> M^- = all (wait: or all 8 subsets? Let's test all 8 subsets with d^-(m) >= 2!)
            # Actually let's check aM = 111 first, AND also check all 8 aM subsets where d^-(m) >= 2!
            for aM in range(8):
                # d^-(m_j) >= 2 in D => indeg_M(m_j) + indeg_B(m_j) + ((aM>>j)&1) >= 2
                ok_din = True
                for j in range(3):
                    in_M = sum(1 for u, v in arcs if v == 5+j)
                    in_B = sum(1 for i in range(3) if bm[3*i + j] == 1)
                    in_a = (aM >> j) & 1
                    if in_M + in_B + in_a < 2:
                        ok_din = False; break
                if not ok_din:
                    continue
                cnt += 1
                # Only run full LP on aM == 7 or sample? Wait: how many total? Let's count first!
        print(f"  M^-={name}: canonical valid (all aM, d^-(m)>=2) count = {cnt}")

def audit_42_count_and_sample():
    """
    Audit Theorem 2.6: H_tilde(4, 2) under delta^-(M^-) >= 2.
    Wait: in B (4-tournament), B has NO source (Master C3-Obstruction!), so B must be C3 -> s (C3 dominating a sink s)
    WAIT: a 4-tournament with no source has ONLY ONE isomorphism class: C3 -> s!
    (The other 3 4-tournaments are T4, s -> C3, and strong 4-tournament! Wait: strong 4-tournament ALSO has no source!)
    Let's check ALL 4 non-isomorphic 4-tournaments!
    """
    t4_reps = []
    seen = set()
    edges = [(i, j) for i in range(4) for j in range(i+1, 4)]
    for mask in range(1 << 6):
        adj4 = [0]*4
        for idx, (i, j) in enumerate(edges):
            if (mask >> idx) & 1: adj4[i] |= (1 << j)
            else: adj4[j] |= (1 << i)
        best = None
        for p in itertools.permutations(range(4)):
            code = 0; bit = 0
            for i in range(4):
                for j in range(i+1, 4):
                    if (adj4[p[i]] >> p[j]) & 1: code |= (1 << bit)
                    bit += 1
            if best is None or code < best: best = code
        if best not in seen:
            seen.add(best)
            degs = sorted(bin(adj4[i]).count("1") for i in range(4))
            has_source = (3 in degs)
            t4_reps.append((degs, has_source, adj4))
    print("4-tournaments:", [(d, hs) for d, hs, _ in t4_reps])

if __name__ == "__main__":
    find_N7_star_and_verify()
    audit_33_non_C3()
    audit_42_count_and_sample()
