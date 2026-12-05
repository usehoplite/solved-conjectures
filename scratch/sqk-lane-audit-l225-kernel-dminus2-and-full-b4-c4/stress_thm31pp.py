from itertools import combinations
from fractions import Fraction
import random

def n1_set(adj, Q):
    s = set(Q)
    for u in Q: s |= adj[u]
    return s

def n2_set(adj, Q):
    s1 = n1_set(adj, Q)
    s2 = set(s1)
    for u in s1: s2 |= adj[u]
    return s2

def phi_dist(adj, dist, P, M, p, m):
    pP = sum(p[v] for v in P)
    mM = sum(m[v] for v in M)
    exp_val = Fraction(0)
    for Q, prob in dist:
        cov = n1_set(adj, Q)
        val = sum(p[v] for v in cov if v in P) - sum(m[v] for v in Q if v in M)
        exp_val += prob * val
    return exp_val - pP / 2 + mM / 2

def build_blowup_graph():
    """
    Build the EXACT hardest 3-block/4-block finite blowup:
    B = {0,1,2,3} (C4: 0->1->2->3->0)
    z0 = 4 in K^(0) (blocks BOTH I0 and I1! 4 -> 0,1,2,3)
    R0 = {5, 6, 7} (C3 tournament: 5->6->7->5, ALL -> 4, ALL -> 0,1,2,3)
    S1 = {8, 9, 10} (C3 tournament: 8->9->10->8, non-adj to 4, 0->S1, S1->1,2,3, S1 -> R0!)
    S2 = {11, 12, 13} (C3 tournament: 11->12->13->11, non-adj to 4, 0->S2, S2->1,2,3, S2 non-adj R0!)
    Wait: S0 = S1 U S2 must be semicomplete! Try BOTH S1 -> S2 and S2 -> S1 and mixed!
    """
    results = []
    for mode in ('S1_to_S2', 'S2_to_S1', 'mixed_S1_S2'):
        n = 14
        adj = [set() for _ in range(n)]
        for i in range(4): adj[i].add((i+1)%4)
        z0 = 4
        for b in range(4): adj[z0].add(b)
        R0 = [5, 6, 7]
        S1 = [8, 9, 10]
        S2 = [11, 12, 13]
        for grp in (R0, S1, S2):
            adj[grp[0]].add(grp[1]); adj[grp[1]].add(grp[2]); adj[grp[2]].add(grp[0])
        for r in R0:
            adj[r].add(z0)
            for b in range(4): adj[r].add(b)
        for s in S1 + S2:
            adj[0].add(s)
            for b in [1, 2, 3]: adj[s].add(b)
        for s in S1:
            for r in R0: adj[s].add(r)
        if mode == 'S1_to_S2':
            for s1 in S1:
                for s2 in S2: adj[s1].add(s2)
        elif mode == 'S2_to_S1':
            for s2 in S2:
                for s1 in S1: adj[s2].add(s1)
        else:
            # balanced tournament between S1 and S2
            for i, s1 in enumerate(S1):
                for j, s2 in enumerate(S2):
                    if (i + j) % 2 == 0: adj[s1].add(s2)
                    else: adj[s2].add(s1)
        # Verify alpha <= 2 and kings = {4..13} and I0, I1 not QKs
        for a, b, c in combinations(range(n), 3):
            assert (b in adj[a] or a in adj[b] or c in adj[a] or a in adj[c] or c in adj[b] or b in adj[c]), f"alpha>2 in {mode}"
        kings = {v for v in range(n) if len(n2_set(adj, (v,))) == n}
        assert kings == set(range(4, n)), f"kings={kings}"
        assert len(n2_set(adj, (0,2))) < n and len(n2_set(adj, (1,3))) < n

        # Adversarial weights: p(b0) = 10, p(R0) = 30 (10 each), p(S1) = 12 (4 each), p(S2) = 48 (16 each) -> total = 100!
        # Note: a = 10, r = 30 > a, s = 60, f_SR = 0.20, f_NE = 0.80!
        p = [Fraction(0)] * n
        p[0] = Fraction(10)
        for r in R0: p[r] = Fraction(10)
        for s in S1: p[s] = Fraction(4)
        for s in S2: p[s] = Fraction(16)
        for heavy_m in (False, True):
            M = {z0} if heavy_m else set()
            P = set(range(n)) - M
            m = [Fraction(0)] * n
            if heavy_m: m[z0] = Fraction(10**6)
            # Evaluate ALL single QKs I_u = {u, v*(u)} <= P (m = 0) where v*(u) in S_P(u) maximizes p(N+[{u,v}] cap P)
            best_Iu = Fraction(-10**9)
            best_Q = None
            for u in range(4, n):
                if u not in P: continue
                Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
                SPu = [w for w in P if w not in Nu]
                for Q in ([(u,)] + [(u, v) for v in SPu]):
                    val = phi_dist(adj, [(Q, Fraction(1))], P, M, p, m)
                    if val > best_Iu:
                        best_Iu = val
                        best_Q = Q
            # Also check best {z0, y} (or 50/50 with best_Q if heavy_m)
            Nz = {z0} | adj[z0] | {w for w in range(n) if z0 in adj[w]}
            SPz = [w for w in P if w not in Nz]
            best_z = max(
                phi_dist(adj, [((z0, y), Fraction(1))] if not heavy_m else [((z0, y), Fraction(1,2)), (best_Q, Fraction(1,2))], P, M, p, m)
                for y in SPz
            )
            print(f"{mode:12s} heavy_m={str(heavy_m):5s}: best_Iu={float(best_Iu):+.4f} (Q={best_Q}), best_z_mix={float(best_z):+.4f}")

build_blowup_graph()
