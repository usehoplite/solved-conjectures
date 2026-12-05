from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf, mwu_adversary, random_b4_c4_instance

# Test 1: Hostile tournament construction where v* in A has N+[v*] <= A and z0 -> A
def test_hostile_tournament():
    # z0 = 0
    # A = {1..7} = Paley T7 (weight 1 each, or weighted)
    # R = {8..14} = Paley T7 (weight 1 each)
    # z0 -> A, R -> z0
    # Between A and R: we want z0 to be a king (so every r in R has an in-neighbor in A),
    # AND we want NO a in A to beat many vertices of R (so a's coverage is small),
    # AND we want NO r in R to beat many vertices of A (so r's coverage is small)!
    # Wait: by double counting, e(A->R) + e(R->A) = |A|*|R|!
    # If A->R is 1-regular (each r has 1 in-neighbor in A, each a has 1 out-neighbor in R),
    # then each r beats 6 of A! So r covers 4 of R + 6 of A = 10/14!
    # To make BOTH a and r cover as little as possible, make A->R roughly half of A x R!
    # Wait: if each a in A beats half of R (~3.5), then a covers 4 of A + 3.5 of R = 7.5/14 > 1/2!!
    # AND each r in R covers 4 of R + 3.5 of A = 7.5/14 > 1/2!!
    # WAIT A SECOND!!
    # SUM OVER ALL v in P (BOTH A AND R):
    #   sum_{v in P} p(v) * p(N+[v] cap P) >= 1/2 p(P)^2!!
    # So SOME v in P has p(N+[v] cap P) >= 1/2 p(P)!
    # In a tournament where EVERY vertex of P is a king, A* >= 1/2 p(P) AUTOMATICALLY!
    # To make A* < 1/2 p(P), the vertices of P with coverage >= 1/2 p(P) MUST NOT BE KINGS of T!
    # Let's try: A = {1} (weight 10, sink in A) + {2..4} (weight 0, T3 beating R),
    # wait: if z0 -> A and R -> {1}, then {1} is NOT beaten by z0 alone, it's beaten by R too!
    # Wait: for v* in P to NOT be a king, there MUST be u in V(T) with u -> N+[v*] (i.e. u -> v* AND u -> N+(v*)).
    # If u = z0, then N+[v*] <= A!
    # That means v* has NO out-neighbors in R, so EVERY r in R beats v*!
    # Let's test random + adversarial tournaments where some vertices of A are non-kings!
    rng = random.Random(999)
    min_r = 2.0
    for trial in range(500):
        nA = rng.randint(2, 6)
        nR = rng.randint(2, 6)
        n = 1 + nA + nR
        z0 = 0
        A = list(range(1, 1 + nA))
        R = list(range(1 + nA, n))
        adj = [set() for _ in range(n)]
        for a in A:
            adj[z0].add(a)
        for r in R:
            adj[r].add(z0)
        for grp in [A, R]:
            for i in range(len(grp)):
                for j in range(i + 1, len(grp)):
                    if rng.random() < 0.5:
                        adj[grp[i]].add(grp[j])
                    else:
                        adj[grp[j]].add(grp[i])
        # Make A[0] have NO out-neighbors in R (so A[0] can be non-king, dominated by z0)
        for a in A:
            for r in R:
                if a == A[0]:
                    adj[r].add(a)
                else:
                    if rng.random() < 0.3:
                        adj[a].add(r)
                    else:
                        adj[r].add(a)
        ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=100)
        if ratio < min_r:
            min_r = ratio
    print(f"[Hostile tournaments] 500 trials, min M-safe ratio = {min_r:.6f}")

# Test 2: Exact adversarial construction for a tournament trying to break A* + max(A*, H*) >= p(P)
def test_explicit_nonking_tournament():
    # Put p(A0) = 100 (or T_m with weight 100), make A0 non-king by having z0 -> A0 and A0 -> A1 (small),
    # R -> A0, R -> A1 (Wait: if R -> A0 and R -> A1, then R beats A0 which has weight 100!)
    # So to prevent R from beating A0, we need A0 -> R!
    # BUT if A0 -> r for some r in R, then z0 CANNOT beat N+[A0] because r -> z0!!
    # WAIT A SECOND!!
    # Read that again!!
    # If u = z0 dominates N+[v*], then N+[v*] <= A, so v* has NO out-neighbors in R,
    # so EVERY r in R beats v*!!
    # Wait: what if v* has weight 0, and N+(v*) <= A has weight 100, and R -> v* but N+(v*) -> R?!
    # TRY THAT!!
    # v* = a0 (weight 0), N+(a0) = {a1, a2, a3} (weight 10 each = 30),
    # z0 -> {a0, a1, a2, a3} (so z0 dominates N+[a0], making a0 NOT a king!!),
    # a1, a2, a3 -> R (so R does NOT beat a1, a2, a3!! Wait: then a1, a2, a3 ARE kings and beat R!!),
    # To make a1, a2, a3 NOT kings: have a0 -> a1, a2, a3 AND z0 -> a0, a1, a2, a3...
    # Wait: if a1 -> R, then z0 does NOT dominate N+[a1]! Who can dominate N+[a1]? Only another vertex in A!
    # Let's check! In ANY tournament T, take a KING k* of T[A]?! No, z0 beats all of A, so z0 beats EVERY king of T[A] that doesn't beat all of R... wait: if a in A beats r in R, z0 does NOT beat r, so z0 does NOT dominate N+[a]!
    # What if NO vertex of A beats R? Then z0 is NOT a king (cannot reach R)!
    # So for z0 to be a king, EVERY r in R must have an in-neighbor in A!
    # Let's test if ANY tournament of size n <= 12 can get ratio < 0.55!
    rng = random.Random(1234)
    min_r = 2.0
    for trial in range(300):
        # Build layered A = A_top (weight 0, beats A_bot, loses to R) U A_bot (heavy, loses to A_top, beats R? no)
        # Just try random sparse A->R with A_bot having 0 arcs to R
        n = 11
        z0 = 0
        A = [1, 2, 3, 4, 5]
        R = [6, 7, 8, 9, 10]
        adj = [set() for _ in range(n)]
        for a in A:
            adj[z0].add(a)
        for r in R:
            adj[r].add(z0)
        # T5 on A and R
        for grp in [A, R]:
            for i in range(5):
                for j in range(i + 1, 5):
                    if rng.random() < 0.5:
                        adj[grp[i]].add(grp[j])
                    else:
                        adj[grp[j]].add(grp[i])
        # Only A[0], A[1] beat some of R; A[2], A[3], A[4] lose to all of R
        for r in R:
            for a in A[2:]:
                adj[r].add(a)
            for a in A[:2]:
                if rng.random() < 0.6:
                    adj[a].add(r)
                else:
                    adj[r].add(a)
        ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=120)
        if ratio < min_r:
            min_r = ratio
    print(f"[Layered non-king tournaments] 300 trials, min M-safe ratio = {min_r:.6f}")

# Test 3: Check what |B|=4, alpha<=2 C4-proxy-cycle graphs can even ESCAPE Lane 238 Regimes (a)-(i)
# Let's test hostile B4-C4 graphs with z0=z1 and z0!=z1 where R0 U S0 is NOT in N+[y]
def test_b4_hostile_sliver():
    # Construct hostile graphs where:
    # - B={0,1,2,3}, z0=4 blocks I0={0,2}
    # - z0 -> {0,1} (U_B={2,3}) OR z0 -> {0,1,2} (U_B={3}) OR z0 -> {0,1,2,3} (U_B=empty)
    # - Try to minimize max(A*, 0.5*(A* + H*)) / p(P)
    rng = random.Random(7777)
    min_r = 2.0
    worst_info = None
    for nK in [5, 6, 7, 8, 9]:
        for _ in range(150):
            inst = random_b4_c4_instance(nK, rng, mode=rng.choice(["ub0", "ub1", "ub2"]))
            if inst is None:
                continue
            n, adj, z0 = inst
            # Check that I1={1,3} is also blocked (so z1 exists)
            out1_I1 = {0, 1, 2, 3} | adj[1] | adj[3]
            out2_I1 = set(out1_I1)
            for w in out1_I1:
                out2_I1 |= adj[w]
            if len(out2_I1) == n:
                continue  # I1 is a QK
            ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=100)
            if ratio < min_r:
                min_r = ratio
                worst_info = (n, ratio, nav, nhit, len(set(range(4)) - adj[z0]))
    print(f"[Hostile B4-C4 both-I0-I1-blocked] min M-safe ratio = {min_r:.6f}, worst={worst_info}")

if __name__ == "__main__":
    test_hostile_tournament()
    test_explicit_nonking_tournament()
    test_b4_hostile_sliver()
