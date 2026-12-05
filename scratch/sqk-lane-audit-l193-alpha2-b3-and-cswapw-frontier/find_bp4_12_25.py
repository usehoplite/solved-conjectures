import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact
from explore_b3 import get_kings_and_qks, check_jss

def eval_restricted_bp_lp(b_cnt, nP, adj):
    # Every b < b_cnt is in B_P (paired with v* in M, so hits v*).
    # Every x >= b_cnt is in K_P (king, hits nothing in M).
    # Also check non-adj pairs in K_P (if any) as valid QKs!
    qks = []
    hits_vstar = []
    for b in range(b_cnt):
        qks.append((b,))
        hits_vstar.append(True)
    for x in range(b_cnt, nP):
        qks.append((x,))
        hits_vstar.append(False)
    for i in range(b_cnt, nP):
        for j in range(i+1, nP):
            if not ((adj[i] >> j) & 1) and not ((adj[j] >> i) & 1):
                qks.append((i, j))
                hits_vstar.append(False)
    k = len(qks)
    c = [0]*k + [1]
    A_ub = [
        [1]*k + [0],
        [1 if h else 0 for h in hits_vstar] + [1]
    ]
    b_ub = [1, 1]
    for v in range(nP):
        row = [0]*k + [1]
        for idx, Q in enumerate(qks):
            cov = 0
            for u in Q: cov |= (1 << u) | adj[u]
            if (cov >> v) & 1: row[idx] = -1
        A_ub.append(row); b_ub.append(0)
    st, val, sol = solve_lp_exact(c, A_ub, b_ub)
    return val

# Hill-climb / SA on tournaments of size nP=9 with |B_P|=4!
def search_bp4_obstruction(b_cnt=4, nP=9, seed=42):
    rng = random.Random(seed)
    best_t = Fraction(1)
    best_adj = None
    for restart in range(25):
        adj = [0]*nP
        # random tournament on nP
        for i in range(nP):
            for j in range(i+1, nP):
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        cur_t = eval_restricted_bp_lp(b_cnt, nP, adj)
        for step in range(200):
            # flip a random arc
            u = rng.randrange(nP)
            v = rng.randrange(nP)
            if u == v: continue
            if u > v: u, v = v, u
            old_u, old_v = adj[u], adj[v]
            if (adj[u] >> v) & 1:
                adj[u] ^= (1 << v); adj[v] |= (1 << u)
            else:
                adj[v] ^= (1 << u); adj[u] |= (1 << v)
            nxt_t = eval_restricted_bp_lp(b_cnt, nP, adj)
            if nxt_t <= cur_t or rng.random() < 0.05:
                cur_t = nxt_t
                if cur_t < best_t:
                    best_t = cur_t
                    best_adj = adj[:]
                    print(f"  restart={restart} step={step}: t={best_t}")
                    if best_t < Fraction(1, 2):
                        return best_t, best_adj
            else:
                adj[u], adj[v] = old_u, old_v
    return best_t, best_adj

best_t, best_adj = search_bp4_obstruction(4, 9, seed=196)
print(f"Found |B_P|=4, nP=9: t = {best_t}, adj = {best_adj}")

if best_t < Fraction(1, 2):
    # Compute dual weights w on P and w(v*)!
    # Minimize sum_v w_v + w_vstar? Better: solve dual LP directly:
    # Variables: w_0..w_8 >= 0, m >= 0 (weight of v*), eps.
    # Normalize sum w_v + m = 1? No, in JointStrongSim dual:
    # w(N^+[Q] cap P) - m * 1_{v* in Q} <= (sum w - m)/2 - eps for all Q, with sum w + m = 1.
    nP = 9
    b_cnt = 4
    c = [0]*(nP + 1) + [1]
    A_ub = [[1]*(nP + 1) + [0], [-1]*(nP + 1) + [0]]
    b_ub = [1, -1]
    for i in range(nP):
        row = [Fraction(-1, 2)]*nP + [Fraction(1, 2)] + [Fraction(1)]
        cov = (1 << i) | best_adj[i]
        for v in range(nP):
            if (cov >> v) & 1: row[v] += 1
        if i < b_cnt:
            row[nP] -= 1
        A_ub.append(row); b_ub.append(0)
    st, eps, sol = solve_lp_exact(c, A_ub, b_ub)
    w = sol[:nP]
    m = sol[nP]
    # Scale to integers
    den = 1
    from math import gcd
    for val in w + [m]:
        den = den * val.denominator // gcd(den, val.denominator)
    wi = [int(v * den) for v in w]
    mi = int(m * den)
    print(f"Dual weights: w_P = {wi}, w(v*) = {mi}, sum_P={sum(wi)}, eps={eps}")
    for i in range(nP):
        cov = (1 << i) | best_adj[i]
        val_i = sum(wi[v] for v in range(nP) if (cov >> v) & 1) - (mi if i < b_cnt else 0)
        print(f"  Q=({i}{',v*' if i<b_cnt else ''}): Phi={val_i} vs (w(P)-w(M))/2 = {Fraction(sum(wi)-mi, 2)}")

    # Now EMBED this 9-vertex P + v* into a REAL source-free alpha<=2 digraph D!
    # We need:
    #  - vertices 0..3 are NON-KINGS with V \ N[b] = {v*} (so every b in 0..3 must have some z_b NOT 2-reached by b!).
    #  - Wait: if v* = 9 is non-adjacent to 0,1,2,3, then for 0..3 to NOT 2-reach v*, we need:
    #    every x in N^+(b) cap P has x -/-> v*!
    #    AND v* needs in-neighbors (source-free!) from K_P (or outside P)!
    #  - If we add a vertex y in V \ (P U {v*}), e.g. y = 10, or use x in K_P -> v*:
    #    Let's check which vertices in K_P can have x -> v* without letting b 2-reach v*!
    print("\nChecking real alpha<=2 embeddings of this 12/25 obstruction:")
    # For each b in 0..3, which x in K_P are NOT in N^+(b)?
    for b in range(b_cnt):
        in_from_K = [x for x in range(b_cnt, nP) if (best_adj[x] >> b) & 1]
        out_to_K = [x for x in range(b_cnt, nP) if (best_adj[b] >> x) & 1]
        print(f"  b={b}: N^-(b) cap K_P = {in_from_K}, N^+(b) cap K_P = {out_to_K}")
    # Check intersection of N^-(b) cap K_P over all b in 0..3:
    common_in = [x for x in range(b_cnt, nP) if all((best_adj[x] >> b) & 1 for b in range(b_cnt))]
    print(f"  Common in-neighbors in K_P to all B_P: {common_in}")

    # Embed into n=11 or 12: P={0..8}, v*=9, and extra king(s) {10, ...} to make v* and K_P kings and B_P non-kings!
    # Specifically, add z = 10 (king) with:
    #   - z -> all B_P (so b -/-> z), z -> v*, v* -> all K_P? No, v* shouldn't cover K_P!
    #   - Wait: if v* -> z and z -> all P, then v* 2-reaches ALL of P (so v* is a king!) while v* has NO out-neighbors in P!!
    #   - And for b in B_P to be NON-KINGS (failing to 2-reach v*):
    #     no out-neighbor of b can have an arc to v*.
    #     So give z -> v* (Wait: then b -> z is forbidden, so z -> b for all b in B_P!)
    #     AND for every x in K_P: x -> z (so x 2-reaches v* via x -> z -> v*, AND x 2-reaches all P via x -> z -> P, so EVERY x in K_P is a KING!!).
    #     Wait: if x -> z for all x in K_P, and b -> x, then b -> x -> z (so b 2-reaches z, NOT v*! Because b -> x -> z -> v* is distance 3!!).
    #     OH!! CHECK THAT!!
    #     Let's build that 11-vertex digraph (P=0..8, v*=9, z=10):
    #       - On P (0..8): exact best_adj!
    #       - v* = 9: non-adjacent to 0..3; v* -> 10; for x in 4..8: x -> 9? NO, if b -> x -> 9 then b 2-reaches 9!
    #         So 9 -> x? No, then v* covers x!
    #         Wait: if 9 is NON-ADJACENT to x, then {9, x} is independent, and {b, x} is adj so alpha<=2 holds?
    #         Check {0, 9, x}: 0 is adj to x, so {0, 9, x} is NOT independent!
    #         What about {9, x, y} for x, y in K_P? K_P is a tournament, so x, y are adjacent!
    #         Wait: what if 9 <-> 10 (digon!), 10 -> all 0..3, and for all x in 4..8: x -> 10 and 9 is non-adj to x (or 10 -> x too? Wait: if 10 <-> x, then 9 -> 10 -> x so 9 2-reaches all K_P, and 10 -> b so 9 -> 10 -> b so 9 2-reaches all B_P!)
    #     LET'S BUILD THIS 11-VERTEX DIGRAPH AND CHECK ITS EXACT KINGS, ALPHA, AND FULL JSS!
    nD = 11
    adjD = best_adj[:] + [0, 0]
    vstar, z = 9, 10
    # v* <-> z
    adjD[vstar] |= (1 << z)
    adjD[z] |= (1 << vstar)
    # z -> all 0..8, AND for x in 4..8: x -> z (so z <-> x)
    for v in range(nP):
        adjD[z] |= (1 << v)
    for x in range(b_cnt, nP):
        adjD[x] |= (1 << z)
    # Check alpha(D) <= 2:
    # Pairs non-adjacent: (v*, b) for b in 0..3, and (v*, x) for x in 4..8.
    # Since P = 0..8 is a TOURNAMENT (all pairs adjacent!), V \ N[v*] = P is a CLIQUE!
    # So NO independent set of size 3 can exist!! alpha(D) = 2!!
    kings, qks = get_kings_and_qks(nD, adjD)
    B = [v for v in range(nD) if v not in kings]
    t_full = check_jss(nD, adjD, qks)
    print(f"11-vertex embedding D11: kings={kings}, B={B}, |qks|={len(qks)}, full JSS t* = {t_full}")
    # Which QKs in D11 have Phi >= (w(P)-w(M))/2 under the 12/25 dual weights (wi + [mi, 0])?!
    wD = wi + [mi, 0]
    thresh = Fraction(sum(wi) - mi, 2)
    breaking_qks = []
    for Q in qks:
        cov = 0
        for u in Q: cov |= (1 << u) | adjD[u]
        phi = sum(wD[v] for v in range(nP) if (cov >> v) & 1) - (mi if vstar in Q else 0)
        if phi >= thresh:
            breaking_qks.append((Q, phi))
    print(f"QKs breaking the 12/25 Farkas dual (Phi >= {thresh}):")
    for Q, phi in breaking_qks:
        print(f"  Q={Q}: Phi={phi}")
