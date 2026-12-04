#!/usr/bin/env python3
"""
Independent reconstruction of an oriented (0 digons), B-covered-irreducible digraph W
with Delta(D_bar) <= 3, alpha(D) <= 2, T = {0,1,2}, |S_ok| = n-3,
refuting V x S_ok LP >= 1/2 (exact Fraction < 1/2 for both w >= 0 and w' > 0),
while Plain WLQK >= 1/2 STILL holds via a 2-vertex QK {0, m} (0 in T, m in M_QK(0)).
"""
from fractions import Fraction

def build_W_refutation(z_per_block=11):
    # Let Z have 3 * z_per_block vertices (odd, say z_per_block=11 => |Z|=33, n=3+9+33=45, or z_per_block=25 => |Z|=75, n=87!)
    # Wait: let's test the cleanest possible construction WITHOUT even needing X, Y first,
    # OR with X, Y if needed!
    # Construction:
    #   T = {0, 1, 2} (directed C3: 0->1->2->0)
    #   M_u = {3+3u, 4+3u, 5+3u} for u in {0,1,2}:
    #     - M_u is a C3: m0->m1->m2->m0
    #     - u is non-adj to ALL 3 of M_u (deg in D_bar for u is 3!)
    #     - Wait: if u already has deg 3 in D_bar (the 3 edges to M_u), then u+1 CANNOT also be non-adj to M_u!
    #       Because u+1 already has 3 non-edges to M_{u+1}!
    #     AHA!! Good check! So instead, let M_u have size 2 (non-adj to u) + 1 non-edge from u+1 to M_u?
    #     Wait: if M_u has size 2 (say m0 -> m1), then for m1 to not be 2-reached by u, m0 -> m1 is fine,
    #     and for B-covered-irreducibility, any b -> u must lose to m0 or m1!
    #     Even better: let each u in T have ONLY 1 vertex m_u in M_QK(u)? No, then b -> u cannot beat m_u,
    #     so m_u -> b for all b -> u, which means m_u beats EVERYTHING except {u} u M(m_u)!
    #     Wait: if M_QK(u) = {m_{u,0}, m_{u,1}} (size 2, say m_{u,0} -> m_{u,1}):
    #     - u is non-adj to {m_{u,0}, m_{u,1}} (uses 2 of u's 3 non-edge slots!)
    #     - u+1 is non-adj to m_{u,0} (uses u+1's 3rd non-edge slot, and m_{u,0}'s 2nd non-edge slot!)
    #     CHECK NON-EDGE GRAPH D_bar on T u M (9 vertices: 3 in T, 6 in M):
    #     - u has 3 non-neighbors: m_{u,0}, m_{u,1}, and m_{u-1,0}! (deg = 3 <= 3!)
    #     - m_{u,0} has 2 non-neighbors: u and u+1! (Since u -> u+1 is an ARC, {u, u+1, m_{u,0}} is NOT a triangle!)
    #     - m_{u,1} has 1 non-neighbor: u! (deg = 1 <= 3!)
    #     - Is D_bar triangle-free (alpha(D) <= 2)?
    #       Every non-edge goes between T and M (bipartite!!), so D_bar is 100% TRIANGLE-FREE!!
    #     CHECK B-COVERED-IRREDUCIBILITY OF u wrt u-1:
    #     - u-1 -> u. We need u-1 to NOT B-cover u, i.e., some m in M_QK(u) must beat u-1!
    #     - Put m_{u,0} -> u-1! (And u-1 -> m_{u,1}!)
    #     - Check coverage of m_{u,0} on T:
    #       * non-adj to u (0)
    #       * non-adj to u+1 (0)
    #       * beats u-1 (w_T!)  => c_T = 1!!
    #     - Check coverage of m_{u,1} on T:
    #       * non-adj to u (0)
    #       * beats u+1 (w_T!) (since u -> u+1, m_{u,1} must beat u+1!)
    #       * loses to u-1 (0!) => c_T = 1!!
    #     BOTH m_{u,0} AND m_{u,1} HAVE c_T = 1!!
    #     AND NOW ADD Z (odd regular tournament of size z = 3*k, split into Z0, Z1, Z2)!
    #     Let's orient T vs Z so that each u beats fraction (1 - alpha) of Z, and each z beats fraction alpha of T!
    #     Wait: if each z in Z beats 1 of T (alpha = 1/3 < 1/2!) and loses to 2 of T:
    #       * cov(z) = (1/3)*W_T + ((z+1)/(2z))*W_Z!
    #       * For each u, u beats 2/3 of Z (so m_{u,0}, m_{u,1} beat 2/3 of Z) and loses to 1/3 of Z (Z_u -> u):
    #         For z in Z_u: to not B-cover u, z loses to m_{u,0} or m_{u,1} — split Z_u in half!
    #         So m_{u,0} and m_{u,1} each beat (2/3 + 1/6) = 5/6 of Z!
    #         Wait: (5/6)*W_Z + (1/3)*W_T < 1/2*W <=> (1/3)*W_Z < (1/6)*W_T <=> W_T > 2*W_Z (i.e. W_T > 2/3*W)!
    #         Check cov(z) when W_T = 0.70, W_Z = 0.30:
    #           cov(z) = (1/3)*0.70 + 0.5*0.30 = 0.2333 + 0.15 = 0.3833 < 0.50!!
    #           cov(m) = (1/3)*0.70 + (5/6)*0.30 = 0.2333 + 0.25 = 0.4833 < 0.50!!
    #     HOLD EVERYTHING!! DID THAT JUST WORK ON ONLY 3 + 6 + 9 = 18 VERTICES?!
    #     LET'S CHECK EVERY SINGLE CONDITION RIGHT NOW!!
    k = z_per_block # must be even so Z_u splits in half, or just let Z have size z = 3*k (odd, e.g. k=3 => z=9, or k=5 => z=15)
    # Let Z = {9 .. 9+3k-1}, Z_u = {9 + u*k .. 9 + (u+1)*k - 1}
    T = [0, 1, 2]
    M0 = [3, 4, 5] # m_{u,0} for u=0,1,2
    M1 = [6, 7, 8] # m_{u,1} for u=0,1,2
    Z = list(range(9, 9 + 3*k))
    Zu = [[Z[i] for i in range(3*k) if i % 3 == u] for u in range(3)]
    n = 9 + 3*k
    adj = [0] * n
    def add(a, b):
        assert a != b
        assert not ((adj[b] >> a) & 1), f"digon {a}<->{b}"
        adj[a] |= (1 << b)

    # 1. T: 0->1->2->0
    for u in range(3): add(u, (u+1)%3)

    # 2. M: inside M_u = {M0[u], M1[u]}: M0[u] -> M1[u]
    for u in range(3): add(M0[u], M1[u])
    # Between M_u and M_{u+1}: M_u -> M_{u+1}
    for u in range(3):
        v = (u+1)%3
        # M_u -> M_v EXCEPT M0[v] -> M1[u] (so M1[u], which beats v, loses to M0[v] and doesn't B-cover v!)
        add(M0[u], M0[v])
        add(M0[u], M1[v])
        add(M1[u], M1[v])
        add(M0[v], M1[u])

    # 3. T vs M:
    # Non-edges: (u, M0[u]), (u, M1[u]), (u+1, M0[u])
    # Remaining pairs:
    # - (M0[u], u-1): M0[u] -> u-1
    # - (M1[u], u+1): M1[u] -> u+1 (needed since u -> u+1!)
    # - (M1[u], u-1): u-1 -> M1[u]
    for u in range(3):
        add(M0[u], (u+2)%3)
        add(M1[u], (u+1)%3)
        add((u+2)%3, M1[u])

    # 4. T vs Z: Z_u -> u, and u -> Z \ Z_u
    for u in range(3):
        for z in Z:
            if z in Zu[u]: add(z, u)
            else: add(u, z)

    # 5. M vs Z:
    # For z in Z \ Z_u: u -> z, so BOTH M0[u] and M1[u] must beat z!
    # For z in Z_u: z -> u, so split Z_u: first half loses to M0[u] & beats M1[u], second half loses to M1[u] & beats M0[u]!
    for u in range(3):
        for z in Z:
            if z not in Zu[u]:
                add(M0[u], z); add(M1[u], z)
        for idx, z in enumerate(Zu[u]):
            if idx % 2 == 0:
                add(M0[u], z); add(z, M1[u])
            else:
                add(z, M0[u]); add(M1[u], z)

    # 6. D[Z]: regular tournament of odd order 3*k (3*k must be odd => k odd!)
    zlen = 3 * k
    assert zlen % 2 == 1
    for i in range(zlen):
        for d in range(1, (zlen + 1) // 2):
            add(Z[i], Z[(i + d) % zlen])

    # VERIFY ALL PROPERTIES!
    # (a) Strictly oriented (0 digons)
    for a in range(n):
        for b in range(n):
            if (adj[a] >> b) & 1:
                assert not ((adj[b] >> a) & 1), f"digon {a}<->{b}"
    # (b) Complement max degree <= 3 and triangle-free (alpha <= 2)
    nonadj = [0] * n
    max_dbar = 0
    for a in range(n):
        for b in range(n):
            if a != b and not ((adj[a] >> b) & 1) and not ((adj[b] >> a) & 1):
                nonadj[a] |= (1 << b)
        max_dbar = max(max_dbar, bin(nonadj[a]).count('1'))
    # check triangle-free in nonadj
    has_tri = False
    for a in range(n):
        for b in range(a+1, n):
            if (nonadj[a] >> b) & 1:
                if nonadj[a] & nonadj[b]:
                    has_tri = True
    # (c) Compute S_ok (kings) and T_actual = V \ S_ok
    allm = (1 << n) - 1
    reach2 = [0] * n
    for a in range(n):
        r = (1 << a) | adj[a]
        for b in range(n):
            if (adj[a] >> b) & 1: r |= adj[b]
        reach2[a] = r
    S_ok = [a for a in range(n) if reach2[a] == allm]
    T_act = [a for a in range(n) if reach2[a] != allm]
    # (d) Check B-covered-irreducible:
    # u in T_act is B-covered iff exists b -> u such that no m in M_QK(u) beats b!
    bcov = []
    for u in T_act:
        mqk = [v for v in range(n) if not ((reach2[u] >> v) & 1)]
        for b in range(n):
            if (adj[b] >> u) & 1:
                if all(not ((adj[m] >> b) & 1) for m in mqk):
                    bcov.append((u, b, mqk))
    # (e) Check weights: w_T = 700 (3 verts = 2100), w_Z = 900 // (3*k) -> use exact integers!
    # Let w(u) = 7 * k for u in T (W_T = 21*k), w(z) = 3 for z in Z (W_Z = 9*k), W = 30*k!
    w = [0] * n
    for u in T: w[u] = 7 * k
    for z in Z: w[z] = 3
    W = sum(w)
    max_cov = Fraction(0)
    arg_s = -1
    for s in S_ok:
        cov = sum(w[v] for v in range(n) if v == s or ((adj[s] >> v) & 1))
        f = Fraction(cov, W)
        if f > max_cov:
            max_cov = f; arg_s = s
    # Strictly positive weights w' = 100*w + 1
    wp = [100 * x + 1 for x in w]
    Wp = sum(wp)
    max_cov_p = max(Fraction(sum(wp[v] for v in range(n) if v == s or ((adj[s] >> v) & 1)), Wp) for s in S_ok)
    # Check 2-vertex QK Q = {0, M0[0]} = {0, 3}:
    q0 = 0; q1 = M0[0]
    is_indep = not ((adj[q0] >> q1) & 1) and not ((adj[q1] >> q0) & 1)
    is_qk = (reach2[q0] | reach2[q1]) == allm
    nplus_q = (1 << q0) | adj[q0] | (1 << q1) | adj[q1]
    cov_q = Fraction(sum(w[v] for v in range(n) if (nplus_q >> v) & 1), W)

    print(f"W_{n} (k={k}, |Z|={3*k}): max_dbar={max_dbar}, alpha<=2={not has_tri}, T={T_act}, |S_ok|={len(S_ok)}, bcov={len(bcov)}")
    print(f"  w>=0 (W={W}): max_{{s in S_ok}} cov = {max_cov} ({float(max_cov):.6f}) at s={arg_s} (< 1/2: {max_cov < Fraction(1,2)})")
    print(f"  w'>0 (W'={Wp}): max_{{s in S_ok}} cov = {max_cov_p} ({float(max_cov_p):.6f}) (< 1/2: {max_cov_p < Fraction(1,2)})")
    print(f"  2-vertex QK {{0, {q1}}}: indep={is_indep}, qk={is_qk}, cov={cov_q} ({float(cov_q):.6f}) (> 1/2: {cov_q > Fraction(1,2)})")

if __name__ == "__main__":
    for k in [3, 5, 7]:
        build_W_refutation(k)
