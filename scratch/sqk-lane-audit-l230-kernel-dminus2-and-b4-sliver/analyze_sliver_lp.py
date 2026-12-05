import random
from fractions import Fraction

# Let's test the EXACT graph-coupled 4-block inequality!
# Variables (normalized so a + b + r + s = 1, b < 1/2):
#   b = p(A_B) in [0, 1/2)
#   a = p(A_K) >= 0
#   r = p(R_0) > 0
#   s = p(S_0) > 0
# Between R_0 and S_0:
#   f_SR + f_RS + f_NE = 1, f_NE > 0, f_SR < 1/2, f_RS < f_SR
#   (and Lane 228 already closed f_SR + f_NE/4 >= 1/2 and f_RS + f_NE/2 >= 1/2!)
#
# Now look at the coverage of our EXPLICIT M-safe QK distributions!
# Remember: z0 may be in M, so ANY convex combination with total weight <= 1/2 on {z0}-containing QKs is M-safe!
# Wait: EVERY king in A_K, R_0, S_0 is in P (disjoint from M!), so {a}, {r}, {s}, {r, s} are ALL 100% M-safe!
#
# Let's compute the EXACT lower bounds on each distribution:
#  1) nu_{z0, S0} (contains z0, so weight <= 1/2):
#       cov >= b + a + (1/2) s + f_SR * r
#  2) nu_{z0} (contains z0, weight <= 1/2):
#       cov >= b + a
#  3) nu_{R0}^+ (100% M-safe):
#       cov >= (1/2) r + (f_RS + f_NE/2) s + g_RA * a + g_RB * b
#  4) nu_{S0} (100% M-safe, assuming S_0 subseteq K_P):
#       cov >= (1/2) s + f_SR * r + g_SA * a + g_SB * b
#  5) nu_{AK} (100% M-safe, singletons/non-edge pairs in A_K):
#       cov >= (1/2) a + g_AR * r + g_AS * s + g_AB * b
#  6) nu_{NE} (100% M-safe, averages {r, s} over non-edges (r, s) in E_NE):
#       WAIT: What is the coverage of nu_{NE} on R_0 and S_0?!
#       Careful! In general, the marginals of E_NE on R_0 and S_0 might NOT be uniform p(r)/r and p(s)/s!
#       HOWEVER:
#       For ANY SINGLE non-edge (r*, s*) in E_NE:
#         {r*, s*} covers (N^+[r*] U N^+(s*)) cap R_0, (N^+[s*] U N^+(r*)) cap S_0,
#         (N^+(r*) U N^+(s*)) cap A_K, and (N^+(r*) U N^+(s*)) cap A_B!
#       Wait: what about averaging {r, s} over E_NE?
#       Even simpler: for a FIXED r in R_0, let S_NE(r) = {s in S_0 : (r, s) in E_NE}.
#       WAIT: In nu_{R0}^+, we ALREADY picked (r, y*(r)) for each r with S_NE(r) != empty!
#       AND what is the Lemma 3.1 coupling for (r, s) in E_NE and a in A_K?!
#         For EVERY a in A_K and EVERY (r, s) in E_NE:
#           1_{r->a or s->a} + 1_{a->r} + 1_{a->s} >= 1!
#         Therefore, if we average over a in A_K (prob p(a)/a) and (r, s) in E_NE (prob p(r)p(s)/(f_NE*r*s)):
#           Let h_NE_A = E_{(r,s) in NE, a in AK}[1_{r->a or s->a}]  (so h_NE_A <= g_RA + g_SA? No, on the NE marginal!)
#           Let h_A_R  = E_{(r,s) in NE, a in AK}[1_{a->r}]
#           Let h_A_S  = E_{(r,s) in NE, a in AK}[1_{a->s}]
#           THEN: h_NE_A + h_A_R + h_A_S >= 1!!
#
# WAIT A SECOND! Let's check in the UNIFORM-MARGINAL case (where E_NE has uniform marginals on R_0 and S_0,
# so h_A_R = g_AR, h_A_S = g_AS, and nu_NE covers >= (1/2) r + (1/2) s + h_NE_A * a)!
# Let's test if the 5 distributions ALWAYS have an M-safe convex combination >= 1/2!

def test_uniform_marginal_coupled():
    rng = random.Random(42)
    worst = 1.0
    worst_params = None
    for _ in range(200000):
        # Sample sliver parameters:
        f_ne = rng.uniform(0.01, 0.98)
        f_sr = rng.uniform(0.0, min(0.5 - 0.25 * f_ne, 1.0 - f_ne))
        f_rs = 1.0 - f_ne - f_sr
        if f_rs >= f_sr or f_rs + 0.5 * f_ne >= 0.5:
            continue
        b = rng.uniform(0.0, 0.499)
        rem = 1.0 - b
        u1, u2 = sorted([rng.random(), rng.random()])
        a = rem * u1
        r = rem * (u2 - u1)
        s = rem * (1.0 - u2)
        # Between A_K and R_0: g_AR + g_RA + g_NE_AR = 1 (worst case no digons)
        # Between A_K and S_0: g_AS + g_SA + g_NE_AS = 1
        # Lemma 3.1 coupling: h_NE_A + g_AR + g_AS >= 1 (on NE marginals)
        # Also g_RA + g_NE_AR/2 is covered by R_0 on A_K (via {r, a} non-edges!)
        g_AR = rng.uniform(0.0, 1.0)
        g_RA = rng.uniform(0.0, 1.0 - g_AR)
        g_NE_AR = 1.0 - g_AR - g_RA
        g_AS = rng.uniform(0.0, 1.0)
        g_SA = rng.uniform(0.0, 1.0 - g_AS)
        g_NE_AS = 1.0 - g_AS - g_SA
        h_NE_A = max(0.0, 1.0 - g_AR - g_AS)
        # Check M-safe distributions:
        # D1 = nu_{z0, S0} (weight <= 1/2): cov1 = b + a + 0.5*s + f_sr*r
        # D2 = nu_{NE}     (100% M-safe):  cov2 = 0.5*r + 0.5*s + h_NE_A*a
        # D3 = nu_{AK}     (100% M-safe):  cov3 = 0.5*a + (g_AR + 0.5*g_NE_AR)*r + (g_AS + 0.5*g_NE_AS)*s
        # D4 = nu_{R0}^B   (100% M-safe, Lemma 3.4!): cov4 = 0.5*b + 0.5*r + f_rs*s + g_RA*a
        # D5 = nu_{R0}^S   (100% M-safe):  cov5 = 0.5*r + (f_rs + 0.5*f_ne)*s + g_RA*a
        # D6 = nu_{R0}^A   (100% M-safe):  cov6 = 0.5*r + f_rs*s + (g_RA + 0.5*g_NE_AR)*a
        cov1 = b + a + 0.5 * s + f_sr * r
        cov2 = 0.5 * r + 0.5 * s + h_NE_A * a
        cov3 = 0.5 * a + (g_AR + 0.5 * g_NE_AR) * r + (g_AS + 0.5 * g_NE_AS) * s
        cov4 = 0.5 * b + 0.5 * r + f_rs * s + g_RA * a
        cov5 = 0.5 * r + (f_rs + 0.5 * f_ne) * s + g_RA * a
        cov6 = 0.5 * r + f_rs * s + (g_RA + 0.5 * g_NE_AR) * a
        best_100 = max(cov2, cov3, cov4, cov5, cov6)
        best_msafe = max(best_100, 0.5 * cov1 + 0.5 * best_100)
        if best_msafe < worst:
            worst = best_msafe
            worst_params = (b, a, r, s, f_ne, f_sr, f_rs, g_AR, g_AS, h_NE_A, cov1, cov2, cov3, cov4)
    print(f"Uniform-marginal coupled worst M-safe cov: {worst:.6f}")
    if worst_params:
        b, a, r, s, f_ne, f_sr, f_rs, g_AR, g_AS, h_NE_A, cov1, cov2, cov3, cov4 = worst_params
        print(f"  b={b:.3f} a={a:.3f} r={r:.3f} s={s:.3f} | f_ne={f_ne:.3f} f_sr={f_sr:.3f} f_rs={f_rs:.3f}")
        print(f"  g_AR={g_AR:.3f} g_AS={g_AS:.3f} h_NE_A={h_NE_A:.3f} | covs=({cov1:.3f}, {cov2:.3f}, {cov3:.3f}, {cov4:.3f})")

test_uniform_marginal_coupled()
