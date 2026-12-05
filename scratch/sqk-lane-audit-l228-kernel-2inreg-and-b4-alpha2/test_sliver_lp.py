import random

# Continuous-limit 4-block model:
# Blocks: A_B (weight aB), A_K (weight aK), R (weight r), S (weight s)
# aB + aK + r + s = 1, aB < 0.5, aB >= 0, aK >= 0, r > 0, s > 0.
# Between any two distinct blocks X, Y in {AK, R, S}:
#   f_XY + f_YX + f_NE_XY = 1 (worst case: no digons).
# Let g_XY = f_XY + 0.5 * f_NE_XY (the effective coverage of Y by I_x, x in X!).
# Notice the EXACT IDENTITY:
#   g_XY + g_YX = (f_XY + 0.5 f_NE_XY) + (f_YX + 0.5 f_NE_XY) = f_XY + f_YX + f_NE_XY = 1 !!
# Let's check the 4 heavy-M-safe distributions:
#   D1 = 0.5 * mu1(z0) + 0.5 * nu_KP
#   D2 = 0.5 * mu1(z0) + 0.5 * nu_S
#   D3 = 0.5 * mu1(z0) + 0.5 * nu_R
#   D4 = 0.5 * mu1(z0) + 0.5 * nu_AK
#   D5 = nu_KP  (worst case: -0.5 * aB, or with I0->R forbidden!)
#   D6 = nu_S   (when aB is small!)
#   D7 = nu_R
#   D8 = nu_AK
#   D9 = 0.5 * mu1(z0) + 0.5 * (nu_R_S_opt)
# Wait: let's compute the EXACT worst-case (over all valid g_XY in [0,1] with g_XY + g_YX = 1,
# f_SR <= g_SR, f_RS <= g_RS, f_NE = 2*(g_SR - f_SR) = 2*(g_RS - f_RS) >= 0)
# of max(D1, D2, D3, D4, D6, D7, D8)!

rng = random.Random(2302026)
min_best = 1e9
worst_cfg = None

for _ in range(200000):
    aB = rng.uniform(0, 0.499)
    rem = 1.0 - aB
    u1, u2 = rng.random(), rng.random()
    if u1 > u2: u1, u2 = u2, u1
    aK = rem * u1
    r = rem * (u2 - u1)
    s = rem * (1.0 - u2)
    if r < 1e-6 or s < 1e-6: continue

    # Sliver parameters between R and S:
    fNE = rng.uniform(0.0, 1.0)
    fSR = rng.uniform(0.0, 1.0 - fNE)
    fRS = 1.0 - fNE - fSR
    gSR = fSR + 0.5 * fNE
    gRS = fRS + 0.5 * fNE # = 1 - gSR

    # Parameters between AK and R, AK and S:
    gAK_R = rng.random(); gR_AK = 1.0 - gAK_R
    gAK_S = rng.random(); gS_AK = 1.0 - gAK_S

    # Surplus of mu1(z0) (uses {z0, y} for y in S):
    # Covers 100% of A_B and A_K, >=50% of S, fSR of R:
    phi_mu1 = 0.5 * aB + 0.5 * aK + (fSR - 0.5) * r

    # Surplus of nu_S (uses I_s for s in S, worst case -0.5 on A_B):
    phi_nuS = -0.5 * aB + (gS_AK - 0.5) * aK + (gSR - 0.5) * r

    # Surplus of nu_R (uses I_r for r in R, worst case -0.5 on A_B):
    phi_nuR = -0.5 * aB + (gR_AK - 0.5) * aK + (gRS - 0.5) * s

    # Surplus of nu_AK (uses I_a for a in AK, worst case -0.5 on A_B):
    phi_nuAK = -0.5 * aB + (gAK_R - 0.5) * r + (gAK_S - 0.5) * s

    # Surplus of nu_KP (weighted average of nu_AK, nu_R, nu_S by aK, r, s):
    phi_nuKP = -0.5 * aB

    # All heavy-M-safe mixtures: lambda * mu1 + (1-lambda) * nu_X with lambda in [0, 0.5]
    # Since linear in lambda, max over lambda in [0, 0.5] is at lambda=0 or lambda=0.5!
    best_nu = max(phi_nuS, phi_nuR, phi_nuAK, phi_nuKP)
    best_mix = max(best_nu, 0.5 * phi_mu1 + 0.5 * best_nu)

    if best_mix < min_best:
        min_best = best_mix
        worst_cfg = (aB, aK, r, s, fSR, fRS, fNE, gAK_R, gAK_S, phi_mu1, phi_nuS, phi_nuR, phi_nuAK)

print(f"Min best heavy-M-safe surplus over 200,000 random configs: {min_best:.6f}")
if worst_cfg:
    aB, aK, r, s, fSR, fRS, fNE, gAK_R, gAK_S, pm, ps, pr, pa = worst_cfg
    print(f"  aB={aB:.3f} aK={aK:.3f} r={r:.3f} s={s:.3f} | fSR={fSR:.3f} fRS={fRS:.3f} fNE={fNE:.3f} | gAK_R={gAK_R:.3f} gAK_S={gAK_S:.3f}")
    print(f"  phi_mu1={pm:.4f} phi_nuS={ps:.4f} phi_nuR={pr:.4f} phi_nuAK={pa:.4f}")
