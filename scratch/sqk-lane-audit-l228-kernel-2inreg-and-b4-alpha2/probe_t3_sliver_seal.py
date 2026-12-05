import random
from fractions import Fraction

# 1. Test Target 3.1 continuous-limit LP WITH nu_RS_pair + exact alpha<=2 coupling on A_K!
# Remember: for every non-edge (r, s) in R x S and every a in A_K:
#   if a not in N^+[{r, s}], then r -/-> a and s -/-> a, and (a -> r or a -> s),
#   so g(a, r) >= 0.5, g(a, s) >= 0.5, and g(a, r) + g(a, s) >= 1.5!
# Let c_RS_AK = Pr_{a in AK, (r,s) in NE}[a in N^+[{r, s}]].
# Then for the (1 - c_RS_AK) fraction of (a, r, s) where a not in N^+[{r, s}]:
#   g(a, r) + g(a, s) >= 1.5!
# While for the c_RS_AK fraction where a in N^+[{r, s}], g(a, r) + g(a, s) >= 0!
# Therefore, whenever fNE > 0 (and on the NE pairs):
#   gAK_R_ne + gAK_S_ne >= 1.5 * (1 - c_RS_AK)  ==>  c_RS_AK >= 1 - (gAK_R_ne + gAK_S_ne) / 1.5!
# Let's test if adding nu_RS_pair with this EXACT alpha<=2 bound closes 100% of the continuous limit!

def test_sliver_with_nu_rs_pair():
    rng = random.Random(230999)
    min_best = 1e9
    worst = None
    for _ in range(100000):
        aB = rng.uniform(0.0, 0.499)
        w = [rng.random() for _ in range(4)]
        sw = sum(w)
        b0, b1, b2, b3 = [aB * x / sw for x in w]
        if b1 + b3 > b0 + b2:
            b0, b1, b2, b3 = b1, b2, b3, b0

        rem = 1.0 - aB
        u1, u2 = sorted([rng.random(), rng.random()])
        aK = rem * u1
        r = rem * (u2 - u1)
        s = rem * (1.0 - u2)
        if r < 1e-6 or s < 1e-6: continue

        x1, x2 = sorted([rng.random(), rng.random()])
        c_cl, c_3, c_1 = x1, x2 - x1, 1.0 - x2
        r_cl, r_3, r_1 = r * c_cl, r * c_3, r * c_1

        fNE = rng.uniform(0.01, 1.0)
        fSR = rng.uniform(0.0, 1.0 - fNE)
        fRS = 1.0 - fNE - fSR
        # Restrict to the actual sliver:
        if fSR + 0.25 * fNE >= 0.5 or fRS + 0.5 * fNE >= 0.5:
            continue
        gSR = fSR + 0.5 * fNE
        gRS = fRS + 0.5 * fNE

        gAK_R = rng.random(); gR_AK = 1.0 - gAK_R
        gAK_S = rng.random(); gS_AK = 1.0 - gAK_S
        # alpha(D) <= 2 coupling on A_K:
        c_RS_AK = max(0.0, min(1.0, 1.0 - (gAK_R + gAK_S) / 1.5))

        alpha2 = rng.random()
        alpha0 = rng.random()

        phi_mu1 = 0.5 * aB + 0.5 * aK + (fSR - 0.5) * r
        bp_nuR = (r_3 * 0.5 * (b0 - b3) + r_1 * 0.5 * (b2 - b1)) / r
        phi_nuR = bp_nuR + (gR_AK - 0.5) * aK + (gRS - 0.5) * s

        bp_nuS = -0.5 * (b1 + b3) + ((1.0 - alpha2) - 0.5) * b2 + ((1.0 - alpha0) - 0.5) * b0
        phi_nuS = bp_nuS + (gS_AK - 0.5) * aK + (gSR - 0.5) * r

        phi_nuAK = -0.5 * aB + (gAK_R - 0.5) * r + (gAK_S - 0.5) * s

        # nu_RS_pair: averages {r, s} over non-edges (r, s) in R x S!
        # On R: >= 0.5 (since r covers >= 0.5 of N^0_R(s) and s covers fSR/(1-fNE) > 0.5 of adj R!)
        # On S: >= 0.5 (since S is semicomplete!)
        # On A_K: covers c_RS_AK >= 1 - (gAK_R + gAK_S)/1.5!
        # On B_P: r covers at least bp_nuR (in fact R_clean covers b0 or b2, so >= 0.5*min(b0,b2)!)
        phi_nuRS_pair = bp_nuR + (c_RS_AK - 0.5) * aK

        best_nu = max(phi_nuR, phi_nuS, phi_nuAK, phi_nuRS_pair)
        best_mix = max(best_nu, 0.5 * phi_mu1 + 0.5 * best_nu)
        if best_mix < min_best:
            min_best = best_mix
            worst = (aB, aK, r, s, fSR, fRS, fNE, gAK_R, gAK_S, c_RS_AK, phi_mu1, phi_nuR, phi_nuS, phi_nuAK, phi_nuRS_pair)

    print(f"[Target 3.1 sliver WITH nu_RS_pair + alpha<=2 AK coupling] min_best = {min_best:.6f}")
    if worst and min_best < 0:
        aB, aK, r, s, fSR, fRS, fNE, gAR, gAS, cAK, pm, pr, ps, pa, prs = worst
        print(f"  aB={aB:.3f} aK={aK:.3f} r={r:.3f} s={s:.3f} | fSR={fSR:.3f} fRS={fRS:.3f} fNE={fNE:.3f}")
        print(f"  gAK_R={gAR:.3f} gAK_S={gAS:.3f} c_RS_AK={cAK:.3f}")
        print(f"  mu1={pm:.4f} nuR={pr:.4f} nuS={ps:.4f} nuAK={pa:.4f} nuRS_pair={prs:.4f}")

test_sliver_with_nu_rs_pair()
