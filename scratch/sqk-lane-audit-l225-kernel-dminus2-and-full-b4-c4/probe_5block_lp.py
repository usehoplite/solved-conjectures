import random

def test_5block():
    """
    Full 4-block-of-K + B_P continuous-limit test relative to z0 in K^(0) (blocking I0={b0,b2}):
    Suppose B_P = {b0} <= A0 (weight beta < 1/2), and K_P = A_K U S_K U R0 (weights aK, s, r, sum = 1 - beta).
    Worst-case arcs from/to b0:
      - b0 -> A_K, b0 -> S_K (so b0 is strict in-neighbor of A_K U S_K!)
      - R0 -> b0 (remember b0 -/-> R0; if R0 non-adj b0 then {r,b0} covers beta + aK + s + 0.5*r > 0.5!).
    Arcs inside K_P = A_K U S_K U R0 (alpha <= 2, S_K semicomplete):
      - Between A_K and R0: f_AR (A_K -> R0), f_RA (R0 -> A_K), f_neAR (non-adj)
      - Between A_K and S_K: f_AS (A_K -> S_K), f_SA (S_K -> A_K), f_neAS (non-adj)
      - Between R0 and S_K: f_RS (R0 -> S_K), f_SR (S_K -> R0), f_neRS (non-adj)
    Note: A_K and R0 can have non-edges, A_K and S_K can have non-edges, R0 and S_K can have non-edges,
    (subject to no independent triangle across A_K, S_K, R0).

    Candidates (all valid QKs!):
      1. nu_KP (m = 0):
         0.5*(1 - beta) + (r / (1 - beta)) * beta
      2. mu1(z0) (weight 1 if z0 not in M, <= 1/2 if z0 in M):
         beta + aK + 0.5*s + f_SR * r
      3. nu_R0 (m = 0):
         0.5*r + beta + (f_RA + 0.5*f_neAR)*aK + (f_RS + 0.5*f_neRS)*s
      4. nu_{A_K U R0} (m = 0, Lemma 3.2 on A_K U R0):
         0.5*(aK + r) + (r / (aK + r))*beta + (aK*(f_AS + 0.5*f_neAS) + r*(f_RS + 0.5*f_neRS)) / (aK + r) * s
      5. nu_RS (m = 0, non-edge pairs {r, y} in R0 x S_K, when f_neRS > 0):
         For {r, y}: covers beta (since r->b0!), 0.5*r, 0.5*s, plus any arcs to A_K (>= 0)!
         Wait: beta + 0.5*r + 0.5*s! (Notice if aK > 0, {r,y} might miss A_K!)
      6. nu_{A_K} (m = 0):
         0.5*aK + (f_AR + 0.5*f_neAR)*r + (f_AS + 0.5*f_neAS)*s
    Let's test 200,000 random 5-block configurations!
    """
    rng = random.Random(123)
    min_zM = 1.0
    min_hM = 1.0
    worst_zM = None
    worst_hM = None
    for _ in range(200000):
        beta = rng.uniform(0.0, 0.499)
        rem = 1.0 - beta
        u1, u2 = rng.random(), rng.random()
        if u1 > u2: u1, u2 = u2, u1
        aK, s, r = u1 * rem, (u2 - u1) * rem, (1.0 - u2) * rem
        if s < 1e-6 or r < 1e-6: continue
        # Require r > beta + aK (the sole remaining subcase p(R0) > p(A0)!)
        if r <= beta + aK: continue
        def rand_triple():
            x, y = rng.random(), rng.random()
            if x > y: x, y = y, x
            return x, y - x, 1.0 - y
        f_AR, f_RA, f_neAR = rand_triple()
        f_AS, f_SA, f_neAS = rand_triple()
        f_RS, f_SR, f_neRS = rand_triple()

        c1 = 0.5 * rem + (r / rem) * beta
        c2 = beta + aK + 0.5 * s + f_SR * r
        c3 = 0.5 * r + beta + (f_RA + 0.5 * f_neAR) * aK + (f_RS + 0.5 * f_neRS) * s
        c4 = 0.5 * (aK + r) + (r / (aK + r)) * beta + (aK * (f_AS + 0.5 * f_neAS) + r * (f_RS + 0.5 * f_neRS)) / (aK + r) * s
        c5 = (beta + 0.5 * r + 0.5 * s + max(f_RA, f_SA) * aK) if f_neRS > 1e-9 else 0.0
        c6 = (0.5 * aK + (f_AR + 0.5 * f_neAR) * r + (f_AS + 0.5 * f_neAS) * s) if aK > 1e-9 else 0.0

        best_zM = max(c1, c2, c3, c4, c5, c6)
        best_hM = max(c1, c3, c4, c5, c6, 0.5*(c2 + c1), 0.5*(c2 + c3), 0.5*(c2 + c4))
        if best_zM < min_zM:
            min_zM = best_zM
            worst_zM = (beta, aK, s, r, f_SR, f_RS, f_neRS, c1, c2, c3, c4, c5)
        if best_hM < min_hM:
            min_hM = best_hM
            worst_hM = (beta, aK, s, r, f_SR, f_RS, f_neRS, c1, c2, c3, c4, c5)
    print(f"5-block model with r > beta + aK (200k samples):")
    print(f"  min zeroM  = {min_zM:.6f}, worst={tuple(round(x,4) for x in worst_zM)}")
    print(f"  min heavyM = {min_hM:.6f}, worst={tuple(round(x,4) for x in worst_hM)}")

test_5block()
