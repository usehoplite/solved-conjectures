import random

def test_3block_model():
    """
    Test the exact 3-block model relative to z0 in K^(0) (blocking I0={b0,b2}):
    P = A0 U S0 U R0, with a + s + r = 1, r > a, and beta = p(B_P) < 1/2.
    Suppose B_P = {b0} <= A0 (so b0 = a, worst case where A0 has no extra vertices,
    and every vertex of S0 has b0 -> S0, while every vertex of R0 has R0 -> b0 or R0 non-adj b0!).
    Let:
      - fraction f_SR of R0 x S0 has S0 -> R0
      - fraction f_RS of R0 x S0 has R0 -> S0
      - fraction f_NE of R0 x S0 has R0 non-adj S0  (f_SR + f_RS + f_NE = 1)
      - fraction g_RB of R0 has R0 -> b0, and (1 - g_RB) has R0 non-adj b0 (remember b0 -/-> R0!).
    Candidates (ALL heavy-M safe if weight on z0 is <= 1/2!):
      C1: nu_KP (m = 0):
          0.5*(r + s) + (r * (g_RB + 0.5*(1 - g_RB)) / (r + s)) * a
          Wait: if (1-g_RB) of R0 is non-adj to b0, then {r, b0} is an indep QK covering a + s + 0.5*r!
      C2: mu1(z0) [weight 1 if z0 not in M]:
          a + 0.5*s + f_SR * r
      C3: nu_R0 (m = 0):
          0.5*r + (g_RB + 0.5*(1 - g_RB))*a + (f_RS + 0.5*f_NE)*s
          (Even stronger if 1-g_RB > 0: {r, b0} covers a + s + 0.5*r!)
      C4: nu_RS (non-edge pairs {r, y} in R0 x S0, m = 0, valid when f_NE > 0):
          For a non-edge pair {r, y}: covers (g_RB)*a [Wait: if r non-adj b0, b0 is adj to y (b0->y), so
          {r,y} might miss b0 if r non-adj b0, wait: if r non-adj b0 then {r,b0} ALREADY covers a+s+0.5*r!],
          plus 0.5*r (from r in R0) + 0.5*s (from y in S0) + any cross arcs!
          Specifically, in the worst case for nu_RS (where r->b0 for all r, i.e. g_RB=1):
          {r, y} covers: a (from r->b0!) + 0.5*r (from r) + 0.5*s (from y) = a + 0.5*(r+s) = 0.5 + 0.5*a > 0.5!!
    WAIT A SECOND! LOOK AT C4 WHEN g_RB = 1!!
    Let's test ALL (a, s, r, f_SR, f_RS, f_NE, g_RB) right now!
    """
    rng = random.Random(42)
    min_zeroM = 1.0
    min_heavyM = 1.0
    worst_zM = None
    worst_hM = None
    for _ in range(200000):
        a = rng.uniform(0.0, 0.499)
        r = rng.uniform(a + 1e-6, 1.0 - a)
        s = 1.0 - a - r
        if s <= 1e-6: continue
        u1, u2 = rng.random(), rng.random()
        if u1 > u2: u1, u2 = u2, u1
        f_SR, f_RS, f_NE = u1, u2 - u1, 1.0 - u2
        g_RB = rng.choice([0.0, 0.5, 1.0, rng.random()])

        # C1: nu_KP
        c1 = 0.5 * (r + s) + (r * (0.5 + 0.5 * g_RB) / (r + s)) * a
        # C2: mu1(z0)
        c2 = a + 0.5 * s + f_SR * r
        # C3: nu_R0 (with {r, b0} option if g_RB < 1 -> single QK {r, b0} covers a + s + 0.5*r!)
        c3 = 0.5 * r + (0.5 + 0.5 * g_RB) * a + (f_RS + 0.5 * f_NE) * s
        c_rb = (a + s + 0.5 * r) if g_RB < 0.999999 else 0.0
        # C4: nu_RS (only if f_NE > 0)
        # Note: if g_RB == 1, every r in R0 has r->b0, so {r, y} covers a + 0.5*r + 0.5*s = 0.5 + 0.5*a!
        # If g_RB < 1, we ALREADY have {r, b0} covering a + s + 0.5*r = 0.5 + 0.5*(a + s) > 0.5!!
        c4 = (g_RB * a + 0.5 * r + 0.5 * s) if f_NE > 1e-9 else 0.0

        best_zM = max(c1, c2, c3, c_rb, c4)
        best_hM = max(c1, c3, c_rb, c4, 0.5*(c2 + c1), 0.5*(c2 + c3), 0.5*(c2 + c4))
        if best_zM < min_zeroM:
            min_zeroM = best_zM
            worst_zM = (a, s, r, f_SR, f_RS, f_NE, g_RB, c1, c2, c3, c_rb, c4)
        if best_hM < min_heavyM:
            min_heavyM = best_hM
            worst_hM = (a, s, r, f_SR, f_RS, f_NE, g_RB, c1, c2, c3, c_rb, c4)
    print(f"3-block model (200k samples):")
    print(f"  min zeroM  = {min_zeroM:.6f}, worst={tuple(round(x,4) for x in worst_zM)}")
    print(f"  min heavyM = {min_heavyM:.6f}, worst={tuple(round(x,4) for x in worst_hM)}")

test_3block_model()
