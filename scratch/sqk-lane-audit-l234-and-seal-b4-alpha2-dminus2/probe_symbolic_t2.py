import random

# Check Case 2A (z0 = z1):
# Variables: a, b, r, s >= 0, a+b+r+s = 1
# Edge densities (all in [0,1]):
#   f_RS in [0, 1]: fraction of (R0, S0) covered by R0->S0 + 1/2 (R0 perp S0)
#   g_SR in [0, 1]: fraction of (S0, R0) covered by S0->R0  (note: if e_perp is non-edge frac, f_RS + g_SR = 1 - e_perp/2, and g_SR + e_perp/2 = 1 - f_RS)
#   Wait: let p_RS = prob(R->S), p_SR = prob(S->R), p_perp = prob(R perp S), with p_RS + p_SR + p_perp >= 1!
#   Similarly for (R0, A_K): q_RA + q_AR + q_perp >= 1
#   Similarly for (S0, A_K): h_SA + h_AS + h_perp >= 1
#   Notice: in H_1 = mu_{S0} ({z0, s} for s in S0), z0 ALREADY covers ALL of A_K!
#   Wait: does {z0, s} cover ALL of B?
#     z0 covers B \ U_B(z0), and D[S0 U U_B(z0)] is semicomplete!
#     Let b_hit = p(B \ U_B(z0)), b_miss = p(U_B(z0)), b = b_hit + b_miss.
#     Let t_SB = prob(S0 -> U_B(z0)), then prob(U_B(z0) -> S0) >= 1 - t_SB (semicomplete!).
#     So:
#       - mu_{S0} ({z0, s} over s in S0) gets: a + b_hit + t_SB * b_miss + 0.5*s + p_SR * r
#       - mu_{U_B} ({z0, x} over x in U_B(z0)) gets: a + b_hit + 0.5*b_miss + (1 - t_SB) * s
#       - Q*_{z0} gets: a + b
#       - nu_{R0} (I_r over r in R0) gets: 0.5*b + 0.5*r + (p_RS + 0.5*p_perp)*s + (q_RA + 0.5*q_perp)*a
#       - Q*_R (covering ALL B + 0.5 R0) gets: b + 0.5*r
#       - nu_{S0} (I_s over s in S0) gets: 0.5*s + (p_SR + 0.5*p_perp)*r + (h_SA + 0.5*h_perp)*a + t_SB*b_miss
#       - nu_{K_P} (I_u over u in A_K U R0 U S0) gets: 0.5*(a+r+s) + 0.5*r*b / (a+r+s)

rng = random.Random(42)
min_val = 1.0
worst = None
for _ in range(200000):
    # sample simplex
    xs = sorted([0.0, rng.random(), rng.random(), rng.random(), 1.0])
    a, b, r, s = xs[1]-xs[0], xs[2]-xs[1], xs[3]-xs[2], xs[4]-xs[3]
    # enforce remaining regime or general! Let's test GENERAL (ALL a,b,r,s >= 0)!
    b_hit = b * rng.random()
    b_miss = b - b_hit
    t_SB = rng.random()
    # simplex for (p_RS, p_SR, p_perp)
    p1, p2 = sorted([rng.random(), rng.random()])
    p_RS, p_SR, p_perp = p1, p2 - p1, 1.0 - p2
    q1, q2 = sorted([rng.random(), rng.random()])
    q_RA, q_AR, q_perp = q1, q2 - q1, 1.0 - q2
    h1, h2 = sorted([rng.random(), rng.random()])
    h_SA, h_AS, h_perp = h1, h2 - h1, 1.0 - h2

    # Hit bounds:
    H_list = [a + b]
    if s > 1e-12:
        H_list.append(a + b_hit + t_SB * b_miss + 0.5 * s + p_SR * r)
    if b_miss > 1e-12:
        H_list.append(a + b_hit + 0.5 * b_miss + (1.0 - t_SB) * s)
    H = max(H_list)

    # Av bounds:
    A_list = [b + 0.5 * r]
    if r > 1e-12:
        A_list.append(0.5 * b + 0.5 * r + (p_RS + 0.5 * p_perp) * s + (q_RA + 0.5 * q_perp) * a)
    if s > 1e-12:
        A_list.append(0.5 * s + (p_SR + 0.5 * p_perp) * r + (h_SA + 0.5 * h_perp) * a + t_SB * b_miss)
    if a + r + s > 1e-12:
        A_list.append(0.5 * (a + r + s) + 0.5 * r * b / (a + r + s))
    if a > 1e-12:
        A_list.append(0.5 * a + (q_AR + 0.5 * q_perp) * r + (h_AS + 0.5 * h_perp) * s)
    A = max(A_list)

    val = max(A, 0.5 * (A + H))
    if val < min_val:
        min_val = val
        worst = (a, b, r, s, b_hit, t_SB, p_RS, p_SR, p_perp, A, H)

print(f"Case 2A (z0=z1) over 200k random configs: min_val = {min_val:.6f}")
print("worst:", tuple(round(x, 4) for x in worst))
