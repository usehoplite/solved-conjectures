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

    # Let b_r = fraction of B beat by R0, 1-b_r = fraction of B non-adj to R0 (since N^-(R0) cap B = empty!)
    # For every (r, s, b) with r perp b and r perp s, alpha<=2 => either b->s or s->b!
    # Let t_SB_all = fraction of (S0, B) where S0 -> B (or S0 perp B weighted 1/2), and (1 - t_SB_all) <= fraction where B -> S0!
    # Specifically, for pairs (r, b) with r perp b, {r, b} covers ALL of B (or at least b_r + b'_r = b), 0.5*r, p_RS*s, AND (1 - t_SB_all)*s (from b->s)!
    # Wait: if b_r = 1 (all R0 -> B), then nu_{R0} gets 1.0*b + 0.5*r + (p_RS + 0.5*p_perp)*s!
    # More generally, averaging over r in R0:
    #   - I_r gets: (b_r + 0.5*(1 - b_r))*b + 0.5*r + (p_RS + 0.5*p_perp)*s + (q_RA + 0.5*q_perp)*a
    #   - Q*_r = {r, b_r*} (for r with U_B(r) non-empty, or {r} if empty) gets:
    #       b + 0.5*r + p_RS*s + (1 - b_r)*(1 - t_SB_all)*(1 - p_RS)*s ... wait: even simpler, on (r perp b) cap (r perp s), b->s has prob >= (1 - t_SB_all)!
    #     Actually, for ANY b in U_B(r) and ANY s in S0, b->s gives coverage in {r, b}, while s->b gives coverage in I_s!
    b_r = rng.random() # prob(R0 -> B)
    t_SB_all = rng.random() # prob(S0 -> B) + 0.5*prob(S0 perp B)
    t_AB_all = rng.random() # prob(A_K -> B) + 0.5*prob(A_K perp B)
    # For strict B->W: prob(B->S0) >= max(0, 1 - 2*t_SB_all)? No: if u->b (p1), u perp b (p2), b->u (p3),
    # then t = p1 + 0.5*p2, so p3 = 1 - p1 - p2 <= 1 - t, and p3 >= max(0, 1 - 2*t)??
    # Wait: p1 + 0.5*p2 + p3 = 1 - 0.5*p2 >= 0.5! Let's sample (p1, p2, p3) directly for S0-B and A_K-B!
    s1, s2 = sorted([rng.random(), rng.random()])
    sb_out, sb_perp, sb_in = s1, s2 - s1, 1.0 - s2
    a1, a2 = sorted([rng.random(), rng.random()])
    ab_out, ab_perp, ab_in = a1, a2 - a1, 1.0 - a2
    # Av bounds:
    A_list = [b + 0.5 * r]
    if r > 1e-12:
        # I_r averaged over r in R0
        A_list.append((0.5 + 0.5 * b_r) * b + 0.5 * r + (p_RS + 0.5 * p_perp) * s + (q_RA + 0.5 * q_perp) * a)
        # Q*_r = {r, b_r*} averaged over r in R0:
        # Covers ALL B, 0.5 R0, plus on S0: max(p_RS, (1-b_r)*sb_in), on A_K: max(q_RA, (1-b_r)*ab_in)
        # Actually if b_r < 1, {r, b} covers p_RS + (1-p_RS)*sb_in if independent, or at least max(p_RS, sb_in)!
        # Wait: {r, b} is only available when b_r < 1! If we take b_r * I_r + (1 - b_r) * {r, b}:
        # When r -> b (prob b_r): r covers b! When r perp b (prob 1-b_r): {r, b} covers b AND max(p_RS, sb_in)*s + max(q_RA, ab_in)*a!
        A_list.append(b + 0.5 * r + (b_r * (p_RS + 0.5*p_perp) + (1.0 - b_r) * max(p_RS, sb_in)) * s
                      + (b_r * (q_RA + 0.5*q_perp) + (1.0 - b_r) * max(q_RA, ab_in)) * a)
    if s > 1e-12:
        A_list.append((sb_out + 0.5 * sb_perp) * b + 0.5 * s + (p_SR + 0.5 * p_perp) * r + (h_SA + 0.5 * h_perp) * a)
    if a > 1e-12:
        A_list.append((ab_out + 0.5 * ab_perp) * b + 0.5 * a + (q_AR + 0.5 * q_perp) * r + (h_AS + 0.5 * h_perp) * s)
    if a + r + s > 1e-12:
        A_list.append(0.5 * (a + r + s) + ((0.5 + 0.5 * b_r) * r + (sb_out + 0.5 * sb_perp) * s + (ab_out + 0.5 * ab_perp) * a) * b / (a + r + s))
    A = max(A_list)

    val = max(A, 0.5 * (A + H))
    if val < min_val:
        min_val = val
        worst = (a, b, r, s, b_hit, t_SB, p_RS, p_SR, p_perp, A, H)

print(f"Case 2A (z0=z1) over 200k random configs: min_val = {min_val:.6f}")
print("worst:", tuple(round(x, 4) for x in worst))
