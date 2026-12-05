from fractions import Fraction

# Wait: shifting c0*(v) by lambda * (d^-(v) - d^+(v)) is equivalent to EVERY vertex sending lambda along every out-arc!
# Even better: we can ALSO have high-d^+ vertices (which have HUGE negative charge at lambda > 0!)
# OR we can send DIFFERENT rates along out-arcs based on (d^-(u), vtype(u))!
# Wait: if EVERY vertex u sends base rate lambda along every out-arc, PLUS extra rate e_k >= 0 if u is in W_k with c0_tilde > 0:
# Then EVERY arc u -> w carries rate R(u) = lambda + e(u)!
# Look at what happens to a vertex v with (d_in, alpha, vtype, d_out):
#   tilde_c0*(v) = alpha - (1 - lambda)*d_in - lambda*d_out - (3 + 1_{V1}) - db(v)
# Look at the two extremes:
#   - If d_out is LARGE, -lambda*d_out makes tilde_c0*(v) VERY NEGATIVE!
#   - What if v is a RECEIVER from a sender u in W_k (so alpha(v) <= k)?
#     Then v has tilde_c0*(v) <= k - (1 - lambda)*d_in - lambda*d_out_min - (3 + 1_{V1}) - db(v),
#     AND v receives at most d_in * e_k extra charge (since the base lambda was ALREADY included in tilde_c0*!)
#     So total charge of v is:
#       c1*(v) <= k - (1 - lambda - e_k)*d_in - lambda*d_out_min - (3 + 1_{V1}) - db(v)!!
#
# WAIT A SECOND!! LOOK AT THAT FORMULA!!
# Let R_k = lambda + e_k be the TOTAL rate sent per out-arc by a sender in W_k!
# Then:
#   - For a SENDER u in W_k:
#     c1*(u) = alpha(u) - d_in(u) - (3 + 1_{V1}) - db(u) - R_k * d_out(u) + (in-charge >= lambda * d_in(u)!)
#     HOLD ON!! A sender u ALSO RECEIVES lambda * d_in(u) from its in-neighbors (since EVERY vertex sends >= lambda)!
#     So for a sender u in W_k:
#       c1*(u) = alpha(u) - (1 - lambda)*d_in(u) - (3 + 1_{V1}) - db(u) - R_k * d_out(u)
#   - For a NON-SENDER receiver w (receiving from k_min, so alpha(w) <= k_min):
#     w sends lambda * d_out(w) >= lambda * d_out_min(w)!!
#     AND w receives at most d_in(w) * R_{k_min}!!
#     So:
#       c1*(w) <= k_min - (1 - R_{k_min})*d_in(w) - lambda*d_out_min(w) - (3 + 1_{V1}) - db(w)!!
#
# OH!! OH!! OH!! STOP AND STARE AT THAT!!
# When lambda = 1/3 (or 1/2), EVERY non-sender w in V0 has d_out_min = 3, so -lambda * d_out_min = -1 (or -3/2) EXTRA NEGATIVE SLACK!!
# AND every non-sender w in V1 with d_out = 1 has db = 3!
# AND every non-sender w in V1 with d_out = 2 has db = 1 (for d_in <= 4) and -2*lambda!
# Let's test this EXACT formula over (lambda, R_1, R_2, R_3, R_4, R_5, ...) for D_max = 9, 10, 11!!

def test_euler_shift(D_max, lam, R_map):
    # Rule: EVERY vertex u sends rate(u) along each of its d_out(u) out-arcs, where:
    #   rate(u) = max(lam, R_map.get(d_in(u), lam)) if u is a sender (i.e. tilde_c0*(u) > 0), else lam!
    # Wait: to be 100% rigorous and check ALL states, let's check BOTH:
    #   (A) Every vertex u sends R(u) = R_map[d_in(u)] if u is in a sending state (or even simpler: EVERY vertex in W_k sends R_k >= lam!)
    # WAIT A SECOND!!
    # What if EVERY vertex in W_k ALWAYS sends R_k (regardless of alpha or V0/V1), where R_k >= lam?!
    # Let's check that! If EVERY vertex in W_k sends R_k per out-arc:
    #   For ANY vertex v with (d_in, alpha, vtype, d_out):
    #   - v sends d_out * R_{d_in}
    #   - What is the MAXIMUM v can receive from its d_in in-neighbors?
    #     Let k_min be the minimum d_in among v's in-neighbors!
    #     Then alpha(v) <= k_min!
    #     AND every in-neighbor of v has d_in >= k_min, so sends at most max_{j >= k_min} R_j!
    #     (If R_1 >= R_2 >= ... >= R_{D_max}, then every in-neighbor sends at most R_{k_min}!)
    #   - Therefore, for EVERY vertex v in the ENTIRE graph (sender OR receiver, NO case split needed!!):
    #       c1*(v) <= alpha(v) - d_in - (3 + 1_{V1}) - db(v) + d_in * R_{k_min} - d_out * R_{d_in}
    #     subject to alpha(v) <= k_min (and if d_in == 1, alpha(v) == k_min? Wait: if d_in == 1, N^-(v)={p}, so k_min = d^-(p) = alpha(v)!!)!
    #
    # WHOA!! STOP EVERYTHING!!
    # IF d_in == 1 (v in W_1), THEN N^-(v) = {p} HAS ONLY ONE VERTEX p, SO k_min = d^-(p) = alpha(v)!!
    # THAT MEANS A W_1 VERTEX WITH alpha(v) = 9 ONLY RECEIVES FROM A W_9 VERTEX (WHICH SENDS R_9, NOT R_1!!)!
    # IT DOES **NOT** RECEIVE R_1!! IT RECEIVES R_9!!
    #
    # LET'S COMPUTE THE EXACT WORST c1*(v) ACROSS ALL (d_in, alpha, k_min, vtype, d_out)!!
    worst = Fraction(-999)
    pos_states = []
    zero_states = []
    for d_in in range(1, D_max + 1):
        for k_min in range(1, D_max + 1):
            a_min = k_min if d_in == 1 else 0
            a_max = k_min
            # Max rate received from an in-neighbor with d_in >= k_min
            r_in = max(R_map[j] for j in range(k_min, D_max + 1))
            r_out = R_map[d_in]
            for alpha in range(a_min, a_max + 1):
                for vtype in ['V0', 'V1']:
                    d_out_min = 3 if vtype == 'V0' else 1
                    for d_out in range(d_out_min, 6):
                        c0 = Fraction(alpha - d_in - (3 if vtype == 'V0' else 4))
                        db = 3 if d_out == 1 else (1 if (d_out == 2 and d_in <= 4) else 0)
                        c1s = c0 - db + d_in * r_in - d_out * r_out
                        if c1s > worst:
                            worst = c1s
                        if c1s > 0:
                            pos_states.append((d_in, k_min, alpha, vtype, d_out, c1s))
                        elif c1s == 0:
                            zero_states.append((d_in, k_min, alpha, vtype, d_out))
    print(f"D_max={D_max}, R={[str(R_map[k]) for k in range(1, D_max+1)]}: worst={worst}, #pos={len(pos_states)}, #zero={len(zero_states)}")
    for x in pos_states[:10]:
        print("  POS:", x)

# Let's test D_max = 9 with R_k decreasing from W_1 to W_9!!
# Try R = [4/3, 4/3, 1, 1, 1, 1, 1, 1, 1]? Wait: for k_min=1, d_in=9, alpha=1, V0, d_out=3:
# c1 = 1 - 9 - 3 + 9*(4/3) - 3*(R_9) = -11 + 12 - 3*R_9 = 1 - 3*R_9!
# IF R_9 = 1/3, THEN 1 - 3*(1/3) = 0!!
# AND for W_1 at alpha = 9 (so k_min = 9!), v receives ONLY 1 * R_9 = 1/3!!
# Wait: at alpha = 9, d_in = 1, V0, d_out = 3: c0 = 5, receives R_9 = 1/3, sends 3*R_1 -> needs 3*R_1 >= 16/3 -> R_1 = 16/9!
# Let's test with a quick LP / grid search in Python!

test_euler_shift(9, Fraction(1,3), {1: Fraction(5,3), 2: Fraction(4,3), 3: Fraction(1), 4: Fraction(1), 5: Fraction(2,3), 6: Fraction(2,3), 7: Fraction(2,3), 8: Fraction(2,3), 9: Fraction(2,3)})
test_euler_shift(9, Fraction(1,2), {1: Fraction(3,2), 2: Fraction(4,3), 3: Fraction(1), 4: Fraction(1), 5: Fraction(1), 6: Fraction(1), 7: Fraction(1), 8: Fraction(1), 9: Fraction(1)})
test_euler_shift(10, Fraction(1,2), {1: Fraction(3,2), 2: Fraction(3,2), 3: Fraction(4,3), 4: Fraction(1), 5: Fraction(1), 6: Fraction(1), 7: Fraction(1), 8: Fraction(1), 9: Fraction(1), 10: Fraction(1)})
