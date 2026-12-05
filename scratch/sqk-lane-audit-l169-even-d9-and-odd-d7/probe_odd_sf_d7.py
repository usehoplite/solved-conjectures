from fractions import Fraction

# Odd-order oriented sink-free Delta^- <= 7 (e = 0):
# Base charge:
#   c0(v) = alpha - d_in - 2  if v in V0
#   c0(v) = alpha - d_in - 3  if v in V1
# Valid states:
#   d_in in 1..7, alpha in 0..7 (if d_in==1, alpha >= 1)
#   V0: if d_out == 1 => alpha <= 1 and d_in >= 4 (so never a sender!)
#       thus any V0 sender has d_out >= 2!
#   V1: d_out >= 1
#
# Check Lane 169's Step-1 rules on Odd SF Delta^- <= 7:
# - W_1, W_2, W_3 senders (c0 > 0) send +1 per out-arc?
#   Wait: check receivers of W_3 sending +1!
#   If w receives from W_3 (k_min = 3), alpha(w) <= 3:
#     c0(w) <= 3 - d_in(w) - 2 = 1 - d_in(w).
#     If w receives +1 per in-arc: c1(w) <= 1 - d_in(w) + d_in(w) = +1 > 0!!
#   AHA! So W_3 CANNOT send +1! W_3 can send AT MOST 1/2!
#   Let's check W_3 sending 1/2:
#     c1(w) <= 1 - d_in(w) + (1/2) d_in(w) = 1 - d_in(w)/2!
#     At d_in(w) = 1 (w in W_1 cap V_0, alpha=3): c0(w) = 3 - 1 - 2 = 0, receives +1/2 => c1(w) = +1/2!
#     That's why Lane 169 had "W_1(alpha=3, V_0) -> 1/2" forwarding!!
#     If W_1(alpha=3, V_0) (which has d_out >= 2!) forwards 1/2 per out-arc:
#       its c1 becomes 0 + 1/2 - 2*(1/2) = -1/2 < 0!
#       and its out-neighbors have alpha <= 1, so c0 <= 1 - d_in - 2 = -1 - d_in, receiving <= d_in * 1 => c1 <= -1!
#
# Let's test exact rates for Odd SF Delta^- <= 7!
def check_odd_d7(r_map, use_l1_kill=True):
    print(f"\n=== ODD SF Delta^- <= 7: r_map={ {k: str(v) for k, v in r_map.items()} }, L1_kill={use_l1_kill} ===")
    pos_senders = []
    for d_in in range(1, 8):
        a_min = 1 if d_in == 1 else 0
        for alpha in range(a_min, 8):
            for vt in ['V0', 'V1']:
                d_out_min = 2 if (vt == 'V0' and alpha > 1) else 1
                for d_out in range(d_out_min, 8):
                    c0 = Fraction(alpha - d_in - (2 if vt == 'V0' else 3))
                    if c0 <= 0: continue
                    # Lane 164's 7-Step L1* Kill Shot:
                    # Wait: what does Lane 164's 7-Step L1* Kill Shot prove on odd SF (arbitrary Delta^-!)?
                    # Let's check! In Lane 164 Thm 2.3:
                    # For ANY u in V1 with d_out(u) == 1 (N^+(u)={w}):
                    #   beta(u) = d^+(u) + 3 = 4.
                    #   Does Delta_beta(u) >= 1 hold for ALL odd SF d^+(u) == 1?!
                    #   CHECK! If |S_u| == 4, then S_u = {s1, s2, s3, s4} (since |S_rem| >= 3 and |Q1| >= 1,
                    #   |R1| = |Q1| = 1, say Q1={q}, R1={r1}, S_rem={s1,s2,s3}!).
                    #   WAIT: in Lane 164 Thm 2.3, did it use Delta^- <= 6?!
                    #   NO!! Let's check: every s in S_u has N^-(s) = {w} (W1-child of w), and if Delta_beta=0,
                    #   |S_u| = 4, |R_1| = 1 => every s in S_u has N^+(s) <= {u, r1}!
                    #   Wait: we'll check the exact hypotheses of L1* Kill Shot in a second!
                    db = 1 if (use_l1_kill and vt == 'V1' and d_out == 1) else 0
                    c0s = c0 - db
                    if c0s <= 0: continue
                    c1s = c0s - d_out * r_map.get(d_in, Fraction(0))
                    if c1s > 0:
                        pos_senders.append((d_in, alpha, vt, d_out, c0, db, c1s))
    # Check receivers
    pos_recvs = []
    for k_min, rk in r_map.items():
        if rk <= 0: continue
        r_max_ge = max(r_map.get(j, Fraction(0)) for j in range(k_min, 8))
        for d_in in range(1, 8):
            for alpha in range(0, k_min + 1):
                if d_in == 1 and alpha == 0: continue
                for vt in ['V0', 'V1']:
                    d_out_min = 2 if (vt == 'V0' and alpha > 1) else 1
                    c0 = Fraction(alpha - d_in - (2 if vt == 'V0' else 3))
                    # Forward W_1(alpha=3, V0) -> 1/2
                    if d_in == 1 and alpha == 3 and vt == 'V0':
                        out_ch = d_out_min * Fraction(1, 2)
                    elif c0 > 0:
                        out_ch = d_out_min * r_map.get(d_in, Fraction(0))
                    else:
                        out_ch = Fraction(0)
                    c1 = c0 + d_in * r_max_ge - out_ch
                    if c1 > 0:
                        pos_recvs.append((k_min, d_in, alpha, vt, d_out_min, c0, d_in*r_max_ge, out_ch, c1))
    print(f"Positive senders ({len(pos_senders)}):")
    for x in pos_senders:
        print("  SENDER:", x)
    print(f"Positive receivers ({len(pos_recvs)}):")
    for x in pos_recvs[:10]:
        print("  RECV:", x)

check_odd_d7({1: Fraction(1), 2: Fraction(1), 3: Fraction(1, 2), 4: Fraction(1, 2)}, use_l1_kill=False)
check_odd_d7({1: Fraction(1), 2: Fraction(1), 3: Fraction(1, 2), 4: Fraction(1, 2)}, use_l1_kill=True)
check_odd_d7({1: Fraction(8, 7), 2: Fraction(1), 3: Fraction(1, 2), 4: Fraction(1, 2)}, use_l1_kill=True)
