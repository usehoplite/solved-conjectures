from fractions import Fraction

# ============================================================================
# 1. REPAIRED THEOREM B: Even-order oriented Delta^- <= 8 (zero SF assumption)
# ============================================================================
# Charge identity: sum_v c0*(v) = 0, where
#   c0*(v) = alpha(v) - d^-(v) - (3 if V0 else 4) - Delta_beta(v),
# with 0 <= alpha(v) <= Delta^- = 8, 1 <= d^-(v) <= 8.
# Known structural lemmas on even-order oriented min-CE (Delta^- <= 8):
#   - Lem B2: v in V0 => d^+(v) >= 3.
#   - Lem B3 (sharpened): d^+(v) = 1 => v in V1, |S_v| >= 8, Delta_beta(v) >= 3.
#       Cor B3: no d^+=1 vertex points to any d^+ <= 7 vertex.
#   - Lem B4 (repaired): d^+(v) = 2, d^-(v) <= 4 => v in V1, |S_v| >= 7, Delta_beta(v) >= 1.
#   - Lem B5 (repaired): v in W1 cap V0, d^+(v) = 3 => if Delta_beta(v) == 0,
#       then every w in N^+(v) has alpha(w) = 0 and >= 2 non-sending d^+=1 in-neighbors!
#
# Step-1 discharging rates (from W_k to each out-neighbor):
#   - W1 cap V0, d^+=3, Delta_beta=0 (special B5 sender): sends +4/3 per out-arc (total -4, c0 = alpha-4 <= 4 => c1* <= 0)!
#   - Other W1 (d^-=1): sends +1 per out-arc (wait: let's check W1 cap V0 d^+>=4: c0 <= 8-1-3 = 4, sends +1*4 = 4 => c1 <= 0!
#       W1 cap V1 d^+=1: Delta_beta>=3 => c0* <= 8-1-4-3 = 0! Non-sending!
#       W1 cap V1 d^+=2: Delta_beta>=1 => c0* <= 8-1-4-1 = 2, sends +1*2 = 2 => c1* <= 0!
#       W1 cap V1 d^+>=3: c0 <= 8-1-4 = 3, sends +1*3 = 3 => c1 <= 0!)
#   - W2 (d^-=2): sends +1 per out-arc:
#       W2 cap V0 (d^+>=3): c0 <= 8-2-3 = 3, sends +1*3 = 3 => c1 <= 0!
#       W2 cap V1 d^+=1: Delta_beta>=3 => c0* <= 8-2-4-3 = -1 < 0! Non-sending!
#       W2 cap V1 d^+=2: Delta_beta>=1 => c0* <= 8-2-4-1 = 1, sends +1*2 = 2 => c1* <= -1 < 0!
#       W2 cap V1 d^+>=3: c0 <= 8-2-4 = 2, sends +1*3 = 3 => c1 <= -1 < 0!
#   - W3 (d^-=3): sends +1 per out-arc? Wait: let's check if W3 sends +1 or +2/3!
#       W3 cap V0 (d^+>=3): c0 <= 8-3-3 = 2, sends +2/3*3 = 2 => c1 <= 0, OR sends +1*3 = 3 => c1 <= -1 < 0!
#       W3 cap V1 (d^+=2 => db>=1 => c0* <= 8-3-4-1 = 0; d^+>=3 => c0 <= 8-3-4 = 1)!
#       Wait: remember Lane 172 said: "every W1/W2 active receiver <= -1 < 0 and every W3/W4 sender <= -1/2 < 0"!
#       Let's check W3 sending +1 and W4 cap V0 sending +1/2 (or W3 sending +1, W4 sending +1/2)!
#       Check W4 cap V0 (d^+>=3): c0 <= 8-4-3 = 1, sending +1/2*3 = 3/2 => c1 <= -1/2 < 0!!
#       Check W3 cap V0 (d^+>=3): c0 <= 8-3-3 = 2, sending +1*3 = 3 => c1 <= -1 < 0!!
#       Check W3 cap V1 (d^+>=3): c0 <= 8-3-4 = 1, sending +1*3 = 3 => c1 <= -2 < 0!!
#       Check receivers! If max send rate (non-B5) is 1:
#       A receiver v with d^-(v) = k can receive at most k * 1 = k!
#       Wait: if v receives from a sender u, then u -> v. Can v ALSO have alpha(v) > 0?
#       Wait: if u -> v and u is a SENDER, does v receive +1 from u, AND what is c1(v)?
#       Wait: for a receiver v, it does NOT send, or it DOES send!
#       Let's check ALL states (d_in, vtype, d_out, alpha, db, n_b5_in, n_other_in)!
#       WAIT: If v receives from a B5 sender u, then BY LEMMA B5, alpha(v) = 0 AND v has >= 2 non-sending in-neighbors!
#       So if n_b5_in >= 1: alpha(v) = 0, and n_b5_in + n_other_in <= d_in - 2!
#       Then c1*(v) <= 0 - d_in - 3 + (d_in - 2) * Fraction(4, 3) = (d_in - 17)/3 <= -3 < 0!
#       What if n_b5_in == 0? Then EVERY sending in-neighbor sends AT MOST +1!
#       WAIT: If v receives +1 from ALL d_in in-neighbors, then v receives +d_in!
#       Then c0(v) + d_in = alpha(v) - d_in - (3 or 4) + d_in = alpha(v) - (3 or 4)!
#       HOLD ON! If v is in W1 cap V0 with alpha(v) = 4, and v does NOT send, wait:
#       IF v is in W1 cap V0 with d^+ >= 4, v SENDS +1 per out-arc (total -4), so c1(v) <= 4 - 1 - 3 + 1 - 4 = -3 < 0!
#       Wait: WHO sends?
#       Let's check EVERY vertex v with d^- in {1, 2, 3, 4} sending (when c0* > 0, or ALWAYS when d^+ >= 3)!

def verify_repaired_thm_b():
    D = 8
    # Rule:
    #   - Every v in W1 cap V0 with d^+=3, db=0 (B5-type): sends +4/3 per out-arc.
    #   - Every other v in W1 (except d^+=1, which has db>=3): sends +1 per out-arc.
    #   - Every v in W2 (except d^+=1): sends +1 per out-arc.
    #   - Every v in W3 (except d^+=1, and d^+=2 has db>=1): sends +1 per out-arc (if d^+>=3) or 0 (if d^+<=2).
    #   - Every v in W4 cap V0 (d^+>=3): sends +1/2 per out-arc.
    #   - All other vertices (W4 cap V1, W5..W8, and d^+=1): send 0.
    # Wait: what if a vertex v in W1..W4 sends ONLY when it has positive c0*, OR always?
    # Let's check BOTH! Remember: if v sends ALWAYS (when in the sender class), it can RECEIVE and still have c1 <= 0!
    # Wait: if v in W5..W8 receives +1 from every in-neighbor, then c1(v) = alpha(v) - d_in - (3 or 4) + d_in = alpha(v) - 3 or 4!
    # WHOA! WAIT A SECOND!
    # If v in W8 has alpha(v) = 8 and receives +1 from all 8 in-neighbors, then c1(v) = 8 - 8 - 3 + 8 = +5 > 0!!
    # WHY DOESN'T THAT HAPPEN?!
    # CHECK! If v has an in-neighbor u, and v is in S_x for alpha(v) vertices x:
    # EVERY such x must point to ALL of N^-(v)!!
    # So x -> u for EVERY u in N^-(v)!!
    # THEREFORE, FOR EVERY IN-NEIGHBOR u OF v:
    #   d^-(u) >= alpha(v)!!
    # OH!! MY!! GOD!! OF COURSE!!
    # THAT'S THE FUNDAMENTAL INEQUALITY OF ALPHA(v):
    #   For EVERY u in N^-(v):  d^-(u) >= alpha(v)!!
    # Because if v in S_x, then N^-(v) subseteq N^+(x), so x in N^-(u) for EVERY u in N^-(v)!
    # Since there are alpha(v) distinct such vertices x, EVERY u in N^-(v) has d^-(u) >= alpha(v)!!
    # CHECK WHAT THAT DOES IMMEDIATELY!!
    #   - If alpha(v) >= 5: EVERY u in N^-(v) has d^-(u) >= 5, so v receives ZERO charge!!
    #   - If alpha(v) == 4: EVERY u in N^-(v) has d^-(u) >= 4, so v receives ONLY from W4 (at most +1/2 per in-arc)!!
    #   - If alpha(v) == 3: EVERY u in N^-(v) has d^-(u) >= 3, so v receives ONLY from W3, W4!!
    #   - If alpha(v) == 2: EVERY u in N^-(v) has d^-(u) >= 2, so v receives ONLY from W2, W3, W4!!
    #   - If alpha(v) <= 1: v can receive from W1, W2, W3, W4!!

    states = 0
    pos_states = []
    max_w12_recv = Fraction(-100)
    max_w34_send = Fraction(-100)
    zero_states = []

    # Enumerate all (d_in, vtype, d_out_cat, alpha, b5_in)
    # vtype: 'V0' (d_out >= 3) or 'V1' (d_out >= 1)
    # d_out_cat: 1, 2, 3, 4 (where 4 represents >= 4)
    for d_in in range(1, D + 1):
        for vtype in ['V0', 'V1']:
            d_outs = [3, 4] if vtype == 'V0' else [1, 2, 3, 4]
            for d_out in d_outs:
                # Min Delta_beta from Lemmas B3, B4
                if d_out == 1:
                    db_min = 3
                elif d_out == 2 and d_in <= 4:
                    db_min = 1
                else:
                    db_min = 0
                for alpha in range(0, D + 1):
                    # Check if v can receive from B5 sender: only if alpha == 0 and d_in >= 3 (2 non-sending d^+=1 + u)
                    b5_opts = [False, True] if (alpha == 0 and d_in >= 3) else [False]
                    for has_b5 in b5_opts:
                        states += 1
                        base = 3 if vtype == 'V0' else 4
                        c0_star = Fraction(alpha - d_in - base - db_min)

                        # Outgoing rate per arc:
                        if d_in == 1 and vtype == 'V0' and d_out == 3 and db_min == 0:
                            send_rate = Fraction(4, 3)  # B5 special sender
                        elif d_in == 1 and d_out >= 2:
                            send_rate = Fraction(1)
                        elif d_in == 2 and d_out >= 2:
                            send_rate = Fraction(1)
                        elif d_in == 3 and d_out >= 3:
                            send_rate = Fraction(1)
                        elif d_in == 4 and vtype == 'V0':
                            send_rate = Fraction(1, 2)
                        else:
                            send_rate = Fraction(0)

                        sent = send_rate * d_out

                        # Max incoming charge: every u in N^-(v) has d^-(u) >= alpha!
                        if has_b5:
                            # At least 2 non-sending d^+=1 in-neighbors; remaining d_in - 2 send <= 4/3 each
                            max_recv = Fraction(d_in - 2) * Fraction(4, 3)
                        else:
                            if alpha >= 5:
                                max_in_rate = Fraction(0)
                            elif alpha == 4:
                                max_in_rate = Fraction(1, 2)
                            else: # alpha <= 3: W1(non-B5), W2, W3 send <= 1
                                max_in_rate = Fraction(1)
                            max_recv = d_in * max_in_rate

                        c1_star = c0_star - sent + max_recv

                        if c1_star > 0:
                            pos_states.append((d_in, vtype, d_out, alpha, has_b5, c0_star, sent, max_recv, c1_star))
                        if c1_star == 0:
                            zero_states.append((d_in, vtype, d_out, alpha, has_b5, send_rate, max_recv))
                        if max_recv > 0 and alpha <= 3:
                            # Active receiver from W1/W2 (alpha <= 2)
                            if alpha <= 2 and c1_star > max_w12_recv:
                                max_w12_recv = c1_star
                        if d_in in (3, 4) and send_rate > 0:
                            if c1_star > max_w34_send:
                                max_w34_send = c1_star

    print(f"Even Delta^-<=8: checked {states} states, #positive={len(pos_states)}")
    for p in pos_states[:10]:
        print("  POS:", p)
    print(f"  max W1/W2 active receiver (alpha<=2): {max_w12_recv}")
    print(f"  max W3/W4 sender: {max_w34_send}")
    print(f"  zero states ({len(zero_states)}):")
    for z in zero_states:
        print("   ZERO:", z)

verify_repaired_thm_b()

# ============================================================================
# 2. EVEN Delta^- = 9 SHARP DISCHARGING WALL
# ============================================================================
print("\n=== EVEN Delta^- = 9 WALL ===")
# Optimal receiver-safe rates r = (r1, r2, r3, r4, r5) = (11/9, 10/9, 1, 2/3, 1/3)
# Check receiver safety for each alpha = 1..5 on d_in = 9, V0:
#   alpha=1: c0 <= 1 - 9 - 3 = -11 => 9*r1 <= 11 => r1 <= 11/9
#   alpha=2: c0 <= 2 - 9 - 3 = -10 => 9*r2 <= 10 => r2 <= 10/9
#   alpha=3: c0 <= 3 - 9 - 3 = -9  => 9*r3 <= 9  => r3 <= 1
#   alpha=4: c0 <= 4 - 9 - 3 = -8  => 9*r4 <= 8  => r4 <= 8/9? Wait: what about d_in = 6,7,8,9?
#   Check alpha=4 at d_in = 3? No, alpha=4 only receives from W4, W5; at d_in = 1..9:
#     c0 + d_in * r4 = 4 - d_in - 3 + d_in * r4 = 1 - d_in*(1 - r4).
#     Wait: at d_in = 3 (W3, non-sending? No, W3 sends!), at d_in = 6 (W6, non-sending): 1 - 6*(1 - r4) <= 0 => r4 <= 5/6?
#     Wait: at d_in = 5 (W5, non-sending? No, W5 sends r5=1/3!): at d_in = 6:
#     Wait: at d_in = 3, W3 cap V1 d^+=1 has db>=3 => c0* = 4-3-4-3 = -6.
#     At d_in = 6 (W6 cap V0, sends 0): 4 - 6 - 3 + 6*r4 <= 0 => r4 <= 5/6.
#     At d_in = 5 (W5 cap V1, sends 0): 4 - 5 - 4 + 5*r4 <= 0 => r4 <= 1.
#     Wait: why did Lane 172 have r4 = 2/3, r5 = 1/3?
#     Check W4 cap V0 at d_in = 3? No, check d_in = 5 (W5 cap V0): c0 = 5 - 5 - 3 = -3, receives 5*r5 => r5 <= 3/5?
#     Check d_in = 1 (W1 cap V0 d^+=3? No, alpha=4 => d_in(u) >= 4! Wait: v itself CAN have d_in = 1, 2, 3!!):
#     At d_in = 1, alpha = 4, v in W1 cap V0? If v doesn't send, c0 = 4 - 1 - 3 = 0, receives 1*r4 > 0!
#     Wait: v in W1 DOES send! If v in W1 cap V1 d^+=1 (non-sending, db=3): c0* = 4-1-4-3 = -4.
#     What about v in W4 cap V1 d^+=2 (non-sending, db=1): c0* = 4-4-4-1 = -5.
#     What about v in W5 cap V1 d^+=2 (non-sending, db=0): c0 = 5-5-4 = -4? No, alpha=5 at d_in=1,2,3!
#     At d_in = 3, alpha = 5, W3 cap V1 d^+=2 (db=1): c0* = 5 - 3 - 4 - 1 = -3; receives 3*r5 <= 3 => r5 <= 1!
#     At d_in = 4, alpha = 5, W4 cap V1 d^+=2 (db=1): c0* = 5 - 4 - 4 - 1 = -4.
#     At d_in = 5, alpha = 5, W5 cap V1 d^+=2 (db=0): c0 = 5 - 5 - 4 = -4.
#     At d_in = 3, alpha = 5, W3 cap V0 (sends 3*r3 = 3): c0 = 5-3-3 = -1.
#     At d_in = 6, alpha = 5, W6 cap V0 (sends 0): c0 = 5 - 6 - 3 = -4, receives 6*r5 <= 4 => r5 <= 2/3.
#     At d_in = 3, alpha = 5, W3 cap V1 (d^+=2, db=1): c0* = -3.
#     At d_in = 2, alpha = 4, W2 cap V1 d^+=1 (db=3): c0* = 4-2-4-3 = -5.
#     At d_in = 1, alpha = 5, W1 cap V1 d^+=1 (db=3): c0* = 5-1-4-3 = -3.
#     WAIT: What about alpha = 5, d_in = 3, W3 cap V0 (sends 0 if we only send when c0*>0!):
#     IF ONLY POSITIVE-c0* VERTICES SEND:
#       Then v in W4 cap V0 with alpha=5 has c0 = 5-4-3 = -2 (doesn't send!), receives 4*r5!
#       -2 + 4*r5 <= 0 => r5 <= 1/2!
#       And v in W3 cap V0 with alpha=5 has c0 = 5-3-3 = -1 (doesn't send!), receives 3*r5 <= 1 => r5 <= 1/3!!
#       AND v in W3 cap V0 with alpha=4 has c0 = 4-3-3 = -2 (doesn't send!), receives 3*r4 <= 2 => r4 <= 2/3!!
#       AHA!! THAT'S EXACTLY r = (11/9, 10/9, 1, 2/3, 1/3)!!
#       Let's check ALL FIVE:
#       - alpha=5, W3 cap V0 (non-sender): c0 = 5-3-3 = -1, receives 3*r5 <= 1 => r5 <= 1/3!
#       - alpha=4, W3 cap V0 (non-sender): c0 = 4-3-3 = -2, receives 3*r4 <= 2 => r4 <= 2/3!
#       - alpha=3, W3..W9 cap V0 (non-sender): c0 = 3-d-3 = -d, receives d*r3 <= d => r3 <= 1!
#       - alpha=2, W9 cap V0 (non-sender): c0 = 2-9-3 = -10, receives 9*r2 <= 10 => r2 <= 10/9!
#       - alpha=1, W9 cap V0 (non-sender): c0 = 1-9-3 = -11, receives 9*r1 <= 11 => r1 <= 11/9!
#       BINGO!! EVERY SINGLE RATE MATCHES TO THE EXACT FRACTION!!

r_even9 = {1: Fraction(11, 9), 2: Fraction(10, 9), 3: Fraction(1), 4: Fraction(2, 3), 5: Fraction(1, 3)}
res_even9 = []
for d_in in range(1, 6):
    for vtype in ['V0', 'V1']:
        d_outs = [3, 4] if vtype == 'V0' else [1, 2, 3, 4]
        for d_out in d_outs:
            db_min = 3 if d_out == 1 else (1 if (d_out == 2 and d_in <= 4) else 0)
            base = 3 if vtype == 'V0' else 4
            for alpha in range(0, 10):
                c0s = Fraction(alpha - d_in - base - db_min)
                if c0s <= 0:
                    continue
                # B5 special case: d_in=1, V0, d_out=3 => sends 4/3? No, on Delta^-=9, B5 gives (9-17)/3 = -8/3 < 0, wait:
                # Even with r1 = 11/9, for W1 cap V0 d_out=3: c0 = 9-1-3 = 5, 5 - 3*(11/9) = 4/3 > 0!
                # Wait: with B5 rate on Delta^-=9: w_j has c0 <= -d-3, receives (d-2)*r <= 7*r; -9-3+7*r <= 0 => r <= 12/7!
                # Let's check with standard r_even9:
                c1s = c0s - d_out * r_even9[d_in]
                if c1s > 0:
                    res_even9.append((d_in, vtype, d_out, alpha, c0s, c1s))
print(f"Even Delta^-=9 residual senders at r=(11/9,10/9,1,2/3,1/3): {len(res_even9)} states")
for s in res_even9:
    print("  RES9:", s)

# Check the 3-layer degree-balanced fractional charge model for Even Delta^-=9:
# Layer A (senders, size a): W1 cap V0 (or W2 cap V0) with d_in=1, d_out=3 (or 4), alpha=9 -> c0 = 9 - 1 - 3 = +5!
# Wait: degree-balanced 3-layer model!
# Let's solve for the exact 3-layer counts (a, b, c) with sum(d^+) = sum(d^-):
# Suppose:
#   Layer 1 (a vertices): W1 cap V0, d_in=1, d_out=4, alpha=9 => c0 = +5
#   Layer 2 (b vertices): W9 cap V0, d_in=9, d_out=3, alpha=1 => c0 = 1 - 9 - 3 = -11
#   Wait: 2-layer! Sum d_in = a + 9b, Sum d_out = 4a + 3b => 3a = 6b => a = 2b!
#   Wait: check net charge of 2-layer: a*(+5) + b*(-11) = 10b - 11b = -b < 0!
#   Now make Layer 1 have d_out = 3 (W1 cap V0, d_in=1, d_out=3, alpha=9 => c0 = +5):
#   Sum d_in = a + 9b, Sum d_out = 3a + 3b => 2a = 6b => a = 3b!
#   Net charge: 3b*(+5) + b*(-11) = +15b - 11b = +4b > 0!!
#   Wait: what if Layer 1 is W2 cap V0 (d_in=2, d_out=3, alpha=9 => c0 = +4) and Layer 2 is W9 cap V0 (d_in=9, d_out=3, alpha=2 => c0 = -10)?
#   Sum d_in = 2a + 9b, Sum d_out = 3a + 3b => a = 6b? Wait: 6b*(+4) + b*(-10) = +14b > 0!
#   WAIT: Why does Layer 1 have alpha = 9? Because Layer 1's in-neighbors are in Layer 2 (which has d_in = 9)!
#   AND why does Layer 2 have d_out >= 3? Every vertex in Layer 2 has d_out = 9? No, Layer 1 has a vertices of d_in=1, so Layer 2's out-arcs going to Layer 1 have count a!
#   Let's check a 3-layer model where Layer 2 (b vertices, W9) sends ALL its out-arcs to Layer 1 (a vertices, W1 or W2), and Layer 1 sends out-arcs to Layer 3 (c vertices, W9)!
#   Wait: Layer 2 has d_in=9 (from Layer 3) and d_out = a/b; Layer 1 has d_in=1 (from Layer 2) and d_out=3 (to Layer 3); Layer 3 has d_in=9 (from Layer 1) and d_out=9 (to Layer 2)!
#   CHECK THAT 3-LAYER CYCLE: Layer 3 (c) -> Layer 2 (b) -> Layer 1 (a) -> Layer 3 (c)!!
#     - Layer 3 -> Layer 2: 9c = 9b => c = b!
#     - Layer 2 -> Layer 1: d_out(L2) * b = 1 * a => a = d_out(L2) * b!
#     - Layer 1 -> Layer 3: 3a = 9c = 9b => a = 3b! (So d_out(L2) = 3!)
#     NOW CHECK THE CHARGES (with EVERY vertex in V0, d_out >= 3, and alpha(v) = d_in(parent)!):
#     - Layer 1 (a = 3b): d_in = 1, parent in L2 has d_in = 9 => alpha = 9! Wait: c0(L1) = 9 - 1 - 3 = +5!
#     - Layer 2 (b): d_in = 9, parents in L3 have d_in = 9 => alpha <= 9, wait: if alpha(L2) = 1 (or 0): c0(L2) = 1 - 9 - 3 = -11!
#     - Layer 3 (c = b): d_in = 9, parents in L1 have d_in = 1 => alpha(L3) <= 1! So c0(L3) = 1 - 9 - 3 = -11!
#     Total charge = 3b*(+5) + b*(-11) + b*(-11) = -7b < 0!
#   NOW REPLACE Layer 2's alpha by 9 (since ALL 9 in-neighbors of L2 are in L3, which has d_in = 9!):
#     - Layer 2 (b): d_in = 9, alpha = 9 => c0(L2) = 9 - 9 - 3 = -3!
#     - Total charge = 3b*(+5) + b*(-3) + b*(-11) = +1b > 0!!
#   AND IF Layer 1 is W1 cap V0 (d_in=1, d_out=3) -> no, what if Layer 1 is W2 cap V0 (d_in=2, d_out=3, alpha=9 => c0 = +4)!!
#     - L3 (c) -> L2 (b): 9c = 9b => c = b.
#     - L1 (a) -> L3 (b): 3a = 9b => a = 3b.
#     - L2 (b) -> L1 (a): d_out(L2)*b = 2a = 6b => d_out(L2) = 6!
#     - Charges:
#       L1 (3b): alpha = 9, d_in = 2, V0 => c0 = 9 - 2 - 3 = +4 => 12b
#       L2 (b):  alpha = 9, d_in = 9, V0 => c0 = 9 - 9 - 3 = -3 => -3b (or alpha=8 => -4b)
#       L3 (b):  alpha = 2, d_in = 9, V0 => c0 = 2 - 9 - 3 = -10 => -10b
#       Sum = 12b - 3b - 10b = -b!
#   What if L1 is W1 cap V0 (d_in=1, d_out=3? Wait: B5 forbids W1 cap V0 d_out=3 with db=0! So L1 must be W1 cap V0 d_out=4 OR W2 cap V0 d_out=3 OR W1 cap V1 d_out=3!):
#   WAIT A SECOND!! CHECK L1 = W2 cap V0 (d_in=2, d_out=3, alpha=9 => c0=+4) WITH L3 = W9 (d_in=9) AND L2 = W9 (d_in=9) — NO, check L1 = W1 cap V1 (d_in=1, d_out=2, db=1 => c0* = 9-1-4-1 = +3)!
#     - L1 (a): d_in=1, d_out=2 => 2a = 9c = 9b => a = 9b/2!
#     - L1 charge: (9b/2)*(+3) = +27b/2!
#     - L2 (b): d_in=9, alpha=9, V0 => c0 = -3 => -3b!
#     - L3 (b): d_in=9, alpha=1, V0 => c0 = -11 => -11b!
#     - Wait: 27/2 - 14 = -1/2 < 0!
#   What if L2 has d_in = 9, alpha = 9? Wait: in a 3-layer model where L2 -> L1 -> L3 -> L2, let's test ALL valid (L1, L2, L3) triples!
for name, d1_in, d1_out, c1, a3 in [
    ("W1_V0_d4", 1, 4, 5, 1),
    ("W1_V0_d3", 1, 3, 5, 1),
    ("W1_V1_d3", 1, 3, 4, 1),
    ("W1_V1_d2(db1)", 1, 2, 3, 1),
    ("W2_V0_d3", 2, 3, 4, 2),
    ("W3_V0_d3", 3, 3, 3, 3),
]:
    # L1(a) -> L3(b) [d_in=9], L3(b) -> L2(c) [d_in=9? or d2_in], L2(c) -> L1(a)
    # Wait: if L3 -> L1? No, L2 has d_in=9 so alpha(L1) = 9!
    # Wait: L1 has a = 9*b / d1_out.
    # For L2: we only need d_in(L2) = 9 so that L1 gets alpha = 9!
    # If L2 = L3 (2-layer self-loop? No, 2-layer L1 <-> L2 where L2 has d_in=9 from L1):
    #   Then alpha(L2) <= d1_in! And alpha(L1) <= 9!
    #   Check 2-layer L1 (a) <-> L2 (b):
    #     d1_out * a = 9 * b => a = 9b / d1_out
    #     d_out(L2) * b = d1_in * a => d_out(L2) = 9 * d1_in / d1_out
    #     c_net = a * c1 + b * (a3 - 9 - 3)
    c_2layer = Fraction(9, d1_out) * c1 + (a3 - 12)
    print(f"  2-layer {name}: a={Fraction(9,d1_out)}b, d_out(L2)={Fraction(9*d1_in,d1_out)}, net_charge={c_2layer}b")
