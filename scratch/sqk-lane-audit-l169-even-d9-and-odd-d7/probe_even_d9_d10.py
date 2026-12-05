from fractions import Fraction

# First check exact Fraction Step-1 discharging for Even-order oriented Delta^- <= D_max!
# Let's recall EVERY valid state (d_in, alpha, v_type, d_out) for a vertex v in an even-n oriented min-CE (e=1):
# - d_in in 1..D_max
# - alpha in 0..D_max
#   NOTE: if d_in == 1 (v in W_1), N^-(v) = {p}, so alpha(v) = d^-(p) in 1..D_max (cannot be 0!).
#   If d_in >= 2, alpha(v) in 0..D_max.
# - v_type in {'V0', 'V1'}:
#   By Lemma B2 (audited airtight): v in V0 => d_out >= 3.
# - d_out >= 1 (Even-n Zero-Sink).
# - Base charge:
#   c0(v) = alpha - d_in - 3       if v in V0
#   c0(v) = alpha - d_in - 4       if v in V1
# - Exact Delta_beta(v) lower bounds (ALL audited & proved 100% airtight!):
#   1. d_out == 1 (necessarily V1): Delta_beta >= 3 (sharpened Lem B3: |S_u| >= 8, beta = 5)
#   2. d_out == 2 (necessarily V1) and d_in <= 4: Delta_beta >= 1 (repaired Lem B4 + Hit-Cap: |S_u| >= 7, beta = 6)
# - What is c0*(v) = c0(v) - Delta_beta_lb(v)?
#
# Now let's check what happens on receivers w!
# Suppose a sender u sends charge s(u) > 0 along each of its d_out(u) out-arcs u -> w.
# CRITICAL OBSERVATION ON RECEIVERS w:
# If w receives charge from u with d^-(u) = k, then u in N^-(w) =>
#   alpha(w) = |cap_{x in N^-(w)} N^-(x)| <= |N^-(u)| = d^-(u) = k!!
# Therefore, for ANY receiver w with min_{u in N^-(w) sending} d^-(u) = k_min:
#   alpha(w) <= k_min!!
#
# Even better: suppose each sender class k = d^-(u) sends at most r_k per out-arc, with r_1 >= r_2 >= r_3 >= ... >= 0.
# Then if w receives positive charge from AT LEAST ONE sender, let k_min be the MINIMUM d^-(u) among all sending
# in-neighbors of w!
# Then:
#   1. alpha(w) <= k_min!
#   2. EVERY sending in-neighbor of w has d^-(u) >= k_min, so sends at most r_{k_min}!
#   3. Therefore, w receives at most d^-(w) * r_{k_min} in total!
#   (Wait: if w ALSO has a non-sending in-neighbor, even less!)
#   4. So c1(w) <= c0(w) + d^-(w) * r_{k_min}
#              <= (k_min - d^-(w) - 3 - 1_{V1}) + d^-(w) * r_{k_min}
#               = k_min - 3 - 1_{V1} + d^-(w) * (r_{k_min} - 1)!!
#
# WAIT A SECOND!! LOOK AT THAT FORMULA:
#   c1(w) <= (k_min - 3 - 1_{V1}) + d^-(w) * (r_{k_min} - 1)!!
#
# Let's test this for D_max = 8, 9, 10, 11, 12!!

def test_even_dmax(D_max, r_by_din, special_w1_v0_d3=True):
    # r_by_din[k] = max charge sent per out-arc by a normal sender in W_k
    # (Note: if special_w1_v0_d3=True, W_1 cap V_0 with d_out=3 is handled separately because
    #  ALL 3 of its out-neighbors w_j have FORCED alpha(w_j) = 0 AND >= 2 d_out=1 in-neighbors!)
    print(f"\n================ EVEN ORIENTED Delta^- <= {D_max} ================")
    print(f"Rates r_k (k=1..{D_max}): { {k: str(v) for k, v in r_by_din.items() if v > 0} }")
    
    pos_senders = []
    zero_senders = []
    for d_in in range(1, D_max + 1):
        a_min = 1 if d_in == 1 else 0
        for alpha in range(a_min, D_max + 1):
            for vtype in ['V0', 'V1']:
                d_out_min = 3 if vtype == 'V0' else 1
                # Only need to check d_out up to max relevant (e.g. 1..10)
                for d_out in range(d_out_min, 10):
                    c0 = Fraction(alpha - d_in - (3 if vtype == 'V0' else 4))
                    db = 0
                    if d_out == 1:
                        db = 3
                    elif d_out == 2 and d_in <= 4:
                        db = 1
                    c0s = c0 - db
                    if c0s <= 0:
                        continue
                    # Special case: W_1 cap V_0, d_out == 3
                    if special_w1_v0_d3 and d_in == 1 and vtype == 'V0' and d_out == 3:
                        # All 3 out-neighbors have alpha(w_j) = 0 and >= 2 d_out=1 in-neighbors!
                        # We'll verify separately how much u can safely send to them.
                        continue
                    rate = r_by_din.get(d_in, Fraction(0))
                    c1s = c0s - d_out * rate
                    if c1s > 0:
                        pos_senders.append((d_in, alpha, vtype, d_out, c0s, c1s))
                    elif c1s == 0:
                        zero_senders.append((d_in, alpha, vtype, d_out, c0s))

    # Check receivers!
    # For every active receiver w (receives > 0 from at least one normal sender with d_in = k_min):
    # alpha(w) <= k_min, and if w itself is a sender it sends d_out(w) * r_{d_in(w)}!
    # Note: if w receives > 0 from k_min, alpha(w) <= k_min.
    # Can w ALSO be a sender? Only if c0*(w) > 0, i.e., alpha(w) >= d_in(w) + 4 (if V0) or +5 (if V1),
    # which requires k_min >= d_in(w) + 4!
    pos_recvs = []
    max_recv_c1 = Fraction(-999)
    for k_min, r_k in r_by_din.items():
        if r_k <= 0: continue
        # Any sender with d_in >= k_min sends at most max_{j >= k_min} r_j
        r_max_ge = max(r_by_din.get(j, Fraction(0)) for j in range(k_min, D_max + 1))
        for d_in in range(1, D_max + 1):
            for alpha in range(0, k_min + 1):
                if d_in == 1 and alpha == 0: continue
                for vtype in ['V0', 'V1']:
                    d_out_min = 3 if vtype == 'V0' else 1
                    # Worst case d_out is d_out_min (minimizes outgoing charge if w is a sender, or db if d_out=1,2)
                    for d_out in [d_out_min, d_out_min + 1, d_out_min + 2]:
                        c0 = Fraction(alpha - d_in - (3 if vtype == 'V0' else 4))
                        db = 3 if d_out == 1 else (1 if (d_out == 2 and d_in <= 4) else 0)
                        c0s = c0 - db
                        # Outgoing charge if w is a sender (only when c0s > 0)
                        out_ch = d_out * r_by_din.get(d_in, Fraction(0)) if c0s > 0 else Fraction(0)
                        in_ch = d_in * r_max_ge
                        c1s = c0s + in_ch - out_ch
                        if c1s > max_recv_c1:
                            max_recv_c1 = c1s
                        if c1s > 0:
                            pos_recvs.append((k_min, d_in, alpha, vtype, d_out, c0s, in_ch, out_ch, c1s))

    print(f"Positive senders remaining: {len(pos_senders)}")
    for x in pos_senders[:15]:
        print("  POS SENDER:", x)
    print(f"Positive receivers remaining: {len(pos_recvs)} (max_recv_c1 = {max_recv_c1})")
    for x in pos_recvs[:15]:
        print("  POS RECV:", x)

    # Check W_1 cap V_0, d_out == 3 special sender!
    # At alpha = D_max: c0(u) = D_max - 4, needs to send (D_max - 4)/3 to each of w1, w2, w3!
    # Each w_j has alpha(w_j) = 0 and >= 2 in-neighbors s_a, s_b with d_out = 1 (which have c0*(s) <= D_max - 8!).
    if special_w1_v0_d3 and D_max >= 5:
        spec_rate = Fraction(D_max - 4, 3)
        r_max_all = max(max(r_by_din.values()), spec_rate)
        # On D_max <= 8, d_out=1 vertices have c0* <= 0 so they send 0!
        # On D_max = 9, d_out=1 vertices in W_1 have c0* = 9 - 1 - 4 - 3 = +1, so they send r_1!
        non_send_cnt = 2 if D_max <= 8 else 0
        worst_wj = Fraction(-999)
        for d_w in range(3, D_max + 1):
            # c0(w_j) <= 0 - d_w - 3 = -d_w - 3
            # in_ch <= (d_w - non_send_cnt) * r_max_all
            in_w = (d_w - non_send_cnt) * r_max_all
            cw = -d_w - 3 + in_w
            if cw > worst_wj: worst_wj = cw
        print(f"Special W1 cap V0 (d_out=3) needs rate {spec_rate}/arc; worst w_j (alpha=0) c1 <= {worst_wj}")

# Test D_max = 8 with simple rates!
test_even_dmax(8, {1: Fraction(1), 2: Fraction(1), 3: Fraction(1), 4: Fraction(1, 2)})

# Test D_max = 9!
# Look at what needs to send on D_max = 9:
# W1 V0 (d_out>=4): c0 = 9-1-3 = 5 => rate 5/4! (or if d_out=3 special: 5/3!)
# W1 V1 (d_out=1): c0* = 9-1-4-3 = 1 => rate 1!
# W1 V1 (d_out=2): c0* = 9-1-4-1 = 3 => rate 3/2!
# W1 V1 (d_out>=3): c0 = 9-1-4 = 4 => rate 4/3!
# W2 V0 (d_out>=3): c0 = 9-2-3 = 4 => rate 4/3!
# W2 V1 (d_out=2): c0* = 9-2-4-1 = 2 => rate 1!
# W2 V1 (d_out>=3): c0 = 9-2-4 = 3 => rate 1!
# W3 V0 (d_out>=3): c0 = 9-3-3 = 3 => rate 1!
# W3 V1 (d_out>=2): c0 = 9-3-4 = 2 => rate 1 (or 2/3)!
# W4 V0 (d_out>=3): c0 = 9-4-3 = 2 => rate 2/3!
# W4 V1 (d_out>=2): c0 = 9-4-4 = 1 => rate 1/2!
# W5 V0 (d_out>=3): c0 = 9-5-3 = 1 => rate 1/3!
test_even_dmax(9, {1: Fraction(3, 2), 2: Fraction(4, 3), 3: Fraction(1), 4: Fraction(2, 3), 5: Fraction(1, 3)})

# Test D_max = 9 with r_1 = 4/3, r_2 = 4/3, r_3 = 1, r_4 = 2/3, r_5 = 1/3 (only W1 V1 d_out=2 at alpha=9 left!)
test_even_dmax(9, {1: Fraction(4, 3), 2: Fraction(4, 3), 3: Fraction(1), 4: Fraction(2, 3), 5: Fraction(1, 3)})

# Test D_max = 10!
test_even_dmax(10, {1: Fraction(3, 2), 2: Fraction(4, 3), 3: Fraction(1), 4: Fraction(1), 5: Fraction(2, 3), 6: Fraction(1, 3)})
