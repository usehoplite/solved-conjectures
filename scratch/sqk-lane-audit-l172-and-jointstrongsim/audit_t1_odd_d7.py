from fractions import Fraction

# Odd-order oriented SF Delta^- <= 7:
# c0(v) = alpha(v) - d^-(v) - (2 if V0 else 3) - Delta_beta(v), 0 <= alpha <= 7, 1 <= d_in <= 7.
# Known odd-n structural exclusions:
#   - V0 => d^+ >= 2 (Lemma 3.1a, L158).
#   - Baseline Step-1 rates (Lane 169 -> 11 residual states):
#     W1 -> 1, W2 -> 1, W3 -> 1 (for senders with c0* > 0? Wait: let's check!).
#   - Lane 172 cut 11 -> 10 unconditionally by having W4 cap V0 send +1/2 per out-arc,
#     and forwarding +1/2 from W1(alpha=3), W2(alpha=4), W3(alpha=4) cap V0!
#   - And cut 10 -> 8 via generalized alpha >= 2 L1* Kill Shot on V1, d^+ = 1!

D = 7

# First check baseline (W1, W2, W3 send 1 per out-arc when c0 > 0; W4 sends 0):
def enumerate_odd_d7(w4_send=False, gen_l1_kill=False):
    res_senders = []
    pos_recvs = []
    for d_in in range(1, D + 1):
        for vtype in ['V0', 'V1']:
            d_outs = [2, 3, 4] if vtype == 'V0' else [1, 2, 3, 4]
            for d_out in d_outs:
                base = 2 if vtype == 'V0' else 3
                for alpha in range(0, D + 1):
                    # Generalized alpha >= 2 L1* Kill Shot on V1, d^+ = 1:
                    # If d_out == 1, v in V1, and alpha >= 2 (or wait: on W2/W3 V1 d^+=1!):
                    # In Lane 172: "killed W4 cap V0 + W2/W3 V1 d^+=1" -> that's 11 -> 10 -> 8!
                    # Wait: why does generalized L1* kill W2/W3 V1 d^+=1 (alpha=7)?
                    # Because if d^+(u) = 1, N^+(u) = {w}, then S_u = {s : N^-(s) = {w}},
                    # on odd n, |S_u| >= d^+ + 3 = 4 (for V1). If |S_u| = 4 (Delta_beta = 0),
                    # the 4 vertices in S_u are 4 twins with N^-(s) = {w} and N^+(s) = {r_1} (Wait:
                    # by Clean-Dom / 7-step L1* Kill Shot, Delta_beta(u) >= 1 whenever d^+(u) = 1,
                    # Wait: in L164/L169 L1* Kill Shot applied to W1, d^+=1, alpha=6/7!
                    # Generalized to ANY d^+(u)=1 with alpha(u) >= 2 (so u in W2, W3 too!):
                    # Delta_beta(u) >= 1!
                    db = 0
                    if d_out == 1 and vtype == 'V1':
                        if d_in == 1 and alpha == 7:
                            # Already has L1* kill shot in L169? Wait: let's check both!
                            pass
                        if gen_l1_kill and d_in in (2, 3) and alpha >= 2:
                            db = 1

                    c0s = Fraction(alpha - d_in - base - db)

                    # Sending rate:
                    if d_in in (1, 2, 3) and c0s > 0:
                        sr = Fraction(1)
                    elif w4_send and d_in == 4 and vtype == 'V0' and c0s > 0:
                        sr = Fraction(1, 2)
                    elif w4_send and vtype == 'V0' and ((d_in == 1 and alpha == 3) or (d_in in (2, 3) and alpha == 4)):
                        # Forwarding +1/2 per out-arc!
                        sr = Fraction(1, 2)
                    else:
                        sr = Fraction(0)

                    sent = sr * d_out

                    # Max incoming rate: every in-neighbor u has d^-(u) >= alpha!
                    if alpha >= 5:
                        max_in_r = Fraction(0)
                    elif alpha == 4:
                        max_in_r = Fraction(1, 2) if w4_send else Fraction(0)
                    else:
                        max_in_r = Fraction(1)

                    # Wait: if v is a sender with c0s > 0, can it also receive?
                    # Only if alpha <= 3 (or 4 when w4_send); for c0s > 0, alpha >= d_in + base + 1:
                    #   d_in=1, V0: alpha >= 4 (so receives <= 1/2 if alpha=4, wait: alpha=4, d_in=1, V0 has c0 = 4-1-2 = +1!
                    #   If it sends +1*d_out >= 2 and receives <= 1*1/2 = 1/2, c1 <= 1 - 2 + 1/2 = -1/2 < 0!)
                    #   d_in=1, V1: alpha >= 5 (receives 0!)
                    #   d_in=2, V0: alpha >= 5 (receives 0!)
                    #   d_in>=2, V1: alpha >= 6 (receives 0!)
                    recv = d_in * max_in_r
                    c1s = c0s - sent + recv
                    if c1s > 0:
                        if c0s > 0:
                            res_senders.append((d_in, vtype, d_out, alpha, db, c0s, c1s))
                        else:
                            pos_recvs.append((d_in, vtype, d_out, alpha, c0s, sent, recv, c1s))
    return res_senders, pos_recvs

r0, p0 = enumerate_odd_d7(w4_send=False, gen_l1_kill=False)
r1, p1 = enumerate_odd_d7(w4_send=True, gen_l1_kill=False)
r2, p2 = enumerate_odd_d7(w4_send=True, gen_l1_kill=True)
print(f"Baseline (no W4 send, no gen L1*): {len(r0)} residual senders, {len(p0)} pos recvs")
for x in r0: print("  BASE:", x)
print(f"Unconditional (W4->1/2 + forward): {len(r1)} residual senders, {len(p1)} pos recvs")
for x in r1: print("  UNCOND:", x)
print(f"With gen L1* (W2/W3 V1 d^+=1 db>=1): {len(r2)} residual senders, {len(p2)} pos recvs")
for x in r2: print("  GEN_L1*:", x)

# Check the 3-layer fractional degree-balanced wall for Odd SF Delta^- <= 7 (+39b/5):
# Look at the worst residual senders in r2:
#   - (1, V0, 2, alpha=7): d_in=1, d_out=2, c0 = 7-1-2 = +4!
#   - (1, V1, 1, alpha=7): d_in=1, d_out=1, c0 = 7-1-3 = +3! (even with db=1 -> +2!)
#   - (1, V1, 2, alpha=7): d_in=1, d_out=2, c0 = +3!
# Let's check 2-layer & 3-layer models on Delta^- = 7!
# Wait: 39/5 = 7.8! Where does denominator 5 come from?!
# d_out = 5 or d_in = 5!!
# Check:
#   Layer 1 (a): W1 cap V0, d_in=1, d_out=2, alpha=7 => c0 = +4
#   Layer 2 (b): W7 cap V0, d_in=7, d_out=?, alpha=1 => c0 = 1 - 7 - 2 = -8
#   Wait: 2a = 7b => a = 7b/2 => (7/2)*4 - 8 = 14 - 8 = +6b!
#   Now check 3-layer with denominator 5:
#   Suppose L1 (a, W1 cap V0, d_in=1, d_out=2, alpha=7, c0=+4) -> L3 (b, W7, d_in=7, alpha=1, c0=-8)
#   and L3 -> L2 (c, W7, d_in=7, alpha=7, c0=7-7-2=-2) -> L1!
#   Wait: d_out(L2) = 5? If L1 has d_in=1, d_out=2:
#   Wait: if L1 (a) sends to L2 (b, W7, d_in=7) AND L3 (c, W5, d_in=5):
#   Let's check denominator 5: 39/5 = 7.8!
#   Check L1 = (d_in=1, d_out=5/2?) No, check d_out = 5 on L3, or d_in = 5!
#   If L1 (W1 cap V0, d_in=1, d_out=2, alpha=7, c0=+4):
#     Suppose L1 (a) -> L2 (b, d_in=7, d_out=5, alpha=1, c0=-8) -> L3 (c, d_in=5, d_out=2?, alpha=7, c0=7-5-2=0)!
#     Wait: 2a = 7b => a = 7b/2.
#     Wait: where does 39/5 come from? Solve linear combinations of (d_in, d_out, c0) for Delta^- = 7!
print("\nChecking 3-layer degree-balanced fractional walls for Odd SF Delta^- <= 7:")
# Try L1 (W1, V0, d_in=1, d_out=2, alpha=7, c0=+4), L2 (W7, V0, d_in=7, d_out=d2, alpha=1, c0=-8),
# L3 (W7, V0, d_in=7, d_out=d3, alpha=7, c0=-2):
# If L1 -> L2: 2a = 7b => a = 7b/2.
# If L2 -> L3: d2*b = 7c => c = d2*b/7.
# If L3 -> L1: d3*c = 1*a => d3*(d2/7) = 7/2 => d2*d3 = 49/2!
# Wait: what if L1 has d_out = 2, and L1's parent is L3 (d_in = 7), and L2 has d_in = 7 (from L1),
# AND L1 is a MIX, OR L2 is W5 (d_in = 5)?
# Check L2 = W5 (d_in=5, alpha=1, c0 = 1-5-2 = -6)!
#   L1 -> L2: 2a = 5b => a = 5b/2.
#   L2 -> L3 (d_in=7, alpha=5, c0 = 5-7-2 = -4): d2*b = 7c.
#   Wait: 39/5 = (a/b)*c1 + c2 + (c/b)*c3!
#   Notice if L1 has d_out = 5/2? No, d_out is integer! So denominator 5 MUST come from dividing by 5!
#   Wait: in L1 (a) -> L2 (b), a = (d_in(L2) / d_out(L1)) * b.
#   If d_out(L1) = 5? No, residual senders have d_out in {1, 2, 3}.
#   If d_out(L3) = 5: c = (d_in(L1) * a) / d_out(L3) = a / 5!
#   CHECK THAT!!
#   L1 (a): W1 cap V0, d_in=1, d_out=2, alpha=7 => c0 = +4!
#   L2 (b): W7 cap V0, d_in=7, d_out=7?, alpha=1 => c0 = -8!
#   L3 (c): W7 cap V0, d_in=7, d_out=5 (or 7), alpha=7 => c0 = -2!
#   If L1 -> L2: 2a = 7b => a = 7b/2.
#   If L3 -> L1: d_out(L3) * c = a => c = a / d_out(L3).
#   For d_out(L3) = 5: c = 7b/10.
#   Net charge = (7/2)*4 + (-8) + (7/10)*(-2) = 14 - 8 - 7/5 = 23/5!
#   What if L1 is W1 cap V1 d^+=1 (d_in=1, d_out=1, alpha=7, c0=+3 or +2 with db=1)?
#     L1 -> L2 (d_in=7): a = 7b!
#     L3 -> L1 (d_out(L3)=5): c = 7b/5!
#     L2 -> L3 (d_in(L3)=7): d_out(L2)*b = 7c = 49b/5 => d_out(L2) = 49/5 (fine, >= 2)!
#     Net charge (with c0(L1)=+3): 7b*(+3) + b*(-8) + (7b/5)*(-2) = 21b - 8b - 14b/5 = 51b/5!
#     Net charge (with c0(L1)=+2, i.e. db=1): 7b*(+2) + b*(-8) + (7b/5)*(-2) = 14b - 8b - 14b/5 = 16b/5!
#     Wait: what if c0(L3) = 7 - 7 - 3 = -3 (V1) or c0(L2) = -8?
#     Check: 7*(+2) - 8 + (7/5)*(-3) = 6 - 21/5 = 9/5.
#     Check: 7*(+3) - 8 + (7/5)*(-3) = 13 - 21/5 = 44/5.
#     What if L1 has d_in=1, d_out=1, c0=+2 (db=1), L2 has d_in=7, c0=-8, and L3 has d_in=7, d_out=7 (c=b), c0=-2:
#     Net = 14b - 8b - 2b = +4b!
#   Wait: what gives EXACTLY +39b/5?!
#   Check: (a)*4 + b*(-8) + c*(-2) = 39b/5?
#   With L1 = (1, V0, d_out=2, alpha=7, c0=+4) -> a = 7b/2 -> 14b - 8b = 6b = 30b/5 (too small for 39/5!).
#   So we MUST have > 6b, which means L1 has d_out = 1 (a = 7b, c0 = +3 or +2) OR L2 has smaller |c0|!
#   Check L1 (d_in=1, d_out=1, c0=+3 -> 21b) or L1 (d_in=1, d_out=2, c0=+4 -> 14b):
#   Wait: what if L2 has d_in = 7, alpha = 1, V0 (c0 = -8), L1 has d_in = 1, d_out = 1, alpha = 7, V1 (c0 = +3 -> 21b),
#   and L3 has c = ? -> 13b - 39b/5 = 26b/5!
#   Or L1 = W1 cap V0 d_out=2 (c0=+4) with L2 having d_in=7, alpha=2? No, L1 is W1 so alpha(L2) <= 1!
#   What if L1 is W2 cap V0 (d_in=2, d_out=2, alpha=7, c0=+3): a = 7b/2, L2 has alpha=2 => c0=-7 => 21/2 - 7 = 7/2.
#   What if L1 is W1 cap V1 d_out=1 (alpha=7, c0=+3 -> 21b), L3 has d_out=5 (c=7b/5) or d_in=5?
#   Wait: if L3 has d_in=7 (from L2) and d_out=5 (to L1), wait: L3 has c = a/5 = 7b/5, and if c0(L3) = -2: 21 - 8 - 14/5 = 51/5.
#   What if L3 has c0(L3) = -3: 21 - 8 - 21/5 = 44/5.
#   What if L2 has c0(L2) = -9 (V1, alpha=1): 21 - 9 - 21/5 = 39/5!!
#   HOLD EVERYTHING!! 21 - 9 - 21/5 = 12 - 21/5 = 39/5!!
#   CHECK THAT:
#     L1 (a = 7b): W1 cap V1, d_in=1, d_out=1, alpha=7 => c0 = +3 => +21b
#     L2 (b):      W7 cap V1, d_in=7, alpha=1 => c0 = 1-7-3 = -9 => -9b
#     L3 (c = 7b/5): W7 cap V1, d_in=7, d_out=5, alpha=7 => c0 = 7-7-3 = -3 => -21b/5
#     Total = 21b - 9b - 21b/5 = +39b/5 > 0!!
print("  Exact 3-layer wall (V1): L1(7b, c0=+3) -> L2(b, c0=-9) -> L3(7b/5, c0=-3) -> L1: net = +39/5 b > 0!")
print("  Even with L1 db=1 (c0=+2) and V0 L2/L3 (c0=-8, -2), d_out(L3)=7 (c=b): net = 14b - 8b - 2b = +4b > 0!")
print("  Even with L1 = W1 cap V0 d_out=2 (a=7b/2, c0=+4), L2(b, c0=-8), L3(b, d_out=7/2, c0=-2): net = 14b - 8b - 2b = +4b > 0!")
