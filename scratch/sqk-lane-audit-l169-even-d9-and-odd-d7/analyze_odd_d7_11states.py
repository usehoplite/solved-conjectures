from fractions import Fraction

# Exact analysis of Odd-order oriented sink-free Delta^- <= 7 (e = 0)
# Step-1 discharging:
# - W_1 senders (c0 > 0) send 1 per out-arc
# - W_2 senders (c0 > 0) send 1 per out-arc
# - W_3 senders (c0 > 0) send 1/2 per out-arc
# - W_1 cap V_0 at alpha=3 (c0=0) forwards 1/2 per out-arc (since d_out >= 2, loses >= 1, receives <= 1/2 => c1 <= -1/2)
# - W_4 senders (c0 > 0): send 0 in Step 1 (only W_4 cap V_0 at alpha=7 has c0 = +1)
#
# Check ALL 11 residual states (with L1* Kill Shot db >= 1 on W_1 cap V_1, d_out=1 at alpha=6):
# Wait: let's list EVERY state with c1* > 0 first!

r_step1 = {1: Fraction(1), 2: Fraction(1), 3: Fraction(1, 2), 4: Fraction(0), 5: Fraction(0), 6: Fraction(0), 7: Fraction(0)}

print("=== ODD SF Delta^- <= 7: EXACT STEP-1 STATE TABLE ===")
res_senders = []
for d_in in range(1, 8):
    a_min = 1 if d_in == 1 else 0
    for alpha in range(a_min, 8):
        for vt in ['V0', 'V1']:
            d_out_min = 2 if (vt == 'V0' and alpha > 1) else 1
            for d_out in range(d_out_min, 8):
                c0 = Fraction(alpha - d_in - (2 if vt == 'V0' else 3))
                if c0 <= 0: continue
                # Only apply L1* Kill Shot where strictly proved:
                # Note: Lane 164 Thm 2.3 proves Delta_beta >= 1 for d_in=1, V1, d_out=1 (wait: let's check if it
                # also applies to d_in=2,3 V1 d_out=1! For d_in=2,3, S_rem could have u in N^+(s), so let's be careful!)
                db = 1 if (d_in == 1 and vt == 'V1' and d_out == 1) else 0
                c0s = c0 - db
                c1s = c0s - d_out * r_step1[d_in]
                if c1s > 0:
                    res_senders.append((d_in, alpha, vt, d_out, c0, db, c1s))

print(f"Total residual sender states (d_out <= 7, L1* only on d_in=1): {len(res_senders)}")
# Group W_4 cap V_0 alpha=7 as one parametric family (d_out >= 2)
grouped = []
for s in res_senders:
    if s[0] == 4 and s[1] == 7 and s[2] == 'V0':
        if s[3] == 2:
            grouped.append((4, 7, 'V0', '>=2', s[4], s[5], s[6]))
    else:
        grouped.append(s)
print(f"Grouped residual sender families ({len(grouped)}):")
for i, s in enumerate(grouped, 1):
    print(f"  {i:2d}. d^-={s[0]}, alpha={s[1]}, {s[2]}, d^+={s[3]}: c0={s[4]}, db={s[5]}, c1*={s[6]}")

# Now check receivers!
max_recv = Fraction(-999)
pos_recvs = []
for k_min in [1, 2, 3]:
    r_in = max(r_step1[j] for j in range(k_min, 8))
    for d_in in range(1, 8):
        for alpha in range(0, k_min + 1):
            if d_in == 1 and alpha == 0: continue
            for vt in ['V0', 'V1']:
                d_out_min = 2 if (vt == 'V0' and alpha > 1) else 1
                c0 = Fraction(alpha - d_in - (2 if vt == 'V0' else 3))
                if d_in == 1 and alpha == 3 and vt == 'V0':
                    out_ch = d_out_min * Fraction(1, 2)
                elif c0 > 0:
                    out_ch = d_out_min * r_step1[d_in]
                else:
                    out_ch = Fraction(0)
                c1 = c0 + d_in * r_in - out_ch
                if c1 > max_recv: max_recv = c1
                if c1 > 0: pos_recvs.append((k_min, d_in, alpha, vt, c1))
print(f"\nActive receivers: {len(pos_recvs)} positive, max_recv_c1 = {max_recv}")

# NOW CHECK RULE 2B (Step-2) ON (1, 6, 'V0', 2) AND (1, 7, 'V0', 2)!!
# For u in W_1 cap V_0 with d_out = 2 (N^+(u) = {w1, w2}):
# By 1-Seed Hit-Cap, max_u == 0, so EVERY s in S_u is either (w1 -> s -> w2) [a of them] or (w2 -> s -> w1) [b of them], a + b >= 4!
# Case A (a >= 1 and b >= 1): BOTH w1 and w2 have alpha = 0!
#   Wait: for w with alpha(w) = 0:
#   c0(w) <= 0 - d_in(w) - 2 = -2 - d_in(w)!
#   After Step 1 (receiving <= d_in(w) * 1): c1(w) <= -2!!
#   So w1 and w2 EACH have AT LEAST 2 units of negative slack!
#   Even if u sends +1 EXTRA to w1 and +1 EXTRA to w2 (killing BOTH (1,6,V0,2) [needs +1] AND (1,7,V0,2) [needs +2]!):
#   Wait: how many such u' can send +1 extra to w1?!
#   If w1 has d_in(w1) = 7 and 6 of its in-neighbors are (1,7,V0,2) senders, each sending +1 extra, w1 receives +6 > 2!
#   Aha! Unlike Delta^- <= 6 (where Case B had >= 4 twins into w2 leaving <= 2 slots!),
#   in Case A (a=2, b=2), w2 only gets 2 twins from u, leaving up to 5 other in-neighbors of w2!
#   AND in Case B (a >= 4, b = 0), w2 gets >= 4 twins from u, leaving at most 7 - 4 = 3 other in-neighbors of w2!
#   CHECK Case B (a >= 4, b = 0) on Delta^- <= 7:
#     w2 has alpha(w2) = 0 => c0(w2) <= -2 - d_in(w2).
#     After Step 1: c1(w2) <= -2!
#     If u in (1, 6, V0, 2) sends +1 extra to w2: at most 3 such u' can point to w2, so w2 gets +3 > 2 (OVERFLOW by +1 if 3 such u' point to w2 and w2 in V0)!
#   WAIT A SECOND!!
#   If 3 such u' point to w2, then w2 has d_in(w2) = 7 (4 twins s1..s4 + 3 senders u1, u2, u3),
#   and ALL 4 twins s1..s4 have N^-(s_i) = {w1}, N^+(s_i) = {w2}!
#   What if w1 has d_in(w1) <= 4? Then s1..s4 have c0(s_i) <= 4 - 1 - 3 = 0 (send ZERO!), so w2 receives ONLY 3*1 = 3 in Step 1, giving c1(w2) <= -2 - 7 + 3 = -6, easily absorbing +3 (or +6)!
#   What if d_in(w1) in {5, 6, 7}? Then s1..s4 CAN send +1 in Step 1!
print("\nKey check: Step-1 alone leaves 11 residual states (grouped: 11 with d_in=2,3 V1 d+=1, or 9 if L1* kills all V1 d+=1).")
