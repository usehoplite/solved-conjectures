from fractions import Fraction

Delta = 8

def send_amt(d_in, alpha, is_v1):
    c0 = alpha - d_in - 3 - is_v1
    if d_in == 1:
        if c0 > 0: return Fraction(1)
        if c0 == 0 and is_v1 == 0: return Fraction(1, 2)
        return Fraction(0)
    if d_in in (2, 3) and c0 > 0:
        return Fraction(1)
    if d_in == 4 and is_v1 == 0 and c0 > 0:
        return Fraction(1, 2)
    return Fraction(0)

def min_delta_beta(d_in, is_v1, d_out):
    # Proved universal even-n bounds:
    # V_0 => d_out >= 3; W_1 cap V_0 => d_out >= 4!
    # d_out == 1 => Delta_beta >= 2
    # d_out == 2 => Delta_beta >= 1
    if d_out == 1: return 2
    if d_out == 2: return 1
    return 0

pos_states = []
zero_states = []

for d_in in range(1, Delta + 1):
    for alpha in range(0, Delta + 1):
        if d_in == 1 and alpha == 0: continue
        for is_v1 in (0, 1):
            c0 = Fraction(alpha - d_in - 3 - is_v1)
            # max incoming per in-neighbor u with d_in(u) >= alpha (== alpha if d_in==1)
            max_in = Fraction(0)
            in_sources = []
            for u_din in range(alpha, Delta + 1):
                if d_in == 1 and u_din != alpha: continue
                for u_alpha in range(1 if u_din == 1 else 0, Delta + 1):
                    for u_v1 in (0, 1):
                        s = send_amt(u_din, u_alpha, u_v1)
                        if s > 0:
                            in_sources.append((u_din, u_alpha, u_v1, s))
                        if s > max_in:
                            max_in = s
            in_ch = d_in * max_in
            s_out = send_amt(d_in, alpha, is_v1)
            if is_v1 == 0:
                min_dout = 4 if d_in == 1 else 3
            else:
                min_dout = 1
            if s_out > 0:
                for d_out in range(min_dout, Delta + 1):
                    db = min_delta_beta(d_in, is_v1, d_out)
                    c1s = c0 + in_ch - d_out * s_out - db
                    if c1s > 0:
                        pos_states.append(("SEND", d_in, alpha, is_v1, d_out, c0, in_ch, s_out, db, c1s))
                    elif c1s == 0:
                        zero_states.append(("SEND", d_in, alpha, is_v1, d_out, c0, in_ch, s_out, db, c1s))
            else:
                # non-sender: check min_dout just for db (could have d_out >= 3 for db=0)
                c1s = c0 + in_ch
                if c1s > 0:
                    pos_states.append(("RECV", d_in, alpha, is_v1, 0, c0, in_ch, s_out, 0, c1s))
                elif c1s == 0:
                    zero_states.append(("RECV", d_in, alpha, is_v1, 0, c0, in_ch, s_out, 0, c1s))

print(f"Positive c1* states: {len(pos_states)}")
for st in pos_states:
    print("  POS:", st)
print(f"\nZero c1* states: {len(zero_states)}")
for st in zero_states:
    print(f"  ZERO {st[0]}: d_in={st[1]}, alpha={st[2]}, V{st[3]}, d_out={st[4]}, c0={st[5]}, in={st[6]}, out_rate={st[7]}, db={st[8]}")
