from fractions import Fraction

Delta, e = 7, 0

def send_amt(d_in, alpha, is_v1):
    c0 = alpha - d_in - 2 - is_v1
    if d_in == 1:
        if c0 > 0: return Fraction(1)
        if c0 == 0 and is_v1 == 0: return Fraction(1, 2)
        return Fraction(0)
    if d_in == 2 and c0 > 0:
        return Fraction(1)
    if d_in == 3 and c0 > 0:
        return Fraction(1, 2)
    return Fraction(0)

res_recv = []
res_send = []
for d_in in range(1, Delta + 1):
    for alpha in range(0, Delta + 1):
        if d_in == 1 and alpha == 0: continue
        for is_v1 in (0, 1):
            c0 = Fraction(alpha - d_in - 2 - is_v1)
            max_in = Fraction(0)
            for u_din in range(alpha, Delta + 1):
                if d_in == 1 and u_din != alpha: continue
                for u_alpha in range(1 if u_din == 1 else 0, Delta + 1):
                    for u_v1 in (0, 1):
                        s = send_amt(u_din, u_alpha, u_v1)
                        if s > max_in: max_in = s
            in_ch = d_in * max_in
            s_out = send_amt(d_in, alpha, is_v1)
            # V_0 with alpha > 1 has d_out >= 2!
            min_dout = 2 if (is_v1 == 0 and alpha > 1) else 1
            if s_out > 0:
                for d_out in range(min_dout, Delta + 1):
                    c1 = c0 + in_ch - d_out * s_out
                    if c1 > 0:
                        res_send.append((d_in, alpha, is_v1, d_out, c0, in_ch, s_out, c1))
            else:
                c1 = c0 + in_ch
                if c1 > 0:
                    res_recv.append((d_in, alpha, is_v1, c0, in_ch, c1))

print(f"Odd SF Delta<=7 (W1,W2->1, W3->1/2, W1(a=3,V0)->1/2):")
print(f"  Residual receivers: {len(res_recv)}")
for r in res_recv: print("   RECV:", r)
print(f"  Residual senders: {len(res_send)}")
for s in res_send:
    print(f"   SEND: d_in={s[0]}, alpha={s[1]}, V{s[2]}, d_out={s[3]}, c0={s[4]}, in={s[5]}, rate={s[6]}, c1={s[7]}")
