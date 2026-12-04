from fractions import Fraction

def analyze_discharging(Delta, e, send_rule, name):
    sender_states = 0
    residual_senders = []
    for d_in in range(1, Delta + 1):
        for alpha in range(0, Delta + 1):
            if d_in == 1 and alpha == 0:
                continue
            for is_v1 in (0, 1):
                c0 = Fraction(alpha - d_in - 2 - e - is_v1)
                if c0 <= 0:
                    continue
                min_dout = 2 if (is_v1 == 0 and d_in < 3 + e) else 1
                max_per_in = Fraction(0)
                for u_din in range(alpha, Delta + 1):
                    if d_in == 1 and u_din != alpha:
                        continue
                    for u_v1 in (0, 1):
                        if Delta - u_din - 2 - e - u_v1 > 0:
                            s = send_rule(u_din, u_v1)
                            if s > max_per_in:
                                max_per_in = s
                in_charge = d_in * max_per_in
                out_per_arc = send_rule(d_in, is_v1)
                for d_out in range(min_dout, Delta + 1):
                    sender_states += 1
                    c1 = c0 + in_charge - d_out * out_per_arc
                    if c1 > 0:
                        residual_senders.append((d_in, alpha, is_v1, d_out, c0, in_charge, c1))

    receiver_states = 0
    residual_receivers = []
    max_recv_c1 = Fraction(-1000)
    for d_in in range(1, Delta + 1):
        for alpha in range(0, Delta + 1):
            if d_in == 1 and alpha == 0:
                continue
            for is_v1 in (0, 1):
                c0 = Fraction(alpha - d_in - 2 - e - is_v1)
                if c0 > 0:
                    continue
                max_per_in = Fraction(0)
                for u_din in range(alpha, Delta + 1):
                    if d_in == 1 and u_din != alpha:
                        continue
                    for u_v1 in (0, 1):
                        if Delta - u_din - 2 - e - u_v1 > 0:
                            s = send_rule(u_din, u_v1)
                            if s > max_per_in:
                                max_per_in = s
                receiver_states += 1
                c1 = c0 + d_in * max_per_in
                if c1 > max_recv_c1:
                    max_recv_c1 = c1
                if c1 > 0:
                    residual_receivers.append((d_in, alpha, is_v1, c0, d_in * max_per_in, c1))

    print(f"=== {name} (Delta={Delta}, e={e}) ===")
    print(f"  sender_states={sender_states}, residual_senders={len(residual_senders)}")
    for st in residual_senders:
        print(f"    RES SENDER: d_in={st[0]}, alpha={st[1]}, V{st[2]}, d_out={st[3]}, c0={st[4]}, in={st[5]}, c1={st[6]}")
    print(f"  receiver_states={receiver_states}, max_recv_c1={max_recv_c1}, residual_receivers={len(residual_receivers)}")
    for st in residual_receivers:
        print(f"    RES RECV:   d_in={st[0]}, alpha={st[1]}, V{st[2]}, c0={st[3]}, in={st[4]}, c1={st[5]}")

analyze_discharging(6, 0, lambda d, v1: Fraction(1) if d <= 2 else Fraction(1, 2), "Odd SF Delta<=6 (L164)")
analyze_discharging(7, 1, lambda d, v1: Fraction(1) if d <= 2 else Fraction(1, 2), "Even Delta<=7 (L166 New Thm A)")
analyze_discharging(8, 1, lambda d, v1: Fraction(1) if d <= 3 else (Fraction(1, 2) if (d == 4 and v1 == 0) else Fraction(0)), "Even Delta<=8 (sharpened Step-1)")
analyze_discharging(7, 0, lambda d, v1: Fraction(1) if d <= 2 else Fraction(1, 2), "Odd SF Delta<=7 (W1,W2->1, W3->1/2)")
analyze_discharging(7, 0, lambda d, v1: Fraction(1) if d <= 3 else Fraction(0), "Odd SF Delta<=7 (W1,W2,W3->1)")
