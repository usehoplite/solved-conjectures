#!/usr/bin/env python3
from fractions import Fraction


def verify_step1_discharging(e: int, delta_in: int, w3_fwd: bool):
    residual_senders = []
    residual_receivers = []

    sender_states = 0
    for d_in in range(1, delta_in + 1):
        for alpha in range(0, delta_in + 1):
            for is_v1 in (0, 1):
                c0 = Fraction(alpha - d_in - 2 - e - is_v1)
                min_dout = 1
                if is_v1 == 0 and (d_in <= 2 + e or c0 > 0):
                    min_dout = 2
                for d_out in range(min_dout, delta_in + 3):
                    sender_states += 1
                    send_per_arc = Fraction(0)
                    if d_in in (1, 2) and c0 > 0:
                        send_per_arc = Fraction(1)
                    elif d_in == 3 and is_v1 == 0 and c0 > 0:
                        send_per_arc = Fraction(1, 2)
                    elif w3_fwd and e == 0 and d_in == 1 and is_v1 == 0 and alpha == 3:
                        send_per_arc = Fraction(1, 2)
                    c1_no_in = c0 - send_per_arc * d_out
                    if c1_no_in > 0:
                        residual_senders.append((d_in, alpha, is_v1, d_out, c0, c1_no_in))

    receiver_states = 0
    max_recv_c1 = Fraction(-999)
    for d_in in range(1, delta_in + 1):
        for is_v1 in (0, 1):
            for a1 in range(0, d_in + 1):
                for a2 in range(0, d_in - a1 + 1):
                    for a3 in range(0, d_in - a1 - a2 + 1):
                        if a1 + a2 + a3 == 0:
                            continue
                        receiver_states += 1
                        if a1 >= 1:
                            max_alpha = 1
                        elif a2 >= 1:
                            max_alpha = 2
                        else:
                            max_alpha = 3
                        c0 = Fraction(max_alpha - d_in - 2 - e - is_v1)
                        in_charge = Fraction(a1) + Fraction(a2) + Fraction(a3, 2)
                        out_charge = Fraction(0)
                        if w3_fwd and e == 0 and d_in == 1 and is_v1 == 0 and a3 == 1:
                            out_charge = Fraction(1)
                        c1 = c0 + in_charge - out_charge
                        if c1 > max_recv_c1:
                            max_recv_c1 = c1
                        if c1 > 0:
                            residual_receivers.append((d_in, is_v1, a1, a2, a3, max_alpha, c0, in_charge, c1))

    return sender_states, receiver_states, max_recv_c1, residual_senders, residual_receivers


def test_digraph_min_ce_conditions(n: int, adj: list[list[int]], name: str):
    adj_set = [set(adj[u]) for u in range(n)]
    radj = [[] for _ in range(n)]
    for u in range(n):
        assert u not in adj_set[u], f"{name}: loop at {u}"
        for w in adj_set[u]:
            assert u not in adj_set[w], f"{name}: digon {u}<->{w}"
            radj[w].append(u)

    d_in = [len(radj[u]) for u in range(n)]
    d_out = [len(adj_set[u]) for u in range(n)]
    assert min(d_in) >= 1, f"{name}: has source!"
    sinks = [u for u in range(n) if d_out[u] == 0]
    e = 1 if n % 2 == 0 else 0

    min_margin = 10**9
    clean_dom_fails = 0
    q0_dom_fails = 0
    max_q0 = 0

    for v in range(n):
        if d_out[v] == 0:
            continue
        rem = set(range(n)) - {v} - adj_set[v]
        Q0 = set()
        R0 = set()
        while True:
            non_iso_src = None
            for x in sorted(rem):
                if not any(p in rem for p in radj[x]):
                    if any(y in rem for y in adj_set[x]):
                        non_iso_src = x
                        break
            if non_iso_src is None:
                break
            Q0.add(non_iso_src)
            to_del = {non_iso_src} | (adj_set[non_iso_src] & rem)
            R0 |= to_del
            rem -= to_del

        max_q0 = max(max_q0, len(Q0))
        S_iso = set()
        I_cov = set()
        for x in sorted(rem):
            if not any(p in rem for p in radj[x]):
                assert not any(y in rem for y in adj_set[x])
                if any(p in R0 for p in radj[x]):
                    I_cov.add(x)
                else:
                    S_iso.add(x)

        req = d_out[v] + 2 + e + (len(R0) - 2 * len(Q0)) + len(I_cov)
        margin = len(S_iso) - req
        if margin < min_margin:
            min_margin = margin

        out_U = set()
        for u in S_iso | I_cov:
            out_U |= adj_set[u]
        if adj_set[v].issubset(out_U):
            clean_dom_fails += 1

        out_Q0 = set()
        for u in Q0:
            out_Q0 |= adj_set[u]
        if adj_set[v].issubset(out_Q0):
            q0_dom_fails += 1

    print(f"[{name}] n={n} ({'even' if e else 'odd'}), Delta^-={max(d_in)}, Delta^+={max(d_out)}, "
          f"|Z|={len(sinks)}, max|Q0|={max_q0}, min_Thm21+_margin={min_margin}, "
          f"CleanDom_fails={clean_dom_fails}, Q0Dom_fails={q0_dom_fails}")
    return min_margin, clean_dom_fails, q0_dom_fails


def find_diamond_free_2reg_oriented():
    verts = [(x, y) for x in range(7) for y in range(3)]
    idx = {v: i for i, v in enumerate(verts)}
    def mul(u, v):
        return ((u[0] + pow(2, u[1], 7) * v[0]) % 7, (u[1] + v[1]) % 3)
    gens = [(1, 0), (0, 1)]
    adj = [[] for _ in range(21)]
    for u in verts:
        for g in gens:
            adj[idx[u]].append(idx[mul(u, g)])
    for u in range(21):
        for w in adj[u]:
            assert u not in adj[w], "digon!"
    radj = [[] for _ in range(21)]
    for u in range(21):
        for w in adj[u]:
            radj[w].append(u)
    diamonds = 0
    for v in range(21):
        Npv = set(adj[v])
        for x in range(21):
            if x != v and x not in Npv:
                if set(radj[x]).issubset(Npv):
                    diamonds += 1
    assert diamonds == 0, f"F_21 had {diamonds} diamonds!"
    return 21, adj


def attach_sinks(n0: int, adj0: list[list[int]], L: int):
    n = n0 * (L + 1)
    adj = [list(adj0[u]) for u in range(n0)] + [[] for _ in range(n0 * L)]
    for u in range(n0):
        for j in range(L):
            z = n0 + u * L + j
            adj[u].append(z)
    return n, adj


def main():
    print("=== EXACT FRACTION STEP-1 DISCHARGING TABLES ===")
    for label, e, d_in, w3_fwd in [
        ("Odd  SF Delta^- <= 6 (L158/L164 audit)", 0, 6, True),
        ("Even SF Delta^- <= 7 (NEW Thm A)",       1, 7, False),
        ("Odd  SF Delta^- <= 7 (frontier)",        0, 7, True),
        ("Even SF Delta^- <= 8 (frontier)",        1, 8, False),
    ]:
        s_cnt, r_cnt, max_rc1, res_s, res_r = verify_step1_discharging(e, d_in, w3_fwd)
        print(f"\n--- {label} (e={e}, Delta^-={d_in}) ---")
        print(f"  sender_states={s_cnt}, receiver_states={r_cnt}, max_recv_c1={max_rc1}")
        print(f"  residual_receivers={len(res_r)}")
        print(f"  residual_senders ({len(res_s)}):")
        for item in res_s:
            print(f"    d^-={item[0]}, alpha={item[1]}, V{item[2]}, d^+={item[3]}: c0={item[4]}, c1={item[5]}")

    print("\n=== ODD-ORDER SINK-BEARING SHARPNESS CERTIFICATES ===")
    n0 = 11
    adj0_11 = [[(u + s) % n0 for s in (1, 3, 4)] for u in range(n0)]
    n55, adj55 = attach_sinks(n0, adj0_11, 4)
    test_digraph_min_ce_conditions(n55, adj55, "D_sink(11, L=4) [Delta^-=3]")

    n0_21, adj0_21 = find_diamond_free_2reg_oriented()
    n105, adj105 = attach_sinks(n0_21, adj0_21, 4)
    test_digraph_min_ce_conditions(n105, adj105, "D_sink(F_21, L=4) [Delta^-=2]")


if __name__ == "__main__":
    main()
