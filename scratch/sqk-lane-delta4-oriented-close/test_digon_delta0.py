from itertools import product

for d in [2, 3]:
    print(f"=== d = {d} ===")
    valid_no_vstar = 0
    valid_with_vstar = 0
    in_opts = [m for m in range(1, 1 << d)]
    out_opts = [m for m in range(1, 1 << d) if bin(m).count('1') >= 2]
    for ins in product(in_opts, repeat=d):
        if any(sum((ins[s] >> x) & 1 for s in range(d)) > 2 for x in range(d)):
            continue
        for outs in product(out_opts, repeat=d):
            ok_no = True
            ok_yes = True
            for s in range(d):
                ns = outs[s]
                dp = bin(ns).count('1')
                Ss = [s2 for s2 in range(d) if s2 != s and (ins[s2] & ~ns) == 0]
                Ts_mask = 0
                for s2 in Ss:
                    Ts_mask |= outs[s2]
                Ts_mask &= ~ns
                if len(Ss) < dp + bin(Ts_mask).count('1'):
                    ok_no = False
                    if len(Ss) + 1 < d:
                        ok_yes = False
            if ok_no:
                valid_no_vstar += 1
            if ok_yes:
                valid_with_vstar += 1
    print(f"  valid (v* not in S(s)): {valid_no_vstar}, valid (v* allowed in S(s)): {valid_with_vstar}")
