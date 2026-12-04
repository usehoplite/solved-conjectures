from itertools import product
from fractions import Fraction

worst = Fraction(-1000, 1)
pos_cfgs = []

for k in [1, 2, 3, 4]:
    for ds in product([1, 2, 3, 4], repeat=k):
        opts_per_i = []
        for i in range(k):
            opts = [(0, 0)]
            for r in range(ds[i] + 1, 5):
                for mask in range(1 << k):
                    if (mask >> i) & 1:
                        continue
                    if bin(mask).count("1") > r:
                        continue
                    opts.append((r, mask))
            opts_per_i.append(opts)
        for cfg in product(*opts_per_i):
            if all(r == 0 for r, _ in cfg):
                continue
            dp = [2] * k
            # Track distinct active V1 signatures (r_i, m_i): distinct signatures => distinct parents => |R(w)| = 0!
            active_v1_sigs = set()
            for j in range(k):
                v1_As = set()
                for i in range(k):
                    r_i, m_i = cfg[i]
                    if r_i > 0 and ds[i] == 1:
                        active_v1_sigs.add((r_i, m_i))
                    if r_i > 0 and ((m_i >> j) & 1):
                        dp[j] = max(dp[j], ds[i] + 1)
                        if ds[i] == 1:
                            v1_As.add((r_i, m_i))
                dp[j] = max(dp[j], len(v1_As) + 1)
            # Also if two active V1 vertices i1, i2 have s_{i2} in A_{i1} (or vice versa), they CANNOT share a parent!
            # (Already implied by (r, m_i) being distinct since i1 not in m_{i1} and i2 in m_{i1}!)
            # Upper bound on |R(w)|:
            max_Rw = min(ds)
            if len(active_v1_sigs) >= 2:
                max_Rw = 0
            min_F = max(r_i - bin(m_i).count("1") for r_i, m_i in cfg)
            inc = sum(Fraction(r_i - ds[i], dp[i]) for i, (r_i, m_i) in enumerate(cfg) if r_i > 0)
            phi = Fraction(min(0, max_Rw - k)) - min_F + inc
            if phi > worst:
                worst = phi
            if phi >= 0:
                pos_cfgs.append((phi, k, ds, cfg, dp, max_Rw, min_F, inc))

print(f"Worst Phi_loc (ALL k=1..4, ALL ds in 1..4): {worst} ({float(worst):.6f})")
print(f"Total configs with Phi_loc >= 0: {len(pos_cfgs)}")
for item in sorted(pos_cfgs, reverse=True)[:10]:
    print(" ", item)
