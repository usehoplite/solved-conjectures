from fractions import Fraction

print("=== Exact local Phi_loc^*(v) analysis with leaf-exclusion & oriented av=1 constraints ===")
for k in [2, 3, 4]:
    for q in range(1, k + 1):
        r = k - q
        best = Fraction(-100)
        best_cfg = None
        for av in [0, 1]:
            for t_size in range(0, 5):
                if av == 1:
                    a_leaf = min(4, 1 + t_size)
                else:
                    a_leaf = min(4, 1 + r + t_size)
                a_non = min(4, r + av + t_size)
                val = q * (a_leaf - 2) + r * (Fraction(a_non, 2) - 1) - t_size
                if val > best:
                    best = val
                    best_cfg = (av, t_size, a_leaf, a_non)
        print(f"k={k}, q={q} (r={r}): max Phi_loc*(v) = {str(best):>5}  (av={best_cfg[0]}, |T^-1|={best_cfg[1]}, a_leaf={best_cfg[2]}, a_non={best_cfg[3]})")
