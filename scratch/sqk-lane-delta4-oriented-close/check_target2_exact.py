from fractions import Fraction

print("=== Exact upper bound on Phi_loc^*(v) when a_1(v) = 1 (with ALL V1-leaves u_1..u_q) ===")
for k in [2, 3, 4]:
    for q in range(1, k + 1):
        r = k - q
        best = Fraction(-100)
        best_cfgs = []
        for av in [0, 1]:
            for t_size in range(0, 5):
                # Note: A(x) cap A(v) = empty ALWAYS for every x in N^-(v)!
                # Proof: w in A(v) => v in S(w) => N^-(v) <= N^+(w) => w -> x;
                #        w in A(x) => x in S(w) => x not in N^+[w] => w NOT-> x! Contradiction!
                # Also: a_1(v) = 1 => v not in A(x) for all x in N^-(v)!
                # Also: u_1..u_q in L => u_j not in A(x) for all x in N^-(v)!
                # Also: if av = 1 (A(v) = {p}), p -> w_j => w_j not in N^-(p) = A(u_i) (oriented)!
                a_leaf_max = min(4, (0 if av == 1 else r) + t_size)
                a_non_max = min(4, max(0, r - 1) + t_size)
                val = q * (a_leaf_max - 2) + r * (Fraction(a_non_max, 2) - 1) - t_size
                if val > best:
                    best = val
                    best_cfgs = [(av, t_size, a_leaf_max, a_non_max)]
                elif val == best:
                    best_cfgs.append((av, t_size, a_leaf_max, a_non_max))
        print(f"k={k}, q={q} (r={r}): max Phi_loc*(v) = {str(best):>5}  (after -1 lh-arc: {str(best-1):>5})  cfgs={best_cfgs}")

print("\n=== Including non-V1 leaves (q_nv1 > 0) with exact A(x) cap A(v) = empty ===")
for k in [2, 3, 4]:
    for q_v1 in range(0, k + 1):
        for q_nv1 in range(0, k - q_v1 + 1):
            q = q_v1 + q_nv1
            if q == 0:
                continue
            r = k - q
            best = Fraction(-100)
            best_cfg = None
            for t_size in range(0, 5):
                a_leaf_max = min(4, r + t_size)
                a_non_max = min(4, max(0, r - 1) + t_size)
                val = q_v1 * (a_leaf_max - 2) + q_nv1 * (a_leaf_max - 1) + r * (Fraction(a_non_max, 2) - 1) - t_size
                if val > best:
                    best = val
                    best_cfg = (t_size, a_leaf_max, a_non_max)
            if best > 1:
                print(f"k={k}, q_v1={q_v1}, q_nv1={q_nv1} (r={r}): max Phi_loc*(v) = {str(best):>5} (after -1: {str(best-1):>5}) cfg={best_cfg}")
