from fractions import Fraction
from probe_basics import get_qks, exact_wlqk_lp

# Test H_tilde(0,3), (1,3), (2,3) under w(u*) + w(a*) + 1/2 w(B) >= 1/2
B_tours = {
    0: [[]],
    1: [[0]],
    2: [[2, 0]],
}
M3s = [
    [6, 4, 0],  # T3
    [2, 4, 1],  # C3
    [2, 4, 0],  # P3
    [0, 5, 0],  # OutStar
    [2, 0, 2],  # InStar
]

for b in (0, 1, 2):
    n = 2 + b + 3
    # Constraint: -w(0) - w(1) - 1/2 sum_{j in B} w(2+j) <= -1/2
    c = [Fraction(-1), Fraction(-1)] + [Fraction(-1, 2)] * b + [Fraction(0)] * 3
    tot = 0
    fails = 0
    min_t = Fraction(1)
    for Bg in B_tours[b]:
        for mi, Mg in enumerate(M3s):
            has_ne02 = (mi >= 2)
            p3 = 3 ** (b * 3)
            for code in range(p3):
                adj = [0] * n
                adj[0] = 2
                for j in range(b):
                    adj[2 + j] = Bg[j] << 2
                for k in range(3):
                    adj[2 + b + k] = 1 | (Mg[k] << (2 + b))
                x = code
                bad = False
                for j in range(b):
                    nm = 0
                    for k in range(3):
                        t = x % 3; x //= 3
                        if t == 0: nm |= (1 << k)
                        elif t == 1: adj[2 + j] |= (1 << (2 + b + k))
                        else: adj[2 + b + k] |= (1 << (2 + j))
                    if has_ne02 and (nm & 5) == 5:
                        bad = True
                        break
                if bad: continue
                # Test worst case aM = 000! (Wait: if aM = 000, might violate d^-(m) >= 1, so check d^-(m) >= 1)
                in_m = [0, 0, 0]
                for u in range(2, n):
                    for k in range(3):
                        if (adj[u] >> (2 + b + k)) & 1:
                            in_m[k] += 1
                # Test ALL aM masks where in_m[k] + aM[k] >= 1 (even just SF, not even delta^- >= 2!)
                req_aM = 0
                for k in range(3):
                    if in_m[k] == 0: req_aM |= (1 << k)
                adj[1] = req_aM << (2 + b)
                tot += 1
                qks = get_qks(n, adj)
                cov0 = [cm for q, cm in qks if not ((q >> 1) & 1)]
                # Quick SP check
                all_v = (1 << n) - 1
                if any((c1 | c2) == all_v for c1 in cov0 for c2 in cov0):
                    continue
                t, w, _ = exact_wlqk_lp(n, cov0, [(c, Fraction(-1, 2))])
                if t < min_t:
                    min_t = t
                if t < Fraction(1, 2):
                    fails += 1
                    if fails <= 3:
                        print(f"  FAIL b={b} mi={mi} req_aM={req_aM} t={t} w={w}")
    print(f"H_tilde({b}, 3) under CL-weight (delta^->=1): tot={tot}, fails={fails}, min_t={min_t}")
