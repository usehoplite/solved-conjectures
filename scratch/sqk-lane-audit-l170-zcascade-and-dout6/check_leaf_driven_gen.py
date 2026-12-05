#!/usr/bin/env python3
"""
Check ALL cases of arbitrary-depth leaf-driven (S_init(v) <= W_1 for all v)
even-n oriented Delta^+(D) <= 6 min-CEs!
"""

def check_all_max_ell0():
    sols = []
    for M0 in range(1, 7):
        for r in range(0, 7 - M0):
            for ind in (0, 1):
                if r * M0 + ind >= M0 + r + 3:
                    if ind == 0:
                        sols.append((M0, r, ind, "OK_if_ind0", r * M0 - (M0 + r + 3)))
                    else:
                        min_e1 = max(0, r + 2 - (r - 2) * M0)
                        for e1 in range(min_e1, M0 + 1):
                            for r_oth in range(0, 6 - e1):
                                if r_oth * M0 + 1 >= e1 + r_oth + 4:
                                    sols.append((M0, r, ind, f"e1={e1},r_oth={r_oth}", r * M0 + 1 - (M0 + r + 3)))
    print("Surviving (M0, r, ind, detail, slack) for arbitrary-depth leaf-driven even-n D+<=6:")
    for s in sols:
        print(" ", s)

if __name__ == "__main__":
    check_all_max_ell0()
