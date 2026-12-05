from itertools import product

def analyze_even_d3():
    l185_tuples = []
    for l1 in range(6):
        for l2 in range(l1 + 1):
            for l3 in range(l2 + 1):
                for b in range(6):
                    S = l1 + l2 + l3 + b
                    if S < 11 or S > 15:
                        continue
                    ok = False
                    for b12 in range(b + 1):
                        for b13 in range(b - b12 + 1):
                            for b23 in range(b - b12 - b13 + 1):
                                b123 = b - b12 - b13 - b23
                                if (l1 + b12 + b13 + b123 <= 5 and
                                    l2 + b12 + b23 + b123 <= 5 and
                                    l3 + b13 + b23 + b123 <= 5):
                                    ok = True
                                    break
                            if ok: break
                        if ok: break
                    if ok:
                        l185_tuples.append((l1, l2, l3, b, S))
    print(f"Lane 185 (a_i+e_i>=1) tuples (l1>=l2>=l3, b, S): {len(l185_tuples)}")
    print(f"  S=15 tuples: {[t for t in l185_tuples if t[4] == 15]}")

    high_S_tuples = []
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for l3 in range(l2 + 1):
                for b in range(7):
                    S = l1 + l2 + l3 + b
                    if S < 16 or S > 18:
                        continue
                    ok = False
                    for b12 in range(b + 1):
                        for b13 in range(b - b12 + 1):
                            for b23 in range(b - b12 - b13 + 1):
                                b123 = b - b12 - b13 - b23
                                if (l1 + b12 + b13 + b123 <= 6 and
                                    l2 + b12 + b23 + b123 <= 6 and
                                    l3 + b13 + b23 + b123 <= 6):
                                    ok = True
                                    break
                            if ok: break
                        if ok: break
                    if ok:
                        high_S_tuples.append((l1, l2, l3, b, S))
    print(f"Uncircular S in {{16,17,18}} tuples (l1>=l2>=l3, b, S): {len(high_S_tuples)}")
    for t in high_S_tuples:
        print(" ", t)

def test_odd_d2():
    tuples_le9 = []
    tuples_ge10 = []
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for b in range(7):
                S = l1 + l2 + b
                if S < 7 or S > 12:
                    continue
                if l1 + b > 6 or l2 + b > 6:
                    continue
                if S <= 9:
                    if l1 + b <= 5 and l2 + b <= 5:
                        tuples_le9.append((l1, l2, b, S))
                else:
                    tuples_ge10.append((l1, l2, b, S))
    print(f"\nOdd-n d+(v)=2: S<=9 tuples (a_i+e_i>=1): {len(tuples_le9)}")
    for t in tuples_le9:
        print(" ", t)
    print(f"Odd-n d+(v)=2: S in {{10,11,12}} tuples: {len(tuples_ge10)}")
    for t in tuples_ge10:
        print(" ", t)

analyze_even_d3()
test_odd_d2()
