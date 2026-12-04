from fractions import Fraction
from test_q234_constructions import eval_disch_exact

k = 3
n = 12 * k
arcs = set()
def vid(i, r): return 12 * (i % k) + r
for i in range(k):
    for a in range(2):
        A_v = vid(i, a)
        B_v = vid(i, 2 + a)
        arcs.add((A_v, vid(i + 1, 0)))
        arcs.add((A_v, vid(i + 1, 1)))
        for b in range(2):
            la = vid(i, 4 + 2 * a + b)
            arcs.add((A_v, la))
            arcs.add((la, B_v))
        arcs.add((B_v, vid(i + 1, 0)))
        arcs.add((B_v, vid(i + 1, 1)))
        for b in range(2):
            lb = vid(i, 8 + 2 * a + b)
            arcs.add((B_v, lb))
            arcs.add((lb, vid(i, 2 + (1 - a))))

m1, max_lh, p13, p123 = eval_disch_exact(n, arcs, "q=4 ALL-t1-fail 36v (A+B)")
names = ["A0","A1","B0","B1","LA00","LA01","LA10","LA11","LB00","LB01","LB10","LB11"]
for r in range(12):
    print(f"  {names[r]:>4}: m1={m1[r]:>2}, p13={str(p13[r]):>5}, p123={str(p123[r]):>5}")
