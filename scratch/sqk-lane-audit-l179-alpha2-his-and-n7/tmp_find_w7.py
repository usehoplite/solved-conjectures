import random
from fractions import Fraction
import verify_all as v

# Constructive W7_Bhit: I*={0}, N+(0)={1,2,3}, C={5,6}, B(0)={4}, N-(3)={0}, 4->0, no N+[0]->4
rng = random.Random(42)
for t in range(5000):
    arcs = [(0,1),(0,2),(0,3),(4,0)]
    # 3 -> some of {1,2,5,6}, NO arcs into 3 except (0,3)!
    for j in [1,2,5,6]:
        if rng.random() < 0.6: arcs.append((3,j))
    # Ensure 4 has in-neighbor from C={5,6}
    arcs.append((5,4))
    if rng.random() < 0.5: arcs.append((6,4))
    # Ensure C={5,6} has in-neighbors from {1,2,3}
    for c in [5,6]:
        u = rng.choice([1,2,3])
        if (u,c) not in arcs: arcs.append((u,c))
    # Random arcs among {1,2,5,6} and from {1,2,5,6} to 0 and from 4 to {1,2,5,6}
    pairs = [(1,2),(1,5),(1,6),(2,5),(2,6),(5,6),(1,0),(2,0),(5,0),(6,0),(4,1),(4,2),(4,5),(4,6)]
    for u, wv in pairs:
        if u in (1,2,3) and wv == 4: continue
        if wv == 3: continue
        if u == 4 and wv in (1,2):
            if rng.random() < 0.25: arcs.append((u,wv))
            continue
        r = rng.random()
        if u in (1,2,5,6) and wv == 0:
            if r < 0.5: arcs.append((u,0))
        elif u == 4:
            if r < 0.4: arcs.append((4,wv))
        else:
            if r < 0.4: arcs.append((u,wv))
            elif r < 0.8: arcs.append((wv,u))
            elif r < 0.9: arcs.append((u,wv)); arcs.append((wv,u))
    arcs = sorted(set(arcs))
    om, im = v.build_masks(7, arcs)
    if not v.is_sc(7, om): continue
    iset = [S for S in v.all_independent_sets(7, om, im) if S]
    if max(S.bit_count() for S in iset) != 2: continue
    I = 1<<0
    B = 127 & ~v.reach2(7, om, I)
    if B != (1<<4): continue
    qks = v.get_qks(7, om, im)
    bh_qks = [Q for Q in qks if Q & B]
    if not bh_qks: continue
    if any((v.closed_out(7, om, Q) >> 3) & 1 for Q in bh_qks): continue
    cI = v.closed_out(7, om, I)
    if any(J != I and (v.closed_out(7, om, J) & cI) == cI and v.closed_out(7, om, J) != cI for J in iset): continue
    def lp(his):
        A, b = [], []
        if his:
            for S in iset:
                op = v.closed_out(7, om, S) & ~S
                A.append([Fraction(1 if (S>>i)&1 else (-1 if (op>>i)&1 else 0)) for i in range(7)] + [Fraction(0)])
                b.append(Fraction(0))
        for J in iset:
            if J == I: continue
            cJ = v.closed_out(7, om, J)
            A.append([Fraction((1 if (cJ>>i)&1 else 0) - (1 if (cI>>i)&1 else 0)) for i in range(7)] + [Fraction(0)])
            b.append(Fraction(0))
        for Q in bh_qks:
            cQ = v.closed_out(7, om, Q)
            A.append([Fraction(1 if (cQ>>i)&1 else 0) for i in range(7)] + [Fraction(-1)])
            b.append(Fraction(0))
        return v.solve_exact_lp(8, A, b, [[Fraction(1)]*7 + [Fraction(0)]], [Fraction(1)], [Fraction(0)]*7 + [Fraction(1)])
    r0 = lp(False)
    if r0 and r0[0] == 0:
        r1 = lp(True)
        if r1 and r1[0] == Fraction(1, 2):
            print("FOUND W7_Bhit_jump:", arcs)
            print("  bh_qks:", [[i for i in range(7) if (Q>>i)&1] for Q in bh_qks])
            print("  unc =", r0[0], "w0 =", r0[1][:7])
            print("  his =", r1[0], "w1 =", r1[1][:7])
            raise SystemExit(0)
print("None")
