import random
from fractions import Fraction
import verify_all as v

# 1. Check unconstrained LP on W10_HIS_Bhit
arcs1 = [(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,9),(2,0),(2,6),(3,1),(3,2),(3,4),(3,5),(3,6),(3,8),(3,9),(4,1),(4,5),(4,6),(4,8),(4,9),(5,2),(5,4),(5,8),(5,9),(6,0),(6,5),(6,9),(7,3),(7,4),(7,5),(8,5),(8,6),(8,7),(9,6),(9,7),(9,8)]
om1, im1 = v.build_masks(10, arcs1)
I1 = (1<<0)|(1<<9)
def bhit_lp(nn, om, im, Istar, use_his):
    iset = [S for S in v.all_independent_sets(nn, om, im) if S]
    qks = v.get_qks(nn, om, im)
    B = ((1<<nn)-1) & ~v.reach2(nn, om, Istar)
    bh_qks = [Q for Q in qks if Q & B]
    A, b = [], []
    if use_his:
        for S in iset:
            op = v.closed_out(nn, om, S) & ~S
            A.append([Fraction(1 if (S>>i)&1 else (-1 if (op>>i)&1 else 0)) for i in range(nn)] + [Fraction(0)])
            b.append(Fraction(0))
    cI = v.closed_out(nn, om, Istar)
    for J in iset:
        if J == Istar: continue
        cJ = v.closed_out(nn, om, J)
        A.append([Fraction((1 if (cJ>>i)&1 else 0) - (1 if (cI>>i)&1 else 0)) for i in range(nn)] + [Fraction(0)])
        b.append(Fraction(0))
    for Q in bh_qks:
        cQ = v.closed_out(nn, om, Q)
        A.append([Fraction(1 if (cQ>>i)&1 else 0) for i in range(nn)] + [Fraction(-1)])
        b.append(Fraction(0))
    res = v.solve_exact_lp(nn+1, A, b, [[Fraction(1)]*nn + [Fraction(0)]], [Fraction(1)], [Fraction(0)]*nn + [Fraction(1)])
    return res

r_u = bhit_lp(10, om1, im1, I1, False)
r_h = bhit_lp(10, om1, im1, I1, True)
print("W10_HIS_Bhit: unc LP =", r_u[0] if r_u else None, "HIS LP =", r_h[0] if r_h else None)

# 2. Check n=7 with unconstrained LP = 0 and HIS LP = 1/2 (allow |B| >= 1, any I*)
rng = random.Random(314)
for t in range(10000):
    arcs = [(i,j) for i in range(7) for j in range(7) if i!=j and rng.random()<0.52]
    om, im = v.build_masks(7, arcs)
    if not v.is_sc(7, om): continue
    iset = [S for S in v.all_independent_sets(7, om, im) if S]
    if max(S.bit_count() for S in iset) != 2: continue
    qks = v.get_qks(7, om, im)
    for I in iset:
        B = 127 & ~v.reach2(7, om, I)
        if not B: continue
        bh_qks = [Q for Q in qks if Q & B]
        bh_cov = 0
        for Q in bh_qks: bh_cov |= v.closed_out(7, om, Q)
        if bh_cov == 127: continue
        r0 = bhit_lp(7, om, im, I, False)
        if r0 and r0[0] == 0:
            r1 = bhit_lp(7, om, im, I, True)
            if r1 and r1[0] >= Fraction(1, 2):
                print("FOUND W7:", arcs, "I=", [i for i in range(7) if (I>>i)&1], "B=", [i for i in range(7) if (B>>i)&1], "unc=", r0[0], "his=", r1[0], "w0=", r0[1][:7])
                raise SystemExit(0)
print("Done")
