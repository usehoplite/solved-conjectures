#!/usr/bin/env python3
from fractions import Fraction
import sys
sys.path.insert(0, "scratch/sqk-lane-cl-lift-wlqk")
from cl_lift_exact import *

adj8 = [32,77,48,192,193,26,161,6]
full = (1<<8)-1
for x in range(8):
    hx = full & ~(adj8[x] | (1<<x))
    k, sa, ov = induced_subgraph(8, adj8, hx)
    qs = enumerate_qks(k, sa)
    sc = [closed_out_mask(sa, q) for q in qs]
    A_ge = [[Fraction(1) if ((sc[q]>>i)&1) else Fraction(0) for q in range(len(qs))] for i in range(k)]
    val, mu = exact_simplex_min([Fraction(0)]*len(qs), A_ge, [Fraction(1,2)]*k, [[Fraction(1)]*len(qs)], [Fraction(1)])
    print(f"x={x} k={k} |Q|={len(qs)} val={val}")
