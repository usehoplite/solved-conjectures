from fractions import Fraction

# Check the exact Farkas reason why the n=10 B(I*)_hit=0 graph cannot be STRICTLY HIS-free with I*={1} max!
n = 10
arcs = [(0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,7), (1,9), (2,1), (2,3), (2,5), (2,6), (3,0), (3,9), (4,6), (4,7), (5,1), (5,4), (6,4), (6,5), (6,7), (6,8), (7,3), (7,8), (8,0), (8,3), (8,4), (8,5), (8,9), (9,2), (9,4), (9,6), (9,7)]
outm = [0]*n
for u,v in arcs: outm[u] |= (1<<v)
def cl(S):
    r = S
    for i in range(n):
        if (S>>i)&1: r |= outm[i]
    return r
iset = [1<<i for i in range(n)]
for i in range(n):
    for j in range(i+1, n):
        if not ((outm[i]>>j)&1) and not ((outm[j]>>i)&1):
            iset.append((1<<i)|(1<<j))
Istar = 1<<1
cl_star = cl(Istar)
# Check which IS I have cl(I) supset cl(I*)!
for I in iset:
    if I != Istar and (cl(I) & cl_star) == cl_star:
        print("IS I with N+[I] supset N+[I*]:", [i for i in range(n) if (I>>i)&1], "N+[I]=", [i for i in range(n) if (cl(I)>>i)&1])
