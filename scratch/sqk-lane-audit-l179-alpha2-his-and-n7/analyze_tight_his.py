from fractions import Fraction

# Inspect the n=7 strict-HIS B(I*)_hit = 0.502500 witness
n = 7
arcs = [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,5),(3,6),(4,0),(5,0),(5,1),(5,2),(5,4),(5,6),(6,1),(6,2)]
outm = [0]*n
for u,v in arcs: outm[u] |= (1<<v)
full = (1<<n)-1
def cl(S):
    r = S
    for i in range(n):
        if (S>>i)&1: r |= outm[i]
    return r
def r2(S): return cl(cl(S))

iset = [1<<i for i in range(n)]
for i in range(n):
    for j in range(i+1, n):
        if not ((outm[i]>>j)&1) and not ((outm[j]>>i)&1):
            iset.append((1<<i)|(1<<j))
qks = [S for S in iset if r2(S) == full]
Istar = 1<<0
B = full & ~r2(Istar)
print("n=7 witness: I*={0}, N+[I*] =", [i for i in range(n) if (cl(Istar)>>i)&1], "B(I*) =", [i for i in range(n) if (B>>i)&1])
print("All QKs:", [[i for i in range(n) if (Q>>i)&1] for Q in qks])
print("QKs hitting B(I*):", [[i for i in range(n) if (Q>>i)&1] for Q in qks if Q & B])
w = [Fraction(0), Fraction(1,4), Fraction(1,4), Fraction(0), Fraction(0), Fraction(0), Fraction(1,2)]
print("At limit w=(0,1/4,1/4,0,0,0,1/2):")
print("  w(N+[I*]) =", sum(w[i] for i in range(n) if (cl(Istar)>>i)&1))
for Q in qks:
    if Q & B:
        print("  B-hit QK", [i for i in range(n) if (Q>>i)&1], "cov =", sum(w[i] for i in range(n) if (cl(Q)>>i)&1))
for Q in qks:
    if not (Q & B):
        print("  non-B QK", [i for i in range(n) if (Q>>i)&1], "cov =", sum(w[i] for i in range(n) if (cl(Q)>>i)&1))
