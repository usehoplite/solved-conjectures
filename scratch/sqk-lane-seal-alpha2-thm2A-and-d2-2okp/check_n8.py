from fractions import Fraction

n = 8
arcs = [(0,4),(0,5),(0,6),(1,2),(1,4),(2,3),(2,7),(3,0),(3,1),(4,5),(4,6),(4,7),(5,6),(6,1),(6,2),(6,3),(7,0),(7,5),(7,6)]
out = [0]*n; inn = [0]*n
for u, v in arcs:
    out[u] |= 1<<v; inn[v] |= 1<<u

def out_m(s):
    r = 0
    for i in range(n):
        if (s>>i)&1: r |= out[i]
    return r

def is_qk(q):
    oq = out_m(q)
    if oq & q: return False
    return (q | oq | out_m(oq)) == (1<<n)-1

qks = []
for i in range(n):
    if is_qk(1<<i): qks.append(1<<i)
    for j in range(i+1, n):
        if not ((out[i]>>j)&1) and not ((out[j]>>i)&1):
            if is_qk((1<<i)|(1<<j)): qks.append((1<<i)|(1<<j))

print("n=8 QKs:", [[i for i in range(n) if (q>>i)&1] for q in qks])

def eval_w(w):
    W = sum(w)
    mw = lambda m: sum(w[i] for i in range(n) if (m>>i)&1)
    qkp = [0]*n; in_qk = 0
    mqk = 0
    for q in qks:
        in_qk |= q
        mqk = max(mqk, mw(q | out_m(q)))
        bits = [i for i in range(n) if (q>>i)&1]
        if len(bits) == 2:
            qkp[bits[0]] |= 1<<bits[1]; qkp[bits[1]] |= 1<<bits[0]
    mphi = max(Fraction(mw((1<<i)|out[i])) + Fraction(mw(qkp[i]), 2) for i in range(n) if (in_qk>>i)&1)
    full = (1<<n)-1
    vs = max(range(n), key=lambda i: Fraction(mw((1<<i)|out[i])) + Fraction(mw(full & ~(out[i]|inn[i]|(1<<i))), 2))
    Mv = full & ~(out[vs]|inn[vs]|(1<<vs))
    if Mv:
        us = max([u for u in range(n) if (Mv>>u)&1], key=lambda u: (mw(((1<<u)|out[u])&Mv), bin(((1<<u)|out[u])&Mv).count('1')))
        Is = (1<<vs)|(1<<us)
    else:
        Is = 1<<vs
    B = full & ~(Is | out_m(Is) | out_m(out_m(Is)))
    bqks = [mw(q|out_m(q)) for q in qks if q & B]
    mb = max(bqks) if bqks else 0
    return mphi/W, Fraction(mb, W), Fraction(mqk, W), [i for i in range(n) if (B>>i)&1], vs, [i for i in range(n) if (Is>>i)&1]

for w in [
    [0,92,96,92,0,84,8,0],
    [0,100,100,100,0,100,1,0],
    [0,100,100,100,0,100,0,0],
    [0,100,100,100,0,90,0,0],
    [0,10,10,10,0,11,0,0],
    [1,100,100,100,1,100,0,1],
    [0,100,100,100,0,105,0,0],
]:
    print(w, "->", eval_w(w))
