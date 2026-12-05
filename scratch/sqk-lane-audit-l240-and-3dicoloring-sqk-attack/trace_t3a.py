def dag_out_kernel(n, out, in_, mask):
    rem = mask; K = 0
    while rem:
        srcs = 0; m = rem
        while m:
            v = (m & -m).bit_length() - 1; m &= m - 1
            if (in_[v] & rem) == 0: srcs |= 1 << v
        assert srcs != 0, "not acyclic!"
        K |= srcs
        dom = srcs; m = srcs
        while m:
            v = (m & -m).bit_length() - 1; m &= m - 1
            dom |= (out[v] & rem)
        rem &= ~dom
    return K

names = ['v', 'p', 'u', 'z', 'q0', 'r0', 'w', 'r1', 'a', 'ap', 'b', 'bp', 'd']
idx = {s: i for i, s in enumerate(names)}
n = len(names)
out = [0]*n; in_ = [0]*n
def add(x, y):
    u, v = idx[x], idx[y]
    out[u] |= 1<<v; in_[v] |= 1<<u

edges = [
    # V2_0 = {q0, z, u, p}
    ('q0','z'), ('q0','u'), ('z','u'), ('z','p'), ('u','p'),
    # p -> S0 = {v, r0, w, a, ap}
    ('p','v'), ('p','r0'), ('p','w'), ('p','a'), ('p','ap'),
    ('ap','a'), ('a','u'),
    ('r0','q0'), ('w','z'),
    # u -> S1 = {r1, b, bp}
    ('u','r1'), ('u','b'), ('u','bp'),
    ('bp','b'), ('b','z'), ('r1','w'),
    # d in V1_0 stays in V1 forever to keep q0 out of X
    ('q0','d'), ('d','q0'),
]
for x, y in edges: add(x, y)

V1 = sum(1<<idx[x] for x in ['v','r0','w','a','ap','r1','b','bp','d'])
V2 = sum(1<<idx[x] for x in ['p','u','z','q0'])

def show(mask): return [names[i] for i in range(n) if (mask>>i)&1]

for t in range(5):
    K2 = dag_out_kernel(n, out, in_, V2)
    V1_out = V1
    for i in range(n):
        if (V1>>i)&1: V1_out |= out[i]
    X = V2 & ~V1_out
    srcX = sum(1<<i for i in range(n) if ((X>>i)&1) and (in_[i]&X)==0)
    P = K2 & srcX
    print(f"t={t}: V1={show(V1)} V2={show(V2)} K2={show(K2)} X={show(X)} srcX={show(srcX)} P={show(P)}")
    if P == 0: break
    # choose single pivot if desired, or batch
    S = sum(1<<i for i in range(n) if ((V1>>i)&1) and ((in_[i]&V2)&~P)==0)
    print(f"   pivot P={show(P)} -> S={show(S)}")
    V1 = (V1 & ~S) | P
    V2 = (V2 & ~P) | S
