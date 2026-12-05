n = 12
arcs_str = "1->0 1->2 1->5 1->6 1->8 2->0 2->8 3->0 4->0 4->3 4->8 5->0 5->3 5->8 5->9 5->11 6->3 6->8 7->0 7->4 8->3 9->2 9->3 9->6 9->8 10->1 10->3 10->4 10->6 10->7 11->2 11->6 11->9 11->10"
out = [0]*n; inn = [0]*n
for tok in arcs_str.split():
    u, v = map(int, tok.split("->"))
    out[u] |= 1<<v; inn[v] |= 1<<u

ALL = (1<<n)-1
def is_dag(S):
    rem = S
    while rem:
        srcs = sum(1<<v for v in range(n) if (rem>>v)&1 and (inn[v]&rem)==0)
        if not srcs: return False
        rem &= ~srcs
    return True
def dag_ker(S):
    rem, K = S, 0
    while rem:
        srcs = sum(1<<v for v in range(n) if (rem>>v)&1 and (inn[v]&rem)==0)
        K |= srcs
        kill = srcs
        for v in range(n):
            if (srcs>>v)&1: kill |= out[v]&rem
        rem &= ~kill
    return K
def np_open(S):
    r = 0
    for v in range(n):
        if (S>>v)&1: r |= out[v]
    return r
def np_closed(S): return S | np_open(S)
def nm_open(S):
    r = 0
    for v in range(n):
        if (S>>v)&1: r |= inn[v]
    return r
def is_cic(V1):
    V2 = ALL ^ V1
    return is_dag(V1) and is_dag(V2) and (V1 & ~np_open(V2)) == 0
def thm33_U(V1):
    V2 = ALL ^ V1
    K1, K2 = dag_ker(V1), dag_ker(V2)
    W = V2 & ~(K2 | np_closed(K1) | nm_open(K1))
    K1s = K1 | dag_ker(W)
    return ALL & ~np_closed(np_closed(K1s))
def greedy_grow(V1):
    changed = True
    while changed:
        changed = False
        V2 = ALL ^ V1
        for x in range(n):
            if (V2>>x)&1 and is_cic(V1 | (1<<x)):
                V1 |= (1<<x); changed = True; break
    return V1
def bits(m): return [v for v in range(n) if (m>>v)&1]

for start in [991, 1885, 3037, 1021]:
    V1 = start
    U = thm33_U(V1)
    V2 = ALL ^ V1
    K1, K2 = dag_ker(V1), dag_ker(V2)
    print(f"V1={V1} V2={bits(V2)} K1={bits(K1)} K2={bits(K2)} U={bits(U)}")

# Check Mode 3 from 991:
V1 = 991
seen = {}
for step in range(10):
    V1 = greedy_grow(V1)
    U = thm33_U(V1)
    if U == 0:
        print(f"Mode 3 PASSED at step {step} with V1={V1} V2={bits(ALL^V1)}")
        break
    if V1 in seen:
        print(f"Mode 3 CYCLED at step {step} back to {seen[V1]} (V1={V1})")
        break
    seen[V1] = step
    V2 = ALL ^ V1
    srcs_U = [x for x in bits(U) if (inn[x]&U)==0]
    s = srcs_U[0]
    Sv = sum(1<<v for v in bits(V1) if (inn[v]&V2)==(1<<s))
    print(f"  step {step}: V2={bits(V2)} U={bits(U)} srcs_U={srcs_U} pick s={s} Sv={bits(Sv)}")
    V1 = (V1 & ~Sv) | (1<<s)

# Check side-swap from 991:
V1_sw = ALL ^ 991
while True:
    V2_sw = ALL ^ V1_sw
    uncov = V1_sw & ~np_open(V2_sw)
    if not uncov: break
    V1_sw &= ~uncov
print(f"Side-swap of 991 -> V1={bits(V1_sw)} V2={bits(ALL^V1_sw)} U={bits(thm33_U(V1_sw))}")
print(f"Side-swap + grow -> V1={bits(greedy_grow(V1_sw))} U={bits(thm33_U(greedy_grow(V1_sw)))}")
