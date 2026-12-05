# Vertices: 0=v, 1=a, 2=c, 3=d, 4=p, 5=z, 6=u', 7=u, 8=w, 9=q, 10=e
names = ['v', 'a', 'c', 'd', 'p', 'z', "u'", 'u', 'w', 'q', 'e']
n = 11
out_adj = [set() for _ in range(n)]
def add(x, y):
    out_adj[names.index(x)].add(names.index(y))

# U0 = {v, a, c, d}, T0 = {p, z, u', u, w, q}
# Arcs for Step 0: p in P0, S0 = {v, a, c}, d stays in U1
add('p', 'v'); add('p', 'a'); add('p', 'c')
add('c', 'a') # c -> a in S0 so in T1, c in K2^(1) dominates a!
add('a', 'z'); add('a', "u'") # z, u' not in X0
add('d', 'u'); add('d', 'w') # u, w not in X0, and not in X1!
add('e', 'd'); add('z', 'e') # e in S2 dominates d in T3 so u enters K2^(3)!
add('p', 'q'); add("u'", 'q'); add('q', 'u') # q in K2^(1) dominates u, then p in K2^(2) dominates q!
add('c', 'w')
add('z', 'd') # d has in-neighbor z in T0\P0, so d stays in U1, then leaves at Step 1!
add('z', 'p'); add("u'", 'p') # z, u' -> p, so p leaves at Step 1!
add('u', 'z') # u -> z (dominates z in T0, and pushes z at Step 2!)
add('w', "u'") # w -> u' (dominates u' in T0, and keeps u' in U3 at Step 2!)
# Wait: u and w need in-neighbors in T1/T2 or U0? Both have d -> u, d -> w!
# What about u at Step 1? u is in T1, d -> u so u not in X1.
# To keep p in U0? No, p in T0, p has z -> p, u' -> p (SF).
# What about c in T1? c -> a, c has p -> c (in U1).
# What about v in T1? v has p -> v (in U1).
# Need u -> ? and w -> ? Everything is SF:
# v<-p, a<-p,c, c<-p, d<-z, p<-z,u', z<-a,u, u'<-a,w, u<-d, w<-d

in_adj = [set() for _ in range(n)]
for u in range(n):
    for v in out_adj[u]: in_adj[v].add(u)

for i in range(n):
    assert in_adj[i], f"{names[i]} is a source!"

def all_out_kernels(sub):
    sub = list(sub); sub_set = set(sub); ks = []
    def bt(idx, cur, dom):
        if len(dom) == len(sub_set): ks.append(set(cur)); return
        if idx == len(sub): return
        v = sub[idx]
        if all(v not in out_adj[u] and u not in out_adj[v] for u in cur):
            bt(idx+1, cur+[v], dom | {v} | (out_adj[v] & sub_set))
        bt(idx+1, cur, dom)
    bt(0, [], set())
    return ks

U = {0, 1, 2, 3, 10}
T = {4, 5, 6, 7, 8, 9}
def fmt(s): return sorted(names[i] for i in s)

# Check CIC
for u in U:
    assert in_adj[u] & T, f"{names[u]} fails CIC!"

def dfs(U, T, M, step, trace):
    if step > 7: return False
    X = {v for v in T if not (in_adj[v] & U)}
    srcX = {v for v in X if not (in_adj[v] & X)}
    ks = all_out_kernels(T)
    for K2 in ks:
        P = K2 & srcX
        if not P: continue
        if P & M:
            print("RETURN FOUND!!!")
            for row in trace: print(" ", row)
            print(f"  STEP {step}: U={fmt(U)}, T={fmt(T)}, X={fmt(X)}, srcX={fmt(srcX)}, K2={fmt(K2)}, P={fmt(P)}, M={fmt(M)}")
            return True
        Up = U | P; Tp = T - P
        S = {u for u in Up if not (in_adj[u] & Tp)}
        if dfs(Up - S, Tp | S, M | S, step+1, trace + [f"step {step}: U={fmt(U)} T={fmt(T)} X={fmt(X)} srcX={fmt(srcX)} K2={fmt(K2)} P={fmt(P)} S={fmt(S)}"]):
            return True
    return False

res = dfs(U, T, set(), 0, [])
print("Any return?", res)
if not res:
    # Print step 0, 1, 2 manually to see what blocked it!
    for step in range(4):
        X = {v for v in T if not (in_adj[v] & U)}
        srcX = {v for v in X if not (in_adj[v] & X)}
        ks = all_out_kernels(T)
        print(f"Step {step}: U={fmt(U)} T={fmt(T)} X={fmt(X)} srcX={fmt(srcX)} ks={[fmt(k) for k in ks]}")
        chosen = None
        for K2 in ks:
            if K2 & srcX:
                chosen = K2; break
        if not chosen: break
        P = chosen & srcX
        Up = U | P; Tp = T - P
        S = {u for u in Up if not (in_adj[u] & Tp)}
        print(f"  -> chose K2={fmt(chosen)}, P={fmt(P)}, S={fmt(S)}")
        U = Up - S; T = Tp | S
