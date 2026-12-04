def exact_hall(n, out, und, w, mask):
    C = mask
    for i in range(n):
        if (mask >> i) & 1:
            C |= out[i]
    U = ((1 << n) - 1) & ~C
    u_list = [i for i in range(n) if (U >> i) & 1]
    best_def = 0
    minA = None
    maxA = None
    for sub in range(1, 1 << len(u_list)):
        A = 0
        for idx, u in enumerate(u_list):
            if (sub >> idx) & 1:
                A |= 1 << u
        nu = 0
        for u in u_list:
            if (A >> u) & 1:
                nu |= und[u]
        d = sum(w[i] for i in range(n) if (A >> i) & 1) - sum(w[i] for i in range(n) if ((nu & C) >> i) & 1)
        if d > best_def:
            best_def = d
            minA = A
            maxA = A
        elif d == best_def and d > 0:
            minA &= A
            maxA |= A
    cov = sum(w[i] for i in range(n) if (C >> i) & 1)
    return cov, best_def, minA or 0, maxA or 0

def det_lane56_peel(n, out, und, w, A, max_diff=False):
    rem = A
    I = 0
    while rem:
        best_v = -1
        best_val = -10**18 if max_diff else 10**18
        for v in range(n):
            if not ((rem >> v) & 1):
                continue
            w_out = sum(w[u] for u in range(n) if (((out[v] | (1 << v)) & rem) >> u) & 1)
            w_in = sum(w[u] for u in range(n) if (((und[v] & ~out[v]) & rem) >> u) & 1)
            # Note: out_A - in_A = m(N^+_A[v]) - m(N^-_A[v])
            w_in_closed = sum(w[u] for u in range(n) if ((((und[v] & ~out[v]) | (1 << v)) & rem) >> u) & 1)
            diff = w_out - w_in_closed
            if diff >= 0:
                if (max_diff and diff > best_val) or (not max_diff and diff < best_val):
                    best_val = diff
                    best_v = v
        if best_v == -1:
            break
        I |= 1 << best_v
        rem &= ~(und[best_v] | (1 << best_v))
    return I

# 1. Verify H_{11,cyc}
n = 11
w = [23, 30, 9, 15, 56, 5, 61, 30, 29, 23, 1]
arcs = [(0,6),(0,7),(0,9),(1,2),(1,4),(1,5),(1,7),(1,9),(2,5),(2,10),(3,0),(3,5),(3,6),(3,8),(4,2),(4,3),(4,8),(4,9),(5,0),(5,6),(5,10),(6,1),(6,7),(6,9),(6,10),(7,2),(7,4),(7,5),(7,8),(8,0),(8,6),(8,9),(9,3),(9,10),(10,0),(10,1),(10,4),(10,7)]
out = [0]*n; und = [0]*n
for u, v in arcs:
    out[u] |= 1<<v; und[u] |= 1<<v; und[v] |= 1<<u
digons = sum(1 for u,v in arcs if (out[v]>>u)&1)
alpha3 = any(not ((und[i]>>j)&1 or (und[i]>>k)&1 or (und[j]>>k)&1) for i in range(n) for j in range(i+1,n) for k in range(j+1,n))
wV = sum(w)
print(f"H11_cyc: n={n}, |A|={len(arcs)}, digons={digons}, alpha<=2={not alpha3}, wV={wV}")
for mask in [8, 16, 1024, 12]:
    verts = [i for i in range(n) if (mask>>i)&1]
    cov, best_def, minA, maxA = exact_hall(n, out, und, w, mask)
    minA_v = [i for i in range(n) if (minA>>i)&1]
    maxA_v = [i for i in range(n) if (maxA>>i)&1]
    IA = det_lane56_peel(n, out, und, w, minA, max_diff=False)
    nu = IA
    for i in range(n):
        if (IA>>i)&1: nu |= und[i]
    nxt = IA | (mask & ~nu)
    print(f"  S={verts}: cov={cov}/{wV} (half={cov*2>=wV}), def={best_def}, minA={minA_v}, maxA={maxA_v}, IA={[i for i in range(n) if (IA>>i)&1]}, next={[i for i in range(n) if (nxt>>i)&1]}")

# Check if any WH-IS exists in H11_cyc
wh_is_list = []
for i in range(n):
    if exact_hall(n, out, und, w, 1<<i)[1] == 0:
        wh_is_list.append([i])
    for j in range(i+1, n):
        if not ((und[i]>>j)&1) and exact_hall(n, out, und, w, (1<<i)|(1<<j))[1] == 0:
            wh_is_list.append([i,j])
print(f"  H11_cyc WH-IS count: {len(wh_is_list)}, sample: {wh_is_list[:5]}")

# 2. Verify H_{7,bestQK}
n2 = 7
w2 = [21, 26, 84, 94, 49, 31, 1]
arcs2 = [(0,1),(0,6),(1,6),(2,4),(3,2),(4,3),(4,5),(5,0),(5,1),(5,2),(5,3),(6,2),(6,3),(6,4),(6,5)]
out2 = [0]*n2; und2 = [0]*n2
for u, v in arcs2:
    out2[u] |= 1<<v; und2[u] |= 1<<v; und2[v] |= 1<<u
wV2 = sum(w2)
print(f"\nH7_bestQK: n={n2}, |A|={len(arcs2)}, wV={wV2}, w(D1)={sum(w2[:5])}, w(D2)={sum(w2[5:])}")
for mask in [1<<6, 1<<5, (1<<0)|(1<<2), (1<<0)|(1<<3), (1<<0)|(1<<4)]:
    verts = [i for i in range(n2) if (mask>>i)&1]
    C = mask
    for i in verts: C |= out2[i]
    C2 = C
    for i in range(n2):
        if ((C & ~mask)>>i)&1: C2 |= out2[i]
    cov, best_def, minA, maxA = exact_hall(n2, out2, und2, w2, mask)
    print(f"  Q={verts}: is_qk={C2==127}, cov={cov}/{wV2}, def={best_def}, minA={[i for i in range(n2) if (minA>>i)&1]}")
