from itertools import product

def check_digraph(name, n, arcs):
    out = [0]*n
    adj = [0]*n
    for u, v in arcs:
        out[u] |= (1<<v)
        adj[u] |= (1<<v)
        adj[v] |= (1<<u)
    all_mask = (1<<n)-1
    def N1(S):
        r = S
        for u in range(n):
            if (S>>u)&1: r |= out[u]
        return r
    def is_bip(M):
        vs = [u for u in range(n) if (M>>u)&1]
        col = {}
        for s in vs:
            if s in col: continue
            col[s] = 0
            q = [s]
            while q:
                u = q.pop()
                for v in vs:
                    if (adj[u]>>v)&1:
                        if v not in col:
                            col[v] = 1 - col[u]
                            q.append(v)
                        elif col[v] == col[u]:
                            return False
        return True
    def has_c3(M):
        vs = [u for u in range(n) if (M>>u)&1]
        for a in vs:
            for b in vs:
                if (out[a]>>b)&1:
                    for c in vs:
                        if (out[b]>>c)&1 and (out[c]>>a)&1:
                            return True
        return False
    def has_out_kernel(M):
        vs = [u for u in range(n) if (M>>u)&1]
        m = len(vs)
        for mask in range(1<<m):
            S = 0
            for i in range(m):
                if (mask>>i)&1: S |= (1<<vs[i])
            # independent?
            ind = True
            for i in range(m):
                if (mask>>i)&1 and (adj[vs[i]] & S):
                    ind = False; break
            if not ind: continue
            if (N1(S) & M) == M:
                return True
        return False
    def is_out_kp(M):
        if is_bip(M): return True
        if has_c3(M): return False
        vs = [u for u in range(n) if (M>>u)&1]
        m = len(vs)
        for mask in range(1, 1<<m):
            sub = 0
            for i in range(m):
                if (mask>>i)&1: sub |= (1<<vs[i])
            if bin(sub).count('1') >= 3 and not is_bip(sub):
                if not has_out_kernel(sub): return False
        return True

    # Enumerate ALL QKs (for n <= 13, check all independent sets!)
    all_qks = []
    max_qks = []
    def rec(idx, S):
        if idx == n:
            if S and N1(N1(S)) == all_mask:
                all_qks.append(S)
                # check maximal
                is_max = True
                for u in range(n):
                    if not ((S>>u)&1) and (adj[u] & S) == 0:
                        is_max = False; break
                if is_max: max_qks.append(S)
            return
        rec(idx+1, S)
        if (adj[idx] & S) == 0:
            rec(idx+1, S | (1<<idx))
    rec(0, 0)

    bip = sum(1 for S in all_qks if is_bip(all_mask & ~N1(S)))
    outkp = sum(1 for S in all_qks if is_out_kp(all_mask & ~N1(S)))
    outk = sum(1 for S in all_qks if has_out_kernel(all_mask & ~N1(S)))
    n1s = [N1(S) for S in max_qks]
    ps = any((n1s[i] | n1s[j]) == all_mask for i in range(len(n1s)) for j in range(i, len(n1s)))
    return len(all_qks), len(max_qks), bip, outkp, outk, ps

print("=== Circulant orientations of complement(C_9) (n=9, chi=5, alpha=2) ===")
for bits in product([0, 1], repeat=3):
    D = set()
    for idx, d in enumerate([2, 3, 4]):
        D.add(d if bits[idx] else 9 - d)
    arcs = [(u, (u + d) % 9) for u in range(9) for d in D]
    res = check_digraph(f"C9c_{D}", 9, arcs)
    if res[2] == 0 or res[3] == 0:
        print(f"  HIT! D={sorted(D)}: all_qk={res[0]} max_qk={res[1]} bip={res[2]} outkp={res[3]} outk={res[4]} ps={res[5]}")
    else:
        print(f"  ok   D={sorted(D)}: all_qk={res[0]} max_qk={res[1]} bip={res[2]} outkp={res[3]} outk={res[4]} ps={res[5]}")

print("\n=== Circulant orientations of complement(C_11) (n=11, chi=6, alpha=2) ===")
for bits in product([0, 1], repeat=4):
    D = set()
    for idx, d in enumerate([2, 3, 4, 5]):
        D.add(d if bits[idx] else 11 - d)
    arcs = [(u, (u + d) % 11) for u in range(11) for d in D]
    res = check_digraph(f"C11c_{D}", 11, arcs)
    if res[2] == 0 or res[3] == 0:
        print(f"  HIT! D={sorted(D)}: all_qk={res[0]} max_qk={res[1]} bip={res[2]} outkp={res[3]} outk={res[4]} ps={res[5]}")
    else:
        print(f"  ok   D={sorted(D)}: all_qk={res[0]} max_qk={res[1]} bip={res[2]} outkp={res[3]} outk={res[4]} ps={res[5]}")

print("\n=== Check G13 exact chi & all QKs ===")
arcs13 = [(0,1),(0,3),(0,8),(0,9),(0,10),(0,11),(1,4),(1,6),(1,10),(2,0),(2,4),(2,5),(2,6),(3,1),(3,2),(3,6),(3,7),(3,8),(3,12),(4,0),(4,3),(4,5),(4,6),(4,7),(4,11),(4,12),(5,0),(5,3),(6,8),(7,0),(7,5),(7,6),(7,9),(7,10),(7,11),(8,1),(8,4),(8,5),(8,7),(8,9),(8,10),(9,1),(9,2),(9,4),(9,6),(9,11),(10,3),(10,5),(10,12),(11,1),(11,2),(11,3),(11,6),(11,8),(11,10),(11,12),(12,1),(12,7),(12,8),(12,9)]
adj13 = [0]*13
for u, v in arcs13:
    adj13[u] |= (1<<v); adj13[v] |= (1<<u)
def can_col(k):
    c = [-1]*13
    order = sorted(range(13), key=lambda u: -bin(adj13[u]).count('1'))
    def rec(i):
        if i == 13: return True
        u = order[i]
        used = 0
        for v in range(13):
            if ((adj13[u]>>v)&1) and c[v] != -1: used |= (1<<c[v])
        for col in range(k):
            if not ((used>>col)&1):
                c[u] = col
                if rec(i+1): return True
                c[u] = -1
        return False
    return rec(0)
chi13 = next(k for k in range(1, 14) if can_col(k))
res13 = check_digraph("G13", 13, arcs13)
print(f"G13: exact chi={chi13}, all_qk={res13[0]}, max_qk={res13[1]}, bip={res13[2]}, outkp={res13[3]}, outk={res13[4]}, ps={res13[5]}")
