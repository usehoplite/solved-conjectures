import itertools
import random

def build_g_guard(k, m, L):
    verts, idx = [], {}
    for c in range(k):
        for j in range(m):
            idx[(0, c, j)] = len(verts); verts.append(("H", c, j))
    for c in range(k):
        for j in range(m):
            idx[(1, c, j)] = len(verts); verts.append(("G", c, j))
    for c in range(k):
        for j in range(m):
            for r in range(L):
                idx[(2, c, j, r)] = len(verts); verts.append(("L", c, j, r))
    n = len(verts)
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, v):
        out[u].add(v); inn[v].add(u)
    for c in range(k):
        cp1, cm1 = (c + 1) % k, (c - 1) % k
        for j in range(m):
            h, g = idx[(0, c, j)], idx[(1, c, j)]
            for j2 in range(m): add(h, idx[(0, cp1, j2)])
            for r in range(L):
                lv = idx[(2, c, j, r)]
                add(h, lv)
                for j2 in range(m):
                    if j2 != j: add(lv, idx[(0, c, j2)])
                add(lv, g)
            for j2 in range(m): add(g, idx[(0, cp1, j2)])
            add(g, idx[(1, cm1, j)])
    return n, verts, idx, out, inn

def check_thm2A(n, out, inn):
    if n % 2 == 1: return 0
    hits = 0
    for s in range(n):
        if any(len(inn[u]) == 1 for u in out[s]): continue
        n2m = set()
        for w in inn[s]: n2m |= inn[w]
        if out[s] <= n2m: hits += 1
    return hits

def check_2seed(n, out, inn):
    e = 1 if n % 2 == 0 else 0
    min_margin = 10**9
    fails = 0
    for a in range(n):
        for b in range(a + 1, n):
            if b in out[a] or a in out[b]: continue
            A = {a, b}
            NA = out[a] | out[b]
            H0 = set(range(n)) - A - NA
            SA = {u for u in H0 if not (inn[u] & H0)}
            rem = set(H0)
            Q0, P0 = set(), set()
            while True:
                srcs = [u for u in rem if not (inn[u] & rem) and (out[u] & rem)]
                if not srcs: break
                q = srcs[0]
                Q0.add(q)
                nout = out[q] & rem
                P0 |= nout
                rem -= ({q} | nout)
            S_final = {u for u in rem if not (inn[u] & rem)}
            S_iso = S_final & SA
            I_cov = S_final - SA
            dPQ = len(P0) - len(Q0)
            sigma = len(NA) + len(S_iso) + dPQ + len(I_cov)
            if sigma < 2 - e: continue
            best_m = -10**9
            for B in [{a}, {b}, {a, b}]:
                NB = set()
                for x in B: NB |= out[x]
                hit = sum(1 for s in S_iso if inn[s] & NB)
                miss = len(S_iso) - hit
                mval = (hit - miss) - (len(NA) + 2*len(B) - 2 + 1 + dPQ + len(I_cov) + e)
                if mval > best_m: best_m = mval
            if best_m < min_margin: min_margin = best_m
            if best_m < 0: fails += 1
    return min_margin, fails

print("=== Part 1: G_guard_cycle(k, m, L) Universal Exclusion Profile ===")
for (k, m, L) in [(3,3,7), (3,4,5), (3,4,6), (3,5,4), (3,5,5)]:
    n, verts, idx, out, inn = build_g_guard(k, m, L)
    t2a = check_thm2A(n, out, inn)
    m2, f2 = check_2seed(n, out, inn)
    print(f"G_guard({k},{m},{L}) n={n} (e={1 if n%2==0 else 0}) D+={m+L} D-={2*m+(m-1)*L}: Thm2A_hits={t2a}, 2Seed min_margin={m2} fails={f2}")

print("\n=== Part 2: Lane 160 G3_ori_sf(m) Reconstruction ===")
def build_G3_clean(m):
    n = 3 * (m + 4)
    A = [set() for _ in range(3)]
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, v):
        if v not in out[u]:
            assert u != v and u not in out[v]
            out[u].add(v); inn[v].add(u)
    def B(i): return 4 * (i % 3)
    def C(i): return 4 * (i % 3) + 1
    def D(i): return 4 * (i % 3) + 2
    def R(i): return 4 * (i % 3) + 3
    def U(i): return list(range(12 + (i % 3) * m, 12 + ((i % 3) + 1) * m))
    for i in range(3):
        A[i] = {B(i), C(i), D(i), R(i)} | set(U(i))
        add(B(i), C(i)); add(B(i), D(i))
        add(C(i), R(i)); add(D(i), R(i))
        for u in U(i): add(R(i), u)
        add(B(i), C(i+1)); add(B(i), D(i+1))
        add(C(i), B(i+1)); add(C(i), C(i+1)); add(C(i), D(i+1)); add(C(i), R(i+1))
        add(D(i), B(i+1)); add(D(i), C(i+1)); add(D(i), D(i+1)); add(D(i), R(i+1))
        add(R(i), B(i+1))
        for u in U(i): add(u, C(i+1))
    return n, A, out, inn

def k3_peel_and_minprune(n, A, out, inn, perm):
    rem = set(range(n))
    Q = set()
    for ci in perm:
        sub = A[ci] & rem
        K = set()
        srem = set(sub)
        while srem:
            srcs = [u for u in srem if not (inn[u] & srem)]
            q = min(srcs)
            K.add(q)
            srem -= ({q} | (out[q] & srem))
        Q |= K
        r1 = set(K)
        for u in K: r1 |= out[u]
        r2 = set(r1)
        for u in r1: r2 |= out[u]
        rem -= r2
    def is_qk(S):
        if any(v in out[u] for u in S for v in S): return False
        r1 = set(S)
        for u in S: r1 |= out[u]
        r2 = set(r1)
        for u in r1: r2 |= out[u]
        return len(r2) == n
    assert is_qk(Q)
    Qp = set(Q)
    changed = True
    while changed:
        changed = False
        for u in sorted(Qp):
            if is_qk(Qp - {u}):
                Qp.remove(u); changed = True; break
    return len(Q), len(Qp)

for m in [3, 4, 10]:
    n, A, out, inn = build_G3_clean(m)
    digons = sum(1 for u in range(n) for v in out[u] if u in out[v]) // 2
    sinks = sum(1 for u in range(n) if len(out[u]) == 0)
    sources = sum(1 for u in range(n) if len(inn[u]) == 0)
    res = [k3_peel_and_minprune(n, A, out, inn, p) for p in itertools.permutations([0,1,2])]
    Q_true = {3, 7, 11}
    r1 = set(Q_true)
    for u in Q_true: r1 |= out[u]
    r2 = set(r1)
    for u in r1: r2 |= out[u]
    true_ok = all(v not in out[u] for u in Q_true for v in Q_true) and len(r2) == n
    print(f"G3_ori_sf({m}): n={n} floor(n/2)={n//2} digons={digons} sinks={sinks} sources={sources} 6-perm={res} trueQK3={true_ok}")
