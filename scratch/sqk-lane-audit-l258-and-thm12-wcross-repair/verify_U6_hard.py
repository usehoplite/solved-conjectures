def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj

def compute_ASU(n, adj, radj, u):
    A = {u} | adj[u]
    S = {x for x in range(n) if x not in A and radj[x].issubset(A)}
    U = {x for x in range(n) if x not in (A | S) and radj[x].issubset(A | S)}
    return A, S, U, len(S) - len(U)

def is_indep_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        if adj[u] & Q:
            return False
    cov1 = set(Q)
    for u in Q:
        cov1 |= adj[u]
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= adj[u]
    return len(cov2) == n

def two_covered(n, adj, S):
    c1 = set(S)
    for u in S:
        c1 |= adj[u]
    c2 = set(c1)
    for u in c1:
        c2 |= adj[u]
    return c2

def nif_peel(n, adj, B):
    rem = set(range(n)) - set(B)
    I, J, W = set(), set(), set()
    while True:
        in_deg = {u: 0 for u in rem}
        for u in rem:
            for v in adj[u]:
                if v in rem:
                    in_deg[v] += 1
        srcs = [u for u in rem if in_deg[u] == 0]
        if not srcs:
            break
        non_iso = [u for u in srcs if any(v in rem for v in adj[u])]
        if non_iso:
            w = min(non_iso)
            I.add(w)
            out_w = {v for v in adj[w] if v in rem}
            J |= out_w
            rem -= ({w} | out_w)
        else:
            for w in srcs:
                W.add(w)
                rem.remove(w)
            break
    return I, J, W, rem

def build_U_hard(p, extra_snew=2):
    # 0: v
    # 1: y
    # 2 .. p+1: S_0 = 2_0 .. 2_{p-1}
    # p+2: 3
    # p+3 .. 2p+2+extra_snew: S_new = 4_0 .. 4_{p-1+extra_snew} (size p + extra_snew)
    # next p: W_cross = w_0 .. w_{p-1}
    # last 4: R = r0, r1, r2, r3 (C_4, NO in-arcs from outside R!)
    snew_start = p + 3
    snew_size = p + extra_snew
    w_start = snew_start + snew_size
    r_start = w_start + p
    n = r_start + 4
    adj = [set() for _ in range(n)]
    adj[0].add(1)
    for j in range(p):
        adj[1].add(2 + j)
        adj[2 + j].add(p + 2)
        w = w_start + j
        adj[1].add(w)
        adj[snew_start + j].add(w)
        adj[w].add(0)
        adj[w].add(p + 2)
    for j in range(snew_size):
        adj[p + 2].add(snew_start + j)
        adj[snew_start + j].add(1)
    r0, r1, r2, r3 = r_start, r_start + 1, r_start + 2, r_start + 3
    adj[r0].add(r1); adj[r1].add(r2); adj[r2].add(r3); adj[r3].add(r0)
    for r in (r0, r1, r2, r3):
        adj[r].add(0)
        adj[r].add(p + 2)
    adj[1].add(p + 2)
    adj[p + 2].add(1)
    return n, adj, (snew_start, snew_size, w_start, r_start)

n, adj, meta = build_U_hard(6, extra_snew=2)
snew_start, snew_size, w_start, r_start = meta
radj = in_adj(n, adj)
print(f"=== U_6^hard (n={n}) ===")
print(f"SF={all(len(radj[u])>0 for u in range(n))}, sink_free={all(len(adj[u])>0 for u in range(n))}")
fvals = [compute_ASU(n, adj, radj, u)[3] for u in range(n)]
min_f = min(fvals)
print(f"min_f={min_f}, f(0)={fvals[0]}, f(2_0)={fvals[2]}, IS 0 A GLOBAL MINIMIZER? {fvals[0] == min_f}")
print(f"f(1)={fvals[1]}, f(3)={fvals[8]}, f(4_0)={fvals[snew_start]}, f(w_0)={fvals[w_start]}, f(R)={[fvals[r_start+i] for i in range(4)]}")

# Verify lifts
Av, Sv, Uv, fv = compute_ASU(n, adj, radj, 0)
As1, Ss1, Us1, fs1 = compute_ASU(n, adj, radj, 2)
S_both = Sv & Ss1
S_new = Ss1 - (Av | Sv)
print(f"|S_0|={len(Sv)}, |U_0|={len(Uv)}, |S_both|={len(S_both)}, |S_new|={len(S_new)}, |U_s1|={len(Us1)}")
C = Sv
B_keep = Av | As1 | C | set().union(*(adj[u] for u in C))
B_del = B_keep | S_new
for name, B in [("delete_Snew", B_del), ("keep_Snew", B_keep)]:
    I, J, W, R = nif_peel(n, adj, B)
    QR = {r_start, r_start + 2}
    Q_base = C | I | QR
    cov = two_covered(n, adj, Q_base)
    W_bad = {w for w in W if w not in cov}
    Q = Q_base | W_bad
    print(f"  {name}: |Q|={len(Q)}, 2|Q|-n={2*len(Q)-n}, ok={is_indep_qk(n,adj,Q)}, |I|={len(I)}, |W_bad|={len(W_bad)}, R={sorted(R)}")

# Exhaustive proof that NO independent QK containing S_0 has size <= 13!
# Since S_0 subset Q, 1 and 3 are forbidden; R has no in-arcs from outside R so Q cap R must 2-cover R
# (every QK of C_4 has size >= 2, and every r in R has r -> 0, so 0 is forbidden!).
# Let's verify computationally over ALL valid QKs containing S_0!
forb = set(Sv) | {1, 8, 0} # 1 -> S_0, S_0 -> 3 (8), R -> 0
# Double-check that R has ZERO in-arcs from outside R:
Rset = set(range(r_start, r_start + 4))
in_R = set().union(*(radj[r] for r in Rset)) - Rset
print(f"In-neighbors of R from outside R: {in_R} (must be empty -> Q cap R must be a QK of R, size >= 2, and R -> 0 forbids 0!)")
# Check for each j=0..5, who can 2-cover w_j when 0, 1, 3 are NOT in Q?
for j in range(6):
    w = w_start + j
    # vertices u outside {0, 1, 8} that can reach w in <= 2 steps
    cov_w = {w} | radj[w]
    for x in list(radj[w]):
        cov_w |= radj[x]
    cov_w -= {0, 1, 8}
    print(f"  w_{j} ({w}) can be 2-covered (avoiding 0,1,3) ONLY by: {sorted(cov_w)}")
