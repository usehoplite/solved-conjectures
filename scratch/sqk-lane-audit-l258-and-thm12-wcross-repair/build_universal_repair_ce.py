from itertools import combinations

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

# Let's try a MUCH cleaner construction!
# In M_p (n = 3p + 6), why did we need p = 5?
# Because R = {r0, r1, r2} (3-cycle) had 2|Q_R| - |R| = 2(1) - 3 = -1!
# If instead R is a 2-cycle (digon r0 <-> r1) or C_4 (r0 -> r1 -> r2 -> r3 -> r0, oriented!),
# then |Q_R| = 2 and |R| = 4, so 2|Q_R| - |R| = 0! (ZERO slack!)
# Let's check what p is needed when R = C_4 (oriented, 4 vertices, 2|Q_R| = |R|)!
# Vertices of M_p(C_4):
#   0: v
#   1: y (0 -> 1)
#   S_0 = {2_0..2_{p-1}} (1 -> 2_j -> 3)
#   3: u (out-neighbor of all 2_j)
#   S_new = {4_0..4_{p-1}} (3 -> 4_j)
#   W_cross = {w_0..w_{p-1}} (1 -> w_j, 4_j -> w_j, w_j -> 0)  <-- SINK-FREE!!
#   R = {r0, r1, r2, r3}: r0 -> r1 -> r2 -> r3 -> r0, ALL r_i -> 0, r0 -> 3, r1 -> 1
#   PLUS 4_j -> 1 (so f(4_j) = p!)
# Wait: if w_j -> 0, then S_{w_j} = empty because r1 -> 1!
# What is n? n = 2 + p + 1 + p + p + 4 = 3p + 7!
# What is |Q| in BOTH delete_Snew and keep_Snew?
#   |C| = p (S_0)
#   |I| (keep_Snew) = p (S_new), OR |W_bad| (delete_Snew) = p (W_cross)
#   |Q_R| = 2 (e.g. {r0, r2}, which is a VALID small QK of C_4 with 2|Q_R|=4=|R|!)
#   Total |Q| = 2p + 2!
#   2|Q| - n = (4p + 4) - (3p + 7) = p - 3!
#   For p = 4: n = 19, |Q| = 10, 2|Q| - n = +1!!
#
# NOW CHECK f(u) FOR EVERY u IN M_p(C_4)!!
# Wait: to make EVERY vertex u have f(u) >= p, we can simply give every vertex u
# with f(u) < p an arc to 1 (Wait: if u -> 1, then S_u contains S_0 = {2_0..2_{p-1}} of size p!!).
# HOLD EVERYTHING!! STOP!! READ THAT AGAIN!!
# If a vertex u (not in S_0) has an arc u -> 1, then 1 in A_u, so EVERY 2_j in S_0 has
# N^-(2_j) = {1} subset A_u!!
# As long as u is NOT adjacent to 2_j (u -/-> 2_j), ALL p vertices of S_0 lie in S_u!!
# AND since r0 -> 3, 3 is NOT in U_u (unless r0 in A_u or S_u)!
# LET'S TEST THIS RIGHT NOW!!

def build_clean_ce(p, use_digon=False):
    # Indices:
    # 0: v
    # 1: y
    # 2 .. p+1: S_0 = 2_0 .. 2_{p-1}
    # p+2: 3
    # p+3 .. 2p+2: S_new = 4_0 .. 4_{p-1}
    # 2p+3 .. 3p+2: W_cross = w_0 .. w_{p-1}
    # 3p+3 .. 3p+6: R = r0, r1, r2, r3 (C_4)
    n = 3 * p + 7
    adj = [set() for _ in range(n)]
    adj[0].add(1)
    for j in range(p):
        adj[1].add(2 + j)
        adj[2 + j].add(p + 2)
        adj[p + 2].add(p + 3 + j)
        w = 2 * p + 3 + j
        adj[1].add(w)
        adj[p + 3 + j].add(w)
        adj[w].add(0)
        adj[w].add(1)        # w_j -> 1 so S_{w_j} contains S_0!
        adj[p + 3 + j].add(1) # 4_j -> 1 so S_{4_j} contains S_0!
    r0, r1, r2, r3 = 3 * p + 3, 3 * p + 4, 3 * p + 5, 3 * p + 6
    adj[r0].add(r1); adj[r1].add(r2); adj[r2].add(r3); adj[r3].add(r0)
    for r in (r0, r1, r2, r3):
        adj[r].add(0)
        adj[r].add(1) # r_i -> 1 so S_{r_i} contains S_0!
    adj[r0].add(p + 2) # r0 -> 3 so 3 not in U_0 and not in S_1
    # What about u = 3? Add 3 -> 1 so S_3 contains S_0! (Wait: does 3 -> 1 break S_{2_0}? No, 1 not in S_{2_0}!)
    adj[p + 2].add(1)
    # What about u = 1? 1 ALREADY has 2_j in A_1, so S_1 can't use S_0.
    # Wait: if 1 -> 3 (Wait: if 1 -> 3, then 3 in A_1, so ALL 4_j are in S_1!! Size p!!)
    # CHECK: does 1 -> 3 break S_0? If 1 -> 3, then 3 is in A_0? NO, 0 -> 1 -> 3, so 3 is at dist 2 from 0,
    # and N^-(3) = {1, 2_0..2_{p-1}, r0}, which is NOT subset A_0 because r0 -> 3!
    # Does 1 -> 3 break S_{2_0}? N^-(4_j) = {3} subset A_{2_0}, unchanged!
    adj[1].add(p + 2) # 1 -> 3!
    return n, adj

for p in [4, 5]:
    n, adj = build_clean_ce(p)
    radj = in_adj(n, adj)
    print(f"\n=== Clean Sink-Free Candidate p={p} (n={n}) ===")
    sf = all(len(radj[u]) > 0 for u in range(n))
    sinkfree = all(len(adj[u]) > 0 for u in range(n))
    ori = all(u not in adj[v] for u in range(n) for v in adj[u])
    print(f"SF={sf}, sink_free={sinkfree}, oriented={ori}")
    fvals = {}
    for u in range(n):
        A, S, U, f = compute_ASU(n, adj, radj, u)
        fvals[u] = f
    min_f = min(fvals.values())
    print(f"min_f={min_f}, f(0)={fvals[0]}, f(1)={fvals[1]}, f(2_0)={fvals[2]}, f(3)={fvals[p+2]}, f(4_0)={fvals[p+3]}, f(w_0)={fvals[2*p+3]}, f(R)={[fvals[3*p+3+i] for i in range(4)]}")
    below = [(u, fvals[u]) for u in range(n) if fvals[u] < fvals[0]]
    print(f"vertices with f < f(0): {below}")
    # Check delete_Snew and keep_Snew at (0, 2_0)
    Av, Sv, Uv, fv = compute_ASU(n, adj, radj, 0)
    As1, Ss1, Us1, fs1 = compute_ASU(n, adj, radj, 2)
    S_both = Sv & Ss1
    S_new = Ss1 - (Av | Sv)
    print(f"S_0={sorted(Sv)}, U_0={sorted(Uv)}, S_both={sorted(S_both)}, S_new={sorted(S_new)}, U_s1={sorted(Us1)}")
    C = Sv
    B_keep = Av | As1 | C | set().union(*(adj[u] for u in C))
    B_del = B_keep | S_new
    for name, B in [("delete_Snew", B_del), ("keep_Snew", B_keep)]:
        I, J, W, R = nif_peel(n, adj, B)
        QR = {3 * p + 3, 3 * p + 5} # {r0, r2} is a small QK of C_4
        Q_base = C | I | QR
        cov = two_covered(n, adj, Q_base)
        W_bad = {w for w in W if w not in cov}
        Q = Q_base | W_bad
        ok = is_indep_qk(n, adj, Q)
        print(f"  {name}: |Q|={len(Q)}, 2|Q|-n={2*len(Q)-n}, ok={ok}, |I|={len(I)}, |W_bad|={len(W_bad)}, R={sorted(R)}")
