import random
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

# Part 1: Search for connected sink-free SF digraphs (n=4..10) with f(u) >= d^+(u) for all u!
# Wait: if n is small, let's do hill-climbing to maximize min_u (f(u) - d^+(u)) on sink-free SF digraphs!
rng = random.Random(2026)

def score_f_minus_d(n, adj):
    radj = in_adj(n, adj)
    if not all(len(radj[u]) > 0 and len(adj[u]) > 0 for u in range(n)):
        return -999
    vals = []
    for u in range(n):
        _, _, _, f = compute_ASU(n, adj, radj, u)
        vals.append(f - len(adj[u]))
    return min(vals)

print("=== Part 1: Hill-climbing max min_u (f(u) - d^+(u)) on sink-free SF digraphs ===")
for n in range(4, 13):
    best = -999
    best_adj = None
    for restart in range(60):
        adj = [set() for _ in range(n)]
        # Start with random functional digraph (d^+ = 1) or cycle
        for i in range(n):
            adj[i].add((i + 1) % n)
        for _ in range(rng.randint(0, n)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v:
                adj[u].add(v)
        cur = score_f_minus_d(n, adj)
        for step in range(80):
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v: continue
            if v in adj[u]:
                adj[u].remove(v)
                sc = score_f_minus_d(n, adj)
                if sc >= cur:
                    cur = sc
                else:
                    adj[u].add(v)
            else:
                adj[u].add(v)
                sc = score_f_minus_d(n, adj)
                if sc >= cur:
                    cur = sc
                else:
                    adj[u].remove(v)
        if cur > best:
            best = cur
            best_adj = [set(a) for a in adj]
    # check if best_adj is connected
    print(f"  n={n}: max min_u(f(u)-d^+(u)) = {best}", "" if best < 0 else f"adj={[sorted(a) for a in best_adj]}")

# Part 2: Build a sink-containing SF digraph where:
# - f(u) >= d^+(u) + e for EVERY non-sink u!
# - v = 0 is a global non-sink minimizer of f, with non-sink s1 in S_0
# - BOTH delete_Snew AND keep_Snew AND selective_Snew fail (2|Q|-n > 0 for Lift 1 & Lift 2)!
print("\n=== Part 2: Testing M_p + sinks (all non-sinks satisfy f(u) >= d^+(u) + e) ===")
def build_Mp_with_sinks(p):
    # Core M_p:
    # 0 -> 1
    # 1 -> 2_j -> 3 (j=0..p-1)
    # 3 -> 4_j (j=0..p-1)
    # 1 -> w_j, 4_j -> w_j (j=0..p-1)  -- w_j are SINKS! (no arc w_j -> 0 needed!)
    # R = {r0, r1, r2}: r0 -> r1 -> r2 -> r0, with r0,r1,r2 -> 0, r0 -> 3, r1 -> 1!
    # Let's check non-sinks: {0, 1, 2_0..2_{p-1}, 3, 4_0..4_{p-1}, r0, r1, r2}.
    # Wait: if w_j are sinks, then:
    #   v = 0: A_0 = {0, 1}, S_0 = {2_0..2_{p-1}}, U_0 = empty (since r0 -> 3!), so f(0) = p, d^+(0)=1!
    #   s1 = 2_0: A_{2_0} = {2_0, 3}, S_{2_0} = {4_0..4_{p-1}}, U_{2_0} = empty (since 1 -> w_j!), so f(2_0) = p, d^+(2_0)=1!
    #   WAIT: what about non-sinks 1, 3, 4_j, r0, r1, r2?
    #   We can pad any non-sink u with f(u) < p by attaching sinks!
    #   Wait: if we attach k sinks z with N^-(z) = {y} for a private out-neighbor y of u?
    #   Even simpler: just check what f(u) currently is on M_p with w_j sinks!
    n = 3 * p + 6
    adj = [set() for _ in range(n)]
    adj[0].add(1)
    for j in range(p):
        adj[1].add(2 + j)
        adj[2 + j].add(p + 2)
        adj[p + 2].add(p + 3 + j)
        w = 2 * p + 3 + j
        adj[1].add(w)
        adj[p + 3 + j].add(w)
        # w is a sink!
    r0, r1, r2 = 3 * p + 3, 3 * p + 4, 3 * p + 5
    adj[r0].add(r1); adj[r1].add(r2); adj[r2].add(r0)
    for r in (r0, r1, r2):
        adj[r].add(0)
    adj[r0].add(p + 2) # r0 -> 3
    adj[r1].add(1)     # r1 -> 1
    return n, adj

for p in [3, 4, 5]:
    n, adj = build_Mp_with_sinks(p)
    radj = in_adj(n, adj)
    non_sinks = [u for u in range(n) if len(adj[u]) > 0]
    fvals = {u: compute_ASU(n, adj, radj, u)[3] for u in non_sinks}
    print(f"p={p} (n={n}): f(0)={fvals[0]}, f(2_0)={fvals[2]}, min non-sink f={min(fvals.values())}")
    # Now evaluate delete_Snew, keep_Snew, selective_Snew at (0, 2_0)
    Av, Sv, Uv, fv = compute_ASU(n, adj, radj, 0)
    As1, Ss1, Us1, fs1 = compute_ASU(n, adj, radj, 2)
    S_both = Sv & Ss1
    S_only = Sv - {2} - S_both
    S_new = Ss1 - (Av | Sv)
    C = Sv
    B_keep = Av | As1 | C | set().union(*(adj[u] for u in C))
    B_del = B_keep | S_new
    for name, B in [("delete_Snew", B_del), ("keep_Snew", B_keep)]:
        I, J, W, R = nif_peel(n, adj, B)
        # R is the 3-cycle {r0, r1, r2}, QR = {r0}
        QR = {3 * p + 3}
        Q_base = C | I | QR
        cov = two_covered(n, adj, Q_base)
        W_bad = {w for w in W if w not in cov}
        Q = Q_base | W_bad
        ok = is_indep_qk(n, adj, Q)
        print(f"  {name}: |Q|={len(Q)}, 2|Q|-n={2*len(Q)-n}, ok={ok}, |I|={len(I)}, |W_bad|={len(W_bad)}, R={sorted(R)}")
