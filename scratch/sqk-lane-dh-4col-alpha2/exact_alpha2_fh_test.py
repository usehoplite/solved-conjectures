import random
from fractions import Fraction

def Nplus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return frozenset(res)

def Npp_closed(adj, S):
    return Nplus_closed(adj, Nplus_closed(adj, S))

def all_qks_alpha2(n, adj):
    full = frozenset(range(n))
    qks = []
    for u in range(n):
        if Npp_closed(adj, {u}) == full:
            qks.append(frozenset({u}))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                if Npp_closed(adj, {u, v}) == full:
                    qks.append(frozenset({u, v}))
    return qks

def get_blockers(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    return {x: in_adj[x] - Npp_closed(adj, {x}) for x in range(n)}

# Exact Fraction Simplex solver: maximize c^T x s.t. A x <= b, x >= 0 (with two-phase or big-M / auxiliary)
def simplex_max(A, b, c):
    # Standard two-phase simplex in exact Fraction arithmetic
    m = len(A)
    n = len(c)
    # Build tableau with slack variables s_0..s_{m-1} and auxiliary variable x0 if any b[i] < 0
    # Rows: m constraints + 1 objective row
    # Columns: n vars + m slacks + 1 aux (if needed) + 1 rhs
    need_p1 = any(bi < 0 for bi in b)
    cols = n + m + (1 if need_p1 else 0)
    tab = [[Fraction(0) for _ in range(cols + 1)] for _ in range(m + 1)]
    basis = [n + i for i in range(m)]
    for i in range(m):
        for j in range(n):
            tab[i][j] = Fraction(A[i][j])
        tab[i][n + i] = Fraction(1)
        if need_p1:
            tab[i][n + m] = Fraction(-1)
        tab[i][cols] = Fraction(b[i])

    def pivot(r, col):
        piv = tab[r][col]
        inv = Fraction(1) / piv
        row_r = tab[r]
        for j in range(cols + 1):
            row_r[j] *= inv
        for i in range(m + 1):
            if i != r and tab[i][col] != 0:
                fac = tab[i][col]
                row_i = tab[i]
                for j in range(cols + 1):
                    if row_r[j] != 0:
                        row_i[j] -= fac * row_r[j]
        basis[r] = col

    def run_simplex(max_col):
        while True:
            # Bland's rule: smallest index with negative reduced cost (minimizing -c^T x)
            enter = -1
            for j in range(max_col):
                if tab[m][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(m):
                if tab[i][enter] > 0:
                    ratio = tab[i][cols] / tab[i][enter]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return False # unbounded
            pivot(leave, enter)

    if need_p1:
        # Minimize x0 => maximize -x0 => objective row has +1 at x0
        tab[m][n + m] = Fraction(1)
        # Pivot on most negative b[i]
        leave = min(range(m), key=lambda i: tab[i][cols])
        pivot(leave, n + m)
        run_simplex(cols)
        if tab[m][cols] < 0: # max(-x0) < 0 => infeasible
            return None, None
        # If x0 is still in basis with value 0, pivot it out
        for i in range(m):
            if basis[i] == n + m:
                for j in range(n + m):
                    if tab[i][j] != 0:
                        pivot(i, j)
                        break

    # Phase 2: set objective maximize c^T x => row m is -c^T x
    for j in range(cols + 1):
        tab[m][j] = Fraction(0)
    for j in range(n):
        tab[m][j] = -Fraction(c[j])
    for i in range(m):
        bi = basis[i]
        if tab[m][bi] != 0:
            fac = tab[m][bi]
            for j in range(cols + 1):
                tab[m][j] -= fac * tab[i][j]
    ok = run_simplex(n + m)
    if not ok:
        return None, None
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][cols]
    return tab[m][cols], x

def solve_bipartisan_semicomplete(verts, adj):
    # Find pi in Delta(verts) maximizing t s.t. forall y in verts: sum_{u: y in N^+[u]} pi_u >= t
    # Project each u in supp(pi) to a king of D[verts] dominating N^+[u]
    vlist = sorted(verts)
    k = len(vlist)
    if k == 0:
        return {}
    vset = set(vlist)
    # LP variables: pi_0..pi_{k-1}, t
    # Constraints:
    #   sum pi_i <= 1, -sum pi_i <= -1
    #   for each y: t - sum_{u: y in N^+[u]} pi_u <= 0
    A = []
    b = []
    A.append([1]*k + [0]); b.append(1)
    A.append([-1]*k + [0]); b.append(-1)
    for j, y in enumerate(vlist):
        row = [0]*(k + 1)
        for i, u in enumerate(vlist):
            if u == y or y in adj[u]:
                row[i] = -1
        row[k] = 1
        A.append(row); b.append(0)
    c = [0]*k + [1]
    val, sol = simplex_max(A, b, c)
    assert val is not None and val >= Fraction(1, 2), f"Bipartisan val={val} < 1/2!"
    # Project each u to a king of D[vset] with N^+_{vset}[u] <= N^+_{vset}[king]
    def is_king(u):
        n1 = ({u} | (adj[u] & vset))
        n2 = set(n1)
        for w in n1:
            n2 |= (adj[w] & vset)
        return n2 == vset
    def project_king(u):
        cur = u
        while not is_king(cur):
            n1 = ({cur} | (adj[cur] & vset))
            n2 = set(n1)
            for w in n1:
                n2 |= (adj[w] & vset)
            missed = vset - n2
            nxt = min(missed) # nxt -> all of N^+[cur] in semicomplete D[vset]
            cur = nxt
        return cur
    nu = {}
    for i, u in enumerate(vlist):
        if sol[i] > 0:
            ku = project_king(u)
            nu[ku] = nu.get(ku, Fraction(0)) + sol[i]
    return nu

def check_thm5_extension(n, adj, qks):
    # Fix mu_y = Theorem 5 distribution for all unblocked y; solve exact FH LP for blocked x!
    blockers = get_blockers(n, adj)
    unblocked = [v for v in range(n) if not blockers[v]]
    blocked = [v for v in range(n) if blockers[v]]
    cov_map = {Q: Nplus_closed(adj, Q) for Q in qks}

    # Compute mu_y for unblocked y
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    mu_fixed = {}
    for y in unblocked:
        M_y = set(range(n)) - ({y} | adj[y] | in_adj[y])
        if not M_y:
            mu_fixed[y] = {frozenset({y}): Fraction(1)}
        else:
            nu = solve_bipartisan_semicomplete(M_y, adj)
            mu_fixed[y] = {frozenset({y, k}): p for k, p in nu.items()}

    if not blocked:
        return Fraction(1), mu_fixed

    # Deduplicate cov masks for blocked vertices
    opts = {}
    var_idx = {}
    nvars = 0
    for x in blocked:
        seen = {}
        for Q in qks:
            C = cov_map[Q]
            if x in C and C not in seen:
                seen[C] = Q
        opts[x] = list(seen.items()) # list of (C, Q)
        for i in range(len(opts[x])):
            var_idx[(x, i)] = nvars
            nvars += 1
    t_idx = nvars
    nvars += 1

    A = []
    b = []
    # Sum_{i} p_{x, i} = 1 for each blocked x
    for x in blocked:
        r1 = [0]*nvars; r2 = [0]*nvars
        for i in range(len(opts[x])):
            r1[var_idx[(x, i)]] = 1
            r2[var_idx[(x, i)]] = -1
        A.append(r1); b.append(1)
        A.append(r2); b.append(-1)

    # Handshaking constraints:
    # (blocked x, unblocked y): t - sum_{i: y in C_{x,i}} p_{x,i} <= Pr_{mu_y}[x in N^+[Q]]
    for x in blocked:
        for y in unblocked:
            py_x = sum(p for Q, p in mu_fixed[y].items() if x in cov_map[Q])
            row = [0]*nvars
            row[t_idx] = 1
            for i, (C, Q) in enumerate(opts[x]):
                if y in C:
                    row[var_idx[(x, i)]] = -1
            A.append(row); b.append(py_x)

    # (blocked x1, blocked x2): t - sum_{i: x2 in C_{x1,i}} p_{x1,i} - sum_{j: x1 in C_{x2,j}} p_{x2,j} <= 0
    for idx1 in range(len(blocked)):
        for idx2 in range(idx1 + 1, len(blocked)):
            x1, x2 = blocked[idx1], blocked[idx2]
            row = [0]*nvars
            row[t_idx] = 1
            for i, (C, Q) in enumerate(opts[x1]):
                if x2 in C:
                    row[var_idx[(x1, i)]] = -1
            for j, (C, Q) in enumerate(opts[x2]):
                if x1 in C:
                    row[var_idx[(x2, j)]] = -1
            A.append(row); b.append(0)

    c = [0]*nvars
    c[t_idx] = 1
    val, sol = simplex_max(A, b, c)
    mu_full = dict(mu_fixed)
    if sol is not None:
        for x in blocked:
            mu_full[x] = {}
            for i, (C, Q) in enumerate(opts[x]):
                if sol[var_idx[(x, i)]] > 0:
                    mu_full[x][Q] = sol[var_idx[(x, i)]]
    return val, mu_full

def build_H10_indom_free():
    # Lane 30's H10* (symmetric co-bipartite, source-free, in-dom-free, 0 has 3 blockers & fails 1-out-coveredness)
    # Let's construct a clean in-dom-free co-bipartite (5,5) with 0 outside UQ!
    # Start from H10_sym and fix the in-dom pairs by removing 0->8,9 or adjusting 4,8,9!
    # Specifically: S1 = {0,1,2,3,4}, S2 = {5,6,7,8,9}.
    # 0 -> 4; {1,2,3} -> 0; 1->2->3->1; {1,2,3} -> 4.
    # Make 4 NOT in-dominated by 0: need 4 to have a distinct in-neighbor, wait: 0 has in-nbrs {1,2,3}, 4 has {0,1,2,3}.
    # To avoid N^-[0] <= N^-[4], give 0 an in-neighbor NOT in N^-[4]: e.g. 8 -> 0, and 4 -> 8!
    # Wait: if 8 -> 0, then 8 is an in-neighbor of 0; to keep 8 NOT a blocker or keep 0 blocked by {1,2,3}:
    # 0 -> 4 -> 8 gives 8 in N^{++}[0], so 8 is NOT a blocker of 0!!
    # GENIUS!! Let's check that!
    n = 10
    adj = [set() for _ in range(n)]
    # S1 = {0,1,2,3,4}
    adj[0].add(4)
    for w in [1, 2, 3]:
        adj[w].add(0); adj[w].add(4)
    adj[1].add(2); adj[2].add(3); adj[3].add(1)
    # S2 = {5,6,7,8,9}
    adj[5].add(6); adj[6].add(7); adj[7].add(5)
    adj[8].add(9)
    for u in [5, 6, 7]:
        adj[u].add(8); adj[9].add(u)
    # Cross arcs:
    # 8 -> 0, 9 -> 0 (wait: 0->4->8 and 4->9? Then 8,9 in N^{++}[0]!)
    # Actually: 4 -> {5,6,7,8,9}! And 8 -> 0, 9 -> 0!
    # And between {1,2,3} and {8,9}: 8 -> {1,2,3}? No, if 8->1 then 0->4->8->1 is 3 steps (ok!),
    # Wait: if 8->0 and 4->8, then N^-[0] = {1,2,3,8,9}, N^-[4] = {0,1,2,3}, so 0 does NOT in-dominate 4!
    adj[4].update([5, 6, 7, 8, 9])
    adj[8].add(0); adj[9].add(0)
    for w in [1, 2, 3]:
        adj[w].add(8)
        adj[9].add(w)
    # Between {5,6,7} and {1,2,3}: 5->1, 6->2, 7->3; 1->7, 2->5, 3->6
    adj[5].add(1); adj[6].add(2); adj[7].add(3)
    adj[1].add(7); adj[2].add(5); adj[3].add(6)
    return n, adj

def main():
    n, adj = build_H10_indom_free()
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    sf = all(len(in_adj[v]) > 0 for v in range(n))
    indom = [(u, v) for u in range(n) for v in range(n) if u != v and (in_adj[u] | {u}) <= (in_adj[v] | {v})]
    qks = all_qks_alpha2(n, adj)
    blockers = get_blockers(n, adj)
    uq = set().union(*qks)
    covs = [Nplus_closed(adj, Q) for Q in qks]
    fail_1oc = [v for v in range(n) if not any(Nplus_closed(adj, {v}) <= C for C in covs)]
    print(f"Co-Bipartite H10_indom_free: sf={sf}, indom={indom}")
    print(f"  |Q|={len(qks)}, outside UQ={sorted(set(range(n))-uq)}, fail_1oc={fail_1oc}")
    print(f"  Blockers: { {v: sorted(blockers[v]) for v in range(n) if blockers[v]} }")
    val, mu = check_thm5_extension(n, adj, qks)
    print(f"  Exact Theorem 5 Extension val = {val}")
    for v in range(n):
        tag = "BLOCKED" if blockers[v] else "unblocked"
        print(f"    v={v} ({tag}): { {tuple(sorted(Q)): str(p) for Q, p in mu[v].items()} }")

    # Also test Theorem 5 Extension on 100 random blocked co-bipartite digraphs (n=8, 10)
    rng = random.Random(20261204)
    tested = 0
    min_val = Fraction(10)
    fails = 0
    for (n1, n2) in [(4, 4), (5, 5)]:
        nn = n1 + n2
        for trial in range(150):
            G = [set() for _ in range(nn)]
            for u in range(n1):
                for v in range(u+1, n1):
                    if rng.random() < 0.5: G[u].add(v)
                    else: G[v].add(u)
            for u in range(n1, nn):
                for v in range(u+1, nn):
                    if rng.random() < 0.5: G[u].add(v)
                    else: G[v].add(u)
            p_cross = rng.uniform(0.3, 0.8)
            for u in range(n1):
                for v in range(n1, nn):
                    r = rng.random()
                    if r < p_cross / 2: G[u].add(v)
                    elif r < p_cross: G[v].add(u)
            if not all(any(v in G[u] for u in range(nn)) for v in range(nn)):
                continue
            bl = get_blockers(nn, G)
            if not any(bl.values()):
                continue
            qs = all_qks_alpha2(nn, G)
            if not qs: continue
            v_ext, _ = check_thm5_extension(nn, G, qs)
            tested += 1
            if v_ext is None or v_ext < 1:
                fails += 1
                print(f"  !!! THM5 EXT FAIL on ({n1},{n2}): val={v_ext} !!!")
            else:
                min_val = min(min_val, v_ext)
    print(f"\nRandom blocked co-bipartite Theorem 5 Extension: tested={tested}, fails={fails}, min_val={min_val}")

if __name__ == "__main__":
    main()
