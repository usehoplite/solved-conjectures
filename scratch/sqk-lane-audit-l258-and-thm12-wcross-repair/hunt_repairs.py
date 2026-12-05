import random
from collections import deque

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj

def is_sf(n, adj):
    radj = in_adj(n, adj)
    return all(len(radj[u]) > 0 for u in range(n))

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

def find_small_qk_sub(n, adj, R):
    """Find a small independent QK of D[R] (|Q| <= |R|//2) via greedy/exact."""
    R = sorted(R)
    m = len(R)
    if m == 0:
        return set()
    idx = {v: i for i, v in enumerate(R)}
    sub_adj = [set() for _ in range(m)]
    for i, u in enumerate(R):
        for v in adj[u]:
            if v in idx:
                sub_adj[i].add(idx[v])
    if m <= 14:
        # Exact search for smallest QK (or any QK <= m//2; actually prefer one hitting N^-(v) if adversarial!)
        for sz in range(1, m // 2 + 1):
            from itertools import combinations
            for comb in combinations(range(m), sz):
                if is_indep_qk(m, sub_adj, comb):
                    return {R[i] for i in comb}
    # Fallback: NIF peel on D[R] - A_x for some x
    for i in range(m):
        # greedy maximal independent set
        Q = {i}
        forb = {i} | sub_adj[i] | {j for j in range(m) if i in sub_adj[j]}
        for j in range(m):
            if j not in forb:
                Q.add(j)
                forb |= {j} | sub_adj[j] | {k for k in range(m) if j in sub_adj[k]}
        if is_indep_qk(m, sub_adj, Q) and 2 * len(Q) <= m:
            return {R[x] for x in Q}
    return None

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

def two_covered(n, adj, S):
    c1 = set(S)
    for u in S:
        c1 |= adj[u]
    c2 = set(c1)
    for u in c1:
        c2 |= adj[u]
    return c2

def eval_lift(n, adj, radj, v, s1, mode="delete_Snew", keep_Sboth=False, extra_keep_Snew=None):
    """
    Evaluate Lift 1 (keep_Sboth=False) or Lift 2 (keep_Sboth=True) for (v, s1).
    Returns (Q, is_valid_qk, 2|Q|-n, info_dict).
    """
    Av, Sv, Uv, fv = compute_ASU(n, adj, radj, v)
    As1, Ss1, Us1, fs1 = compute_ASU(n, adj, radj, s1)
    S_both = Sv & Ss1
    S_only = Sv - {s1} - S_both
    S_new = Ss1 - (Av | Sv)

    if keep_Sboth:
        C = {s1} | S_only | S_both
        B_base = Av | As1 | C
        for u in C:
            B_base |= adj[u]
    else:
        C = {s1} | S_only
        B_base = Av | As1 | C | S_both
        for u in C:
            B_base |= adj[u]

    if mode == "delete_Snew":
        B = B_base | S_new
    elif mode == "keep_Snew":
        B = B_base
    elif mode == "selective_Snew":
        B = B_base | (S_new - set(extra_keep_Snew or ()))
    else:
        raise ValueError(mode)

    I, J, W, R = nif_peel(n, adj, B)
    QR = find_small_qk_sub(n, adj, R)
    if QR is None:
        return None, False, 999, {"err": "no small QR"}

    Q_base = C | I | QR
    cov_base = two_covered(n, adj, Q_base)
    W_bad = {w for w in W if w not in cov_base}

    # Identify W_cross (in W_bad, not in Us1, not in Uv, not in Sv)
    W_cross = {w for w in W_bad if w not in Us1 and w not in Uv and w not in Sv}

    # Check Case 1 vs Case 2
    Q_part_no_cross = Q_base | (W_bad - W_cross)
    Q_part_with_cross = Q_base | W_bad

    # In Case 2: if Q_part_no_cross cap N^-(v) == empty, we can add v (unless v in As1 or v in C?)
    if (Q_part_no_cross & radj[v]) == set() and (v not in Q_part_no_cross) and (adj[v] & Q_part_no_cross == set()):
        # Check if v is needed (Subcase 2a vs 2b/2c)
        if is_indep_qk(n, adj, Q_part_no_cross):
            Q = Q_part_no_cross
        else:
            Q = Q_part_no_cross | {v}
        case = 2
    else:
        # Case 1: v is NOT added, so W_cross MUST be added to 2-cover W_cross!
        Q = Q_part_with_cross
        case = 1

    ok = is_indep_qk(n, adj, Q)
    return Q, ok, 2 * len(Q) - n, {
        "case": case, "W_bad": W_bad, "W_cross": W_cross,
        "fv": fv, "fs1": fs1, "S_new": S_new, "S_both": S_both, "R": R
    }

# First test on D_9
def make_D9():
    n = 9
    adj = [set() for _ in range(n)]
    for i in range(6):
        adj[i].add((i + 1) % 6)
    for w in [6, 7, 8]:
        adj[1].add(w)
        adj[4].add(w)
        adj[w].add(0)
    return n, adj

n, adj = make_D9()
radj = in_adj(n, adj)
print("=== D_9 Lifts at (v=0, s1=2) ===")
for mode in ["delete_Snew", "keep_Snew"]:
    for kb in [False, True]:
        Q, ok, diff, info = eval_lift(n, adj, radj, 0, 2, mode=mode, keep_Sboth=kb)
        print(f"  {mode} keep_Sboth={kb}: Q={sorted(Q)}, ok={ok}, 2|Q|-n={diff}, case={info['case']}, W_cross={sorted(info['W_cross'])}")

# Now hunt for a sink-free SF digraph where ALL of:
# - delete_Snew (Lift 1 & Lift 2)
# - keep_Snew (Lift 1 & Lift 2)
# - selective_Snew (Lift 1 & Lift 2)
# fail at a GLOBAL minimizer v of f (and s1 in S_v non-sink),
# i.e. 2|Q1| + 2|Q2| > 2n (or BOTH |Q1|>n/2 and |Q2|>n/2)!
print("\n=== Hunting for Counterexample to (R1a) keep_Snew & (R1b) selective_Snew ===")
# Let's test random graphs AND targeted mutations of D_9 / C_3-blowups
rng = random.Random(42)

def test_graph(n, adj, label=""):
    radj = in_adj(n, adj)
    if not all(len(radj[u]) > 0 and len(adj[u]) > 0 for u in range(n)):
        return None
    fvals = {}
    Ss = {}
    for u in range(n):
        _, S, _, f = compute_ASU(n, adj, radj, u)
        fvals[u] = f
        Ss[u] = S
    min_f = min(fvals.values())
    mins = [u for u in range(n) if fvals[u] == min_f]
    results = []
    for v in mins:
        for s1 in Ss[v]:
            if len(adj[s1]) == 0:
                continue
            # Evaluate delete_Snew
            q1d, ok1d, d1d, i1d = eval_lift(n, adj, radj, v, s1, "delete_Snew", False)
            q2d, ok2d, d2d, i2d = eval_lift(n, adj, radj, v, s1, "delete_Snew", True)
            # Evaluate keep_Snew
            q1k, ok1k, d1k, i1k = eval_lift(n, adj, radj, v, s1, "keep_Snew", False)
            q2k, ok2k, d2k, i2k = eval_lift(n, adj, radj, v, s1, "keep_Snew", True)
            # Evaluate selective_Snew (keep S_new vertices hitting W_cross)
            snew_hit1 = {s for s in i1d["S_new"] if adj[s] & i1d["W_cross"]}
            snew_hit2 = {s for s in i2d["S_new"] if adj[s] & i2d["W_cross"]}
            q1s, ok1s, d1s, i1s = eval_lift(n, adj, radj, v, s1, "selective_Snew", False, snew_hit1)
            q2s, ok2s, d2s, i2s = eval_lift(n, adj, radj, v, s1, "selective_Snew", True, snew_hit2)

            if not (ok1d and ok2d and ok1k and ok2k and ok1s and ok2s):
                return ("INVALID_QK", v, s1, ok1d, ok2d, ok1k, ok2k, ok1s, ok2s)
            # Record failures where avg > 0 (or min > 0)
            fail_del = (d1d > 0 and d2d > 0)
            fail_keep = (d1k > 0 and d2k > 0)
            fail_sel = (d1s > 0 and d2s > 0)
            if fail_del or fail_keep or fail_sel:
                results.append((v, s1, (d1d, d2d), (d1k, d2k), (d1s, d2s), len(i1d["W_cross"]), min_f, fvals[s1]))
    return results

# Test D_{6+k} for k=3..6
for k in [3, 4, 5, 6]:
    n = 6 + k
    adj = [set() for _ in range(n)]
    for i in range(6):
        adj[i].add((i + 1) % 6)
    for w in range(6, 6 + k):
        adj[1].add(w); adj[4].add(w); adj[w].add(0)
    res = test_graph(n, adj)
    print(f"D_{n}: {res}")

# Random + biased hunt for fail_keep or fail_sel
hits_del = 0
hits_keep = 0
hits_sel = 0
hits_all3 = 0
best_keep = None
best_sel = None

for trial in range(3000):
    n = rng.randint(6, 13)
    p = rng.uniform(0.12, 0.35)
    adj = [set() for _ in range(n)]
    # Start with a cycle or random spanning edges to encourage SF + sink-free
    for i in range(n):
        adj[i].add((i + 1) % n)
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p:
                adj[u].add(v)
    res = test_graph(n, adj)
    if res and res[0] == "INVALID_QK":
        print("INVALID QK FOUND!", res)
        break
    if res:
        for item in res:
            v, s1, dd, dk, ds, wc, mf, fs1 = item
            if dd[0] > 0 and dd[1] > 0: hits_del += 1
            if dk[0] > 0 and dk[1] > 0:
                hits_keep += 1
                if best_keep is None: best_keep = (n, adj, item)
            if ds[0] > 0 and ds[1] > 0:
                hits_sel += 1
                if best_sel is None: best_sel = (n, adj, item)
            if dd[0] > 0 and dd[1] > 0 and dk[0] > 0 and dk[1] > 0 and ds[0] > 0 and ds[1] > 0:
                hits_all3 += 1

print(f"\nRandom 3000 trials: hits_del={hits_del}, hits_keep={hits_keep}, hits_sel={hits_sel}, hits_all3={hits_all3}")
if best_keep:
    n, adj, item = best_keep
    print("First keep_Snew fail:", n, item)
if best_sel:
    n, adj, item = best_sel
    print("First selective_Snew fail:", n, item)
