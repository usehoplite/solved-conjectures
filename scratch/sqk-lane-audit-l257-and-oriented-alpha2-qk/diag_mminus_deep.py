import random
from fractions import Fraction
from probe_init import decode_adj, closed_out, two_out, all_qks, exact_simplex_min_max_cov
from diag_alpha2_mminus import non_neighbors, weighted_king, king_pair, is_qk, is_sc, best_is

# Construct oriented SC alpha<=2 digraphs guaranteed to have a C_3 in N_Gbar(u) for some u!
# Start with u=0, non-neighbors B={1,2,3} forming a C_3 (1->2->3->1), plus remaining vertices 4..n-1.
def gen_stressed_alpha2(n, rng):
    for _ in range(300):
        g = [set() for _ in range(n)]
        # Force 0 non-adjacent to 1,2,3
        for b in [1, 2, 3]:
            g[0].add(b); g[b].add(0)
        edges = [(i, j) for i in range(n) for j in range(i+1, n)
                 if not (i == 0 and j in (1,2,3)) and not (i in (1,2,3) and j in (1,2,3))]
        rng.shuffle(edges)
        dens = rng.choice([0.5, 0.8, 1.0])
        for u, v in edges:
            if not (g[u] & g[v]) and rng.random() <= dens:
                g[u].add(v); g[v].add(u)
        out = [set() for _ in range(n)]
        # Force C_3 on {1,2,3}
        out[1].add(2); out[2].add(3); out[3].add(1)
        for u in range(n):
            for v in range(u+1, n):
                if v in g[u] or (u in (1,2,3) and v in (1,2,3)):
                    continue
                if rng.getrandbits(1): out[u].add(v)
                else: out[v].add(u)
        if is_sc(n, out):
            return out
    return None

rng = random.Random(42)
non_qk_cases = 0
mminus_cases = 0
kr_not_qk = 0
kr_low_cov = 0
kr_both_ok = 0
iter_kr_ok = 0
iter_kr_fail = 0

examples_fail = []

for trial in range(1000):
    n = rng.choice([6, 7, 8, 9, 10])
    out = gen_stressed_alpha2(n, rng)
    if out is None: continue
    # Try weights that put high weight on {1,2,3} or random weights
    ws = []
    # Weight favoring a set S that covers {1,2,3} but misses 0
    raw = [1]*n
    for b in [1, 2, 3]: raw[b] = rng.randint(5, 20)
    s = sum(raw)
    ws.append([Fraction(x, s) for x in raw])
    # Also uniform
    ws.append([Fraction(1, n)] * n)
    # Also random sparse
    raw2 = [0]*n
    for v in rng.sample(range(n), rng.randint(3, min(6, n))):
        raw2[v] = rng.randint(1, 20)
    s2 = sum(raw2)
    ws.append([Fraction(x, s2) for x in raw2])

    for w in ws:
        S = best_is(n, out, w)
        if is_qk(n, out, S):
            continue
        non_qk_cases += 1
        U = set(range(n)) - two_out(out, S)
        u_star = weighted_king(out, U, w)
        A = closed_out(out, S)
        M = two_out(out, S) - A
        M_minus = {m for m in M if u_star in out[m]}
        if M_minus:
            mminus_cases += 1
        kp = king_pair(n, out, u_star, w)
        kp_qk = is_qk(n, out, kp)
        kp_cov = sum(w[x] for x in closed_out(out, kp))
        if not kp_qk:
            kr_not_qk += 1
        if kp_cov < Fraction(1, 2):
            kr_low_cov += 1
        if kp_qk and kp_cov >= Fraction(1, 2):
            kr_both_ok += 1
        else:
            if len(examples_fail) < 5:
                examples_fail.append((n, out, w, S, U, u_star, M_minus, kp, kp_qk, kp_cov))

        # Test iterated king-repair: S_0 = S -> S_1 = kp(u_star(U_0)) -> ...
        cur = kp
        seen = {S, cur}
        ok = (is_qk(n, out, cur) and sum(w[x] for x in closed_out(out, cur)) >= Fraction(1, 2))
        for step in range(10):
            if ok: break
            if not is_qk(n, out, cur):
                R = set(range(n)) - two_out(out, cur)
                # Pick weighted king of R (or best IS in R)
                r_star = weighted_king(out, R, w)
                nxt = king_pair(n, out, r_star, w)
                if nxt in seen: break
                seen.add(nxt)
                cur = nxt
                if is_qk(n, out, cur) and sum(w[x] for x in closed_out(out, cur)) >= Fraction(1, 2):
                    ok = True
            else:
                break
        if ok: iter_kr_ok += 1
        else: iter_kr_fail += 1

print(f"non_qk_cases={non_qk_cases}, mminus_cases={mminus_cases}")
print(f"  1-step KR: both_ok={kr_both_ok}, not_qk={kr_not_qk}, low_cov={kr_low_cov}")
print(f"  iter KR:   ok={iter_kr_ok}, fail={iter_kr_fail}")
for idx, (n, out, w, S, U, u_star, M_minus, kp, kp_qk, kp_cov) in enumerate(examples_fail):
    R = set(range(n)) - two_out(out, kp)
    print(f"--- Fail example {idx+1} (n={n}) ---")
    print(f"  S={S}, w(A)={sum(w[x] for x in closed_out(out, S))}, U={sorted(U)}, u*={u_star}")
    print(f"  M^-={sorted(M_minus)}, w(M^-)={sum(w[x] for x in M_minus)}")
    print(f"  kp={kp}, is_qk={kp_qk}, cov={kp_cov}, R={sorted(R)}")
    # Check best QK coverage
    qks = all_qks(n, out)
    best_q = max(qks, key=lambda Q: sum(w[x] for x in closed_out(out, Q)))
    print(f"  best QK={best_q}, cov={sum(w[x] for x in closed_out(out, best_q))}")
