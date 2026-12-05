import random

def is_sf(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    return all(d >= 1 for d in indeg)

def is_valid_qk(n, adj, Q):
    Qset = set(Q)
    for u in Qset:
        for v in adj[u]:
            if v in Qset:
                return False, f"not independent: {u}->{v}"
    cov = set(Qset)
    n1 = set()
    for u in Qset:
        for v in adj[u]:
            n1.add(v)
    cov |= n1
    for u in n1:
        for v in adj[u]:
            cov.add(v)
    if len(cov) != n:
        missing = set(range(n)) - cov
        return False, f"not 2-covered: missing {missing}"
    return True, "ok"

def find_small_qk(n, adj, worst_case=False):
    if n == 0:
        return set()
    if n <= 12:
        in_adj = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                in_adj[v].add(u)
        out_adj = [set(adj[u]) for u in range(n)]
        best = None
        target = n // 2
        def backtrack(idx, cur, blocked):
            nonlocal best
            if best is not None and not worst_case:
                return
            if best is not None and worst_case and len(best) == target:
                return
            if len(cur) > target:
                return
            if idx == n:
                ok, _ = is_valid_qk(n, adj, cur)
                if ok:
                    if best is None or (worst_case and len(cur) > len(best)):
                        best = set(cur)
                return
            if idx not in blocked:
                new_blocked = blocked | out_adj[idx] | in_adj[idx]
                cur.append(idx)
                backtrack(idx + 1, cur, new_blocked)
                cur.pop()
            backtrack(idx + 1, cur, blocked)
        backtrack(0, [], set())
        if best is not None:
            return best
    out_adj = [set(adj[u]) for u in range(n)]
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    for seed in range(min(n + 5, 30)):
        order = list(range(n))
        random.Random(seed).shuffle(order)
        def cl_ord(rem_list):
            if not rem_list:
                return set()
            v = rem_list[0]
            del_set = {v} | out_adj[v]
            nxt = [x for x in rem_list if x not in del_set]
            Q = cl_ord(nxt)
            if not (Q & in_adj[v]):
                Q.add(v)
            return Q
        Q = cl_ord(order)
        if 2 * len(Q) <= n:
            return Q
    raise RuntimeError(f"Could not find small QK for n={n}")

def nif_peel(verts, out_adj, in_adj):
    H = set(verts)
    I = set()
    J = set()
    while True:
        srcs = [u for u in H if not (in_adj[u] & H)]
        if not srcs:
            break
        noniso = [u for u in srcs if (out_adj[u] & H)]
        if noniso:
            u = noniso[0]
            I.add(u)
            H -= ({u} | (out_adj[u] & H))
        else:
            u = srcs[0]
            J.add(u)
            H.remove(u)
    return I, J, H

def compute_sets(n, out_adj, in_adj, x):
    Ax = {x} | out_adj[x]
    rem = set(range(n)) - Ax
    Sx = {u for u in rem if not (in_adj[u] & rem)}
    Ux = set()
    for s in Sx:
        Ux |= (out_adj[s] - Ax)
    assert not (Ux & Sx), "Ux and Sx must be disjoint!"
    return Ax, Sx, Ux

def test_pair(n, adj, out_adj, in_adj, v, s1, worst_case=True):
    e = 1 if n % 2 == 0 else 0
    Av, Sv, Uv = compute_sets(n, out_adj, in_adj, v)
    As1, Ss1, Us1 = compute_sets(n, out_adj, in_adj, s1)
    d = len(out_adj[v])
    assert d >= 1 and s1 in Sv and len(out_adj[s1]) >= 1

    S_both = Sv & Ss1
    S_put = Sv - S_both
    U_put = set()
    for s in S_put:
        U_put |= (out_adj[s] - Av)
    U_rem = Uv - U_put

    assert not (Ss1 & Uv), "u_sv != 0! BUG!"
    assert As1 <= (Av | S_put | U_put), "As1 not subset of Av|S_put|U_put!"
    assert U_rem <= Us1, "U_rem not subset of Us1!"
    S1_prime = Ss1 - (Av | Sv | Uv)
    c_sv = len(Ss1 & Av)
    assert len(S1_prime) == len(Ss1) - c_sv - len(S_both)

    def solve_R(R):
        R_list = sorted(R)
        idx_map = {u: i for i, u in enumerate(R_list)}
        r_adj = [[idx_map[w] for w in out_adj[u] if w in R] for u in R_list]
        assert is_sf(len(R_list), r_adj), "R is NOT source-free!"
        Q_idx = find_small_qk(len(R_list), r_adj, worst_case=worst_case)
        ok, msg = is_valid_qk(len(R_list), r_adj, Q_idx)
        assert ok, f"Q_R invalid: {msg}"
        assert 2 * len(Q_idx) <= len(R_list), "SQK failed on R!"
        return {R_list[i] for i in Q_idx}

    # --- Construction 1 (Keep S_both in Q) ---
    H1 = set(range(n)) - (Av | Sv | Uv | S1_prime)
    I1, J1, R1 = nif_peel(H1, out_adj, in_adj)
    J1_need = J1 & (Us1 & H1)
    QR1 = solve_R(R1)
    Q_keep_part = QR1 | Sv | I1 | J1_need

    if Q_keep_part & in_adj[v]:
        Q1 = set(Q_keep_part)
        case1 = "Case1"
    elif (v in Ss1) and (out_adj[v] <= out_adj[s1]):
        Q1 = set(Q_keep_part)
        case1 = "Case2a"
    else:
        Q1 = Q_keep_part | {v}
        case1 = "Case2b"

    ok1, msg1 = is_valid_qk(n, adj, Q1)
    assert ok1, f"Construction 1 Q1 INVALID ({case1}): {msg1}"

    fv = len(Sv) - len(Uv)
    fs1 = len(Ss1) - len(Us1)
    delta = len(S_both) - len(U_rem)
    if case1 in ("Case1", "Case2a"):
        ub1 = n - 1 + fv - fs1 + delta
    else:
        ub1 = n - d + 1 + fv - fs1 + delta
    assert 2 * len(Q1) <= ub1, f"Bound 1 failed: 2|Q1|={2*len(Q1)} > ub1={ub1} ({case1})"

    # --- Construction 2 (Drop S_both from Q) ---
    H2 = set(range(n)) - (Av | Sv | U_put | S1_prime)
    I2, J2, R2 = nif_peel(H2, out_adj, in_adj)
    J2_need = J2 & (Us1 & H2)
    QR2 = solve_R(R2)
    Q_star_part = QR2 | S_put | I2 | J2_need

    if Q_star_part & in_adj[v]:
        Q2 = set(Q_star_part)
        case2 = "Case1"
    elif (v in Ss1) and (out_adj[v] <= out_adj[s1]):
        Q2 = set(Q_star_part)
        case2 = "Case2a"
    else:
        Q2 = Q_star_part | {v}
        case2 = "Case2b"

    ok2, msg2 = is_valid_qk(n, adj, Q2)
    assert ok2, f"Construction 2 Q2 INVALID ({case2}): {msg2}"

    if case2 in ("Case1", "Case2a"):
        ub2 = n - 1 + fv - fs1 - delta
    else:
        ub2 = n - d + 1 + fv - fs1 - delta
    assert 2 * len(Q2) <= ub2, f"Bound 2 failed: 2|Q2|={2*len(Q2)} > ub2={ub2} ({case2})"

    if 2 * len(Q1) >= n + 1 + e and 2 * len(Q2) >= n + 1 + e:
        assert fv >= fs1 + min(d, 2) + e, f"CONTRADICTION BOUND FAILED: fv={fv}, fs1={fs1}, d={d}, e={e}"
        return True, (case1, case2, len(S_both), len(U_rem))
    return False, (case1, case2, len(S_both), len(U_rem))

def gen_random_sf(n, p, rng, allow_digons=True, sink_free=True):
    while True:
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if not allow_digons and u > v and u in adj[v]:
                    continue
                if rng.random() < p:
                    adj[u].append(v)
        indeg = [0] * n
        for u in range(n):
            for v in adj[u]:
                indeg[v] += 1
        for v in range(n):
            if indeg[v] == 0:
                cands = [u for u in range(n) if u != v and (allow_digons or u not in adj[v])]
                if not cands:
                    break
                u = rng.choice(cands)
                adj[u].append(v)
                indeg[v] += 1
        if sink_free:
            for u in range(n):
                if not adj[u]:
                    cands = [v for v in range(n) if v != u and (allow_digons or u not in adj[v])]
                    if not cands:
                        break
                    adj[u].append(rng.choice(cands))
        if is_sf(n, adj) and (not sink_free or all(len(adj[u]) >= 1 for u in range(n))):
            return adj

def main():
    rng = random.Random(20261205)
    total_graphs = 0
    total_pairs = 0
    both_large = 0
    sboth_pos = 0
    urem_pos = 0
    case2a_hits = 0
    v_in_ss1_hits = 0

    for n in [4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16]:
        count = 200 if n <= 12 else 100
        for t in range(count):
            p = rng.uniform(0.12, 0.55)
            allow_digons = (t % 3 != 0)
            sink_free = (t % 4 != 0)
            adj = gen_random_sf(n, p, rng, allow_digons=allow_digons, sink_free=sink_free)
            out_adj = [set(adj[u]) for u in range(n)]
            in_adj = [set() for _ in range(n)]
            for u in range(n):
                for w in adj[u]:
                    in_adj[w].add(u)
            total_graphs += 1
            nonsinks = [u for u in range(n) if out_adj[u]]
            if not nonsinks:
                continue
            vals = []
            for u in nonsinks:
                Au, Su, Uu = compute_sets(n, out_adj, in_adj, u)
                vals.append((len(Su) - len(Uu), u, Su))
            vals.sort()
            test_vs = [vals[0][1]]
            if len(vals) > 1:
                test_vs.append(rng.choice(vals)[1])
            for v in test_vs:
                Av, Sv, Uv = compute_sets(n, out_adj, in_adj, v)
                for s1 in Sv:
                    if not out_adj[s1]:
                        continue
                    As1, Ss1, Us1 = compute_sets(n, out_adj, in_adj, s1)
                    if v in Ss1:
                        v_in_ss1_hits += 1
                    bl, (c1, c2, sb, ur) = test_pair(n, adj, out_adj, in_adj, v, s1, worst_case=(n <= 12))
                    total_pairs += 1
                    if bl:
                        both_large += 1
                    if sb > 0:
                        sboth_pos += 1
                    if ur > 0:
                        urem_pos += 1
                    if c1 == "Case2a" or c2 == "Case2a":
                        case2a_hits += 1

    print(f"TESTED {total_graphs} graphs, {total_pairs} (v, s1) pairs — 0 FAILURES!")
    print(f"  both_large={both_large}, S_both>0={sboth_pos}, U_rem>0={urem_pos}, v_in_Ss1={v_in_ss1_hits}, Case2a={case2a_hits}")

if __name__ == "__main__":
    main()
