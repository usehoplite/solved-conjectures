import random
from itertools import product

def check_structural_lemmas_random(trials=1500, seed=42):
    rng = random.Random(seed)
    checks = {k: 0 for k in ["indep", "uv_disj_ss1", "qi_sub", "v_in_swi", "overcount", "unew_expl"]}
    for t in range(trials):
        n = rng.randint(8, 22)
        p = rng.uniform(0.15, 0.45)
        out_adj = [set() for _ in range(n)]
        in_adj = [set() for _ in range(n)]
        for u in range(n):
            for w in range(u + 1, n):
                if rng.random() < p:
                    if rng.random() < 0.5:
                        out_adj[u].add(w); in_adj[w].add(u)
                    else:
                        out_adj[w].add(u); in_adj[u].add(w)
        for u in range(n):
            if not in_adj[u]:
                cands = [w for w in range(n) if w != u and w not in out_adj[u]]
                if not cands:
                    break
                w = rng.choice(cands)
                out_adj[w].add(u); in_adj[u].add(w)
        if any(len(in_adj[u]) == 0 for u in range(n)):
            continue
        Delta = max(len(out_adj[u]) for u in range(n))

        def get_S_init(u):
            Np = out_adj[u] | {u}
            return {x for x in range(n) if x not in Np and in_adj[x].issubset(Np)}

        def get_U(u, Su):
            Au = out_adj[u] | {u} | Su
            res = set()
            for s in Su:
                res |= out_adj[s]
            return res - Au

        v = rng.randrange(n)
        Sv = get_S_init(v)
        for x in Sv:
            assert not (out_adj[x] & Sv), "S_init(v) not independent!"
        checks["indep"] += 1
        if not Sv:
            continue
        Uv = get_U(v, Sv)
        Nv = sorted(out_adj[v])
        d = len(Nv)
        L = [set() for _ in range(d)]
        M = [set() for _ in range(d)]
        M_all = set()
        for x in Sv:
            ins = [i for i in range(d) if Nv[i] in in_adj[x]]
            if len(ins) == 1:
                L[ins[0]].add(x)
            else:
                M_all.add(x)
                for i in ins:
                    M[i].add(x)
        m2 = len(M_all)
        cs = [len(M[i]) for i in range(d)]
        Q_cap_U = []
        for i, wi in enumerate(Nv):
            Swi = get_S_init(wi)
            Uwi = get_U(wi, Swi)
            Zi = out_adj[wi] - Sv
            N_Zi = set()
            for z in Zi:
                N_Zi |= out_adj[z]
            Qi = Swi - N_Zi
            assert Qi.issubset(Uv | {v}), "Qi not subset Uv union {v}!"
            checks["qi_sub"] += 1
            if v in Swi:
                ai = len(out_adj[wi] & out_adj[v])
                assert len(Uwi) >= d - 1 - ai, "v in Swi Uwi bound failed!"
                checks["v_in_swi"] += 1
            Q_cap_U.append(Qi & Uv)

        masks = range(1, 1 << d) if d <= 6 else [rng.randint(1, (1 << d) - 1) for _ in range(20)]
        for mask in masks:
            J = [i for i in range(d) if (mask >> i) & 1]
            q_sum = sum(len(Q_cap_U[i]) for i in J)
            union_Q = set()
            for i in J:
                union_Q |= Q_cap_U[i]
            S_c = sum(cs[i] for i in J)
            if S_c == 0:
                overcount_m = 0
            else:
                min_nz = max((S_c + len(J) - 1) // len(J), max(cs[i] for i in J))
                rem_c = sum(cs) - S_c
                min_nz = max(min_nz, m2 - rem_c // 2)
                if sum(cs) == 2 * m2:
                    min_nz = max(min_nz, (S_c + 1) // 2)
                overcount_m = S_c - min_nz
            assert q_sum - len(union_Q) <= Delta * overcount_m, "Overcounting bound failed!"
            checks["overcount"] += 1

        Av = out_adj[v] | {v} | Sv
        for s1 in Sv:
            Ss1 = get_S_init(s1)
            assert not (Uv & Ss1), "U(v) cap S_init(s1) non-empty!"
            checks["uv_disj_ss1"] += 1
            As1 = out_adj[s1] | {s1} | Ss1
            S_prime = Sv - Ss1
            U_new = set()
            for s in S_prime:
                U_new |= out_adj[s]
            U_new -= (Av | As1)
            W_hit = [i for i in range(d) if Nv[i] in out_adj[s1]]
            non_hit = [i for i in range(d) if i not in W_hit]
            union_nonhit = set()
            for i in non_hit:
                union_nonhit |= Q_cap_U[i]
            c_sv = 1 if v in out_adj[s1] else 0
            assert len(U_new) >= len(union_nonhit) - (len(out_adj[s1]) - c_sv - len(W_hit)), "U_new Explosion failed!"
            checks["unew_expl"] += 1
    print("Structural lemmas random audit PASS:", checks)

def test_single_vertex_only(d, e, delta_min, Delta=6):
    base = 2 * delta_min + 2 + 2 * e
    def single_U(ls, cs, allowed):
        best = 0
        for i in allowed:
            val = max(0, base - Delta * (Delta - ls[i] - cs[i]))
            if d >= 3:
                if ls[i] + cs[i] == Delta: val = max(val, Delta + 2 + e)
                elif ls[i] + cs[i] == Delta - 1: val = max(val, 2 + e)
            best = max(best, val)
        return best
    def gen_ls(idx, max_val, cur):
        if idx == d: yield tuple(cur); return
        for v in range(max_val + 1): yield from gen_ls(idx + 1, v, cur + [v])
    min_S = 2 * delta_min + 3 + 2 * e
    surv = 0
    for ls in gen_ls(0, Delta, []):
        max_m2 = (d * Delta - sum(ls)) // 2
        for m2 in range(max_m2 + 1):
            S = sum(ls) + m2
            if S < min_S: continue
            def gen_cs(i, cur):
                if i == d:
                    if 2*m2 <= sum(cur) <= d*m2: yield tuple(cur)
                    return
                hi = min(m2, Delta - ls[i])
                if i > 0 and ls[i] == ls[i-1]: hi = min(hi, cur[-1])
                for v in range(hi + 1): yield from gen_cs(i+1, cur+[v])
            for cs in gen_cs(0, []):
                U_lb = single_U(ls, cs, range(d))
                if U_lb > S - (d + 2 + e): continue
                ok = True
                for k in range(d):
                    if ls[k] == 0: continue
                    found = False
                    for c_sv in (0, 1):
                        choices = [['free'] + ([] if i == k else ['hit']) + (['in'] if c_sv else []) for i in range(d)]
                        for assign in product(*choices):
                            Wf = [i for i in range(d) if assign[i] == 'free']
                            Wh = [i for i in range(d) if assign[i] == 'hit']
                            Wi = [i for i in range(d) if assign[i] == 'in']
                            K_lb = sum(ls[i] for i in Wh)
                            Ub2 = sum(ls[i] - (1 if i == k else 0) for i in Wi) + max((cs[i] for i in Wi), default=0)
                            Df = len(Wf) + (1 - c_sv)
                            if S < 2*delta_min + 3 + 2*e + Df + K_lb + Ub2: continue
                            nh = [i for i in range(d) if i not in Wh]
                            Up = single_U(ls, cs, nh)
                            if S < delta_min + 4 + 2*e + len(Wf) + len(Wh) + K_lb + Ub2 + Up: continue
                            if len(Wh) == 0 and U_lb > S - (delta_min + 4 + 2*e + len(Wf) + Ub2): continue
                            found = True; break
                        if found: break
                    if not found: ok = False; break
                if ok: surv += 1
    print(f"  Single-vertex-only Super-U-Cap (d={d}, e={e}, delta>={delta_min}, Delta={Delta}): {surv} survivors")

check_structural_lemmas_random()
test_single_vertex_only(4, 1, 4, 6)
test_single_vertex_only(5, 1, 5, 6)
test_single_vertex_only(6, 1, 6, 6)
