import random, time
import sys
sys.path.insert(0, "scratch/sqk-lane-audit-l207-and-full-oriented-d6-d7")
from probe_dichotomy_and_digons import check_digon_level

# 1. Random 2,000-graph DIGON structural verification of all lemmas!
def random_digon_graph(n, p, rng, max_out=6):
    adj = [set() for _ in range(n)]
    for u in range(n):
        cands = [v for v in range(n) if v != u]
        rng.shuffle(cands)
        deg = 0
        for v in cands:
            if deg >= max_out:
                break
            if rng.random() < p:
                adj[u].add(v)
                deg += 1
    # Ensure source-free
    indeg = [0] * n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    for v in range(n):
        if indeg[v] == 0:
            cands = [u for u in range(n) if u != v and len(adj[u]) < max_out]
            if not cands:
                return None
            u = rng.choice(cands)
            adj[u].add(v)
            indeg[v] += 1
    return adj

def get_sets(adj, x):
    n = len(adj)
    n_in = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            n_in[v].add(u)
    Np = set(adj[x])
    Npc = Np | {x}
    S = {s for s in range(n) if s not in Npc and n_in[s].issubset(Npc)}
    A = Npc | S
    U = set()
    for s in S:
        for u in adj[s]:
            if u not in A:
                U.add(u)
    return Np, S, A, U, n_in

rng = random.Random(20261205)
checked_graphs = 0
digon_graphs = 0
qi_checks = 0
packing_checks = 0
s1_checks = 0

while checked_graphs < 2000:
    n = rng.randint(10, 22)
    p = rng.uniform(0.12, 0.35)
    adj = random_digon_graph(n, p, rng, max_out=6)
    if adj is None:
        continue
    checked_graphs += 1
    has_digon = any(u in adj[v] for u in range(n) for v in adj[u])
    if has_digon:
        digon_graphs += 1

    v = rng.randrange(n)
    Np_v, S_v, A_v, U_v, n_in = get_sets(adj, v)
    W = list(Np_v)
    d = len(W)
    # Check S_v independent
    for s in S_v:
        assert not (adj[s] & S_v), "S_v not independent!"

    # Partition each w_i
    Ls, Cs, Zs, Qs = [], [], [], []
    M2 = {s for s in S_v if len(n_in[s]) >= 2}
    for w in W:
        Li = {s for s in adj[w] if s in S_v and n_in[s] == {w}}
        Ci = {s for s in adj[w] if s in S_v and len(n_in[s]) >= 2}
        Zi = adj[w] - S_v
        _, S_w, _, _, _ = get_sets(adj, w)
        NZi = set()
        for z in Zi:
            NZi |= adj[z]
        Qi = S_w - ({v} | NZi)
        assert Qi.issubset(U_v), f"Q_i not subset of U_v with digon! Qi={Qi}, U_v={U_v}"
        qi_checks += 1
        Ls.append(Li)
        Cs.append(Ci)
        Zs.append(Zi)
        Qs.append(Qi)

    # Check Multi-Parent Packing on all subsets of size <= 4 (or all if d<=6)
    if d >= 2:
        for m in range(1, 1 << d):
            sub = [i for i in range(d) if (m >> i) & 1]
            if len(sub) < 2:
                continue
            union_Q = set()
            for i in sub:
                union_Q |= Qs[i]
            c_sub = sum(len(Cs[i]) for i in sub)
            if c_sub == 0:
                over = 0
            else:
                mc = max(len(Cs[i]) for i in sub)
                md = max(mc, (c_sub + len(sub) - 1) // len(sub))
                over = 6 * (c_sub - md)
            assert len(union_Q) >= sum(len(Qs[i]) for i in sub) - over
            packing_checks += 1

    # Check s_1 properties
    for s1 in S_v:
        Np_s1, S_s1, A_s1, U_s1, _ = get_sets(adj, s1)
        assert not (U_v & S_s1), "U_v & S_s1 not empty!"
        c_sv = 1 if v in Np_s1 else 0
        W_hit = [i for i in range(d) if W[i] in Np_s1]
        W_in = [i for i in range(d) if W[i] in S_s1]
        W_out = [i for i in range(d) if W[i] not in Np_s1]
        if c_sv == 0:
            assert len(W_in) == 0, "c_sv==0 but W_in nonempty!"

        S_both = S_v & S_s1
        b = len(S_both)
        m2_forced = max(0, len(M2) - sum(len(Cs[j]) for j in W_out))
        b_lo = max(0, sum(len(Ls[i]) for i in W_hit) + m2_forced - 1)
        b_hi = sum(len(Ls[i]) for i in W_hit) + (0 if len(W_hit) <= 1 else min(len(M2), sum(len(Cs[i]) for i in W_hit) // 2))
        assert b_lo <= b <= b_hi, f"b={b} not in [{b_lo}, {b_hi}]"

        S_prime = S_v - S_s1
        U_new = set()
        for s in S_prime:
            for u in adj[s]:
                if u not in A_v and u not in A_s1:
                    U_new.add(u)
        B2 = A_v | A_s1 | U_new

        # Check ub2_min for W_in
        if W_in:
            r_win = len(W_in)
            c_win = sum(len(Cs[j]) for j in W_in)
            mc_win = max(len(Cs[j]) for j in W_in)
            ub2_min = max(0, sum(len(Ls[j]) for j in W_in) + max(mc_win, (c_win + r_win - 1) // r_win) - 1)
            assert len(U_s1 & B2) >= ub2_min, f"|U(s1)&B2|={len(U_s1&B2)} < {ub2_min}"

        # Check W_out U_new explosion
        union_Q_out = set()
        for i in W_out:
            union_Q_out |= Qs[i]
        rem_out = len(Np_s1) - c_sv - len(W_hit)
        assert len(U_new) >= len(union_Q_out) - rem_out
        # Check Full U_new explosion
        assert len(U_new) >= len(U_v) - rem_out - 6 * b
        s1_checks += 1

print(f"DIGON STRUCTURAL AUDIT: {checked_graphs} graphs ({digon_graphs} with digons), {qi_checks} Q_i checks, {packing_checks} packing checks, {s1_checks} s1 checks — 0 FAILURES!", flush=True)

# 2. Test Odd-n Sink-Free GENERAL DIGRAPHS WITH DIGONS at Delta^+ <= 6!
print("\n=== GENERAL DIGRAPHS WITH DIGONS AT ODD-n SINK-FREE Delta^+ <= 6 ===", flush=True)
for d in range(1, 7):
    g_by_d = {k: k + 2 for k in range(d, 7)}
    step = 0
    while True:
        tot, surv = check_digon_level(d, e=0, delta_min=d, g_by_d=g_by_d, DELTA=6)
        if not surv:
            print(f"  d={d} (step {step}, g={g_by_d[d]}): {tot} -> 0 CLOSED!", flush=True)
            break
        g_new = min(x[6] for x in surv)
        print(f"  d={d} (step {step}, g={g_by_d[d]}): {tot} -> {len(surv)} surv, g_new={g_new}", flush=True)
        if g_new <= g_by_d[d]:
            print(f"  d={d}: STALLED at {len(surv)} surv (sample: {surv[0]})", flush=True)
            break
        g_by_d[d] = g_new
        step += 1
