#!/usr/bin/env python3
"""Independent mathematical & computational audit of SQK Lane 165 (sc_589921b50a4a6f02eebe1851d1ed6b08dd606a51a92735b4ea1912f367dfcf46)."""
import random
from fractions import Fraction


def greedy_peel(n, out_adj, in_adj, seed_set, order_mode="min"):
    S = set(seed_set)
    Nplus_S = set()
    for s in S:
        Nplus_S |= out_adj[s]
    removed = S | Nplus_S
    H0 = set(range(n)) - removed
    S_init = {x for x in H0 if not (in_adj[x] & H0)}

    R = set(H0)
    Q0 = set()
    P0 = set()
    rng = random.Random(42)
    while True:
        cands = [u for u in R if not (in_adj[u] & R) and (out_adj[u] & R)]
        if not cands:
            break
        if order_mode == "min":
            u = min(cands)
        elif order_mode == "max":
            u = max(cands)
        elif order_mode == "min_dout":
            u = min(cands, key=lambda x: (len(out_adj[x] & R), x))
        elif order_mode == "max_dout":
            u = max(cands, key=lambda x: (len(out_adj[x] & R), -x))
        else:
            u = rng.choice(cands)
        Q0.add(u)
        nbrs = out_adj[u] & R
        P0 |= nbrs
        R.remove(u)
        R -= nbrs

    S_iso_all = {x for x in R if not (in_adj[x] & R)}
    for x in S_iso_all:
        assert not (out_adj[x] & R), "Non-isolated source left in final R!"
    R_sf = R - S_iso_all
    for x in R_sf:
        assert (in_adj[x] & R_sf), "R_sf is not source-free!"
    S_rem = S_iso_all & S_init
    I_cov = S_iso_all - S_init
    return {
        "H0": H0,
        "S_init": S_init,
        "Q0": Q0,
        "P0": P0,
        "S_rem": S_rem,
        "I_cov": I_cov,
        "S_iso_all": S_iso_all,
        "R_sf": R_sf,
        "Nplus_S": Nplus_S,
    }


def is_valid_qk(n, out_adj, Q):
    Q = set(Q)
    for u in Q:
        if out_adj[u] & Q:
            return False, f"not independent: arc from {u} to {out_adj[u] & Q}"
    reach1 = set(Q)
    for u in Q:
        reach1 |= out_adj[u]
    reach2 = set(reach1)
    for u in reach1:
        reach2 |= out_adj[u]
    if len(reach2) != n:
        return False, f"unreached: {set(range(n)) - reach2}"
    return True, "ok"


def find_small_qk_sub(sub_verts, out_adj):
    sub = sorted(sub_verts)
    m = len(sub)
    if m == 0:
        return set()
    idx = {v: i for i, v in enumerate(sub)}
    out_m = [0] * m
    in_m = [0] * m
    for i, v in enumerate(sub):
        for w in out_adj[v]:
            if w in idx:
                j = idx[w]
                out_m[i] |= (1 << j)
                in_m[j] |= (1 << i)
    full = (1 << m) - 1
    limit = m // 2

    rng = random.Random(12345)
    order = list(range(m))
    for _ in range(30):
        rng.shuffle(order)
        avail = full
        chosen = []
        for u in order:
            if avail & (1 << u):
                chosen.append(u)
                avail &= ~(1 << u)
                avail &= ~out_m[u]
                avail &= ~in_m[u]
        r1 = 0
        for u in chosen:
            r1 |= (1 << u) | out_m[u]
        r2 = r1
        for u in range(m):
            if r1 & (1 << u):
                r2 |= out_m[u]
        if r2 == full and len(chosen) <= limit:
            return {sub[u] for u in chosen}

    best = [None]

    def dfs(pos, chosen_mask, forbidden_mask, r1_mask, k):
        if best[0] is not None:
            return
        r2 = r1_mask
        tmp = r1_mask
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            r2 |= out_m[u]
            tmp ^= lsb
        if r2 == full:
            best[0] = chosen_mask
            return
        if k == limit:
            return
        unr = full & ~r2
        v0 = (unr & -unr).bit_length() - 1
        c1 = in_m[v0]
        c2 = 0
        tmp = c1
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            c2 |= in_m[u]
            tmp ^= lsb
        cands = ((1 << v0) | c1 | c2) & ~forbidden_mask
        while cands:
            lsb = cands & -cands
            u = lsb.bit_length() - 1
            cands ^= lsb
            dfs(pos + 1, chosen_mask | (1 << u),
                forbidden_mask | (1 << u) | out_m[u] | in_m[u],
                r1_mask | (1 << u) | out_m[u], k + 1)
            if best[0] is not None:
                return

    dfs(0, 0, 0, 0, 0)
    assert best[0] is not None, f"No QK of size <= {limit} found on {m}v subdigraph!"
    return {sub[i] for i in range(m) if best[0] & (1 << i)}


def gen_random_source_free(n, p, allow_digons=True, allow_sinks=True, rng=None):
    if rng is None:
        rng = random.Random()
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            if not allow_digons and u in out_adj[v]:
                continue
            if rng.random() < p:
                out_adj[u].add(v)
                in_adj[v].add(u)
    for v in range(n):
        if not in_adj[v]:
            cands = [u for u in range(n) if u != v and (allow_digons or u not in out_adj[v])]
            if not cands:
                cands = [u for u in range(n) if u != v]
                u = rng.choice(cands)
                out_adj[v].discard(u)
                in_adj[u].discard(v)
            else:
                u = rng.choice(cands)
            out_adj[u].add(v)
            in_adj[v].add(u)
    if not allow_sinks:
        for v in range(n):
            if not out_adj[v]:
                cands = [u for u in range(n) if u != v and (allow_digons or u not in in_adj[v])]
                u = rng.choice(cands)
                out_adj[v].add(u)
                in_adj[u].add(v)
    return out_adj, in_adj


def audit_hitcap():
    rng = random.Random(202601)
    lifts = 0
    sink_checks = 0
    for trial in range(4000):
        n = rng.choice([7, 8, 9, 10, 11, 12, 13, 14])
        p = rng.uniform(0.12, 0.35)
        allow_digons = (trial % 2 == 0)
        allow_sinks = (trial % 3 != 0)
        out_adj, in_adj = gen_random_source_free(n, p, allow_digons, allow_sinks, rng)
        for v in range(n):
            res = greedy_peel(n, out_adj, in_adj, {v}, "min")
            hit = in_adj[v] & (res["Q0"] | res["R_sf"])
            if not out_adj[v]:
                assert hit, "Sink violated Hit-Cap!"
                sink_checks += 1
            elif not hit:
                Q_R = find_small_qk_sub(res["R_sf"], out_adj)
                Q = {v} | res["Q0"] | Q_R
                ok, msg = is_valid_qk(n, out_adj, Q)
                assert ok, f"Hit-Cap lift invalid: {msg}"
                assert 2 * len(Q) <= n, f"Hit-Cap lift too big: 2*{len(Q)} > {n}"
                lifts += 1
                if lifts >= 150:
                    break
        if lifts >= 150:
            break
    assert lifts >= 150
    print(f"[PASS] Audit 1(a) 1-Seed Hit-Capability: {lifts}/150 constructive lifts (digons/sinks/odd/even) all valid with 2|Q|<=n; {sink_checks} sinks automatically hit.")


def audit_multiseed_cl():
    rng = random.Random(202602)
    lifts = 0
    c1_c2_forced = 0
    for trial in range(600):
        n = rng.choice([8, 9, 10, 11, 12, 13])
        p = rng.uniform(0.15, 0.35)
        out_adj, in_adj = gen_random_source_free(n, p, allow_digons=(trial % 2 == 0), allow_sinks=(trial % 3 != 0), rng=rng)
        S = set()
        verts = list(range(n))
        rng.shuffle(verts)
        for v in verts:
            if not (out_adj[v] & S) and not (in_adj[v] & S):
                S.add(v)
                if len(S) == rng.choice([2, 3]):
                    break
        if len(S) < 2:
            continue
        res = greedy_peel(n, out_adj, in_adj, S, "min")
        Q0, P0, S_rem, I_cov, R_sf = res["Q0"], res["P0"], res["S_rem"], res["I_cov"], res["R_sf"]
        Q_R = find_small_qk_sub(R_sf, out_adj)

        Nplus_Q0 = set()
        for u in Q0:
            Nplus_Q0 |= out_adj[u]

        def U_of(B):
            Nplus_B = set()
            for b in B:
                Nplus_B |= out_adj[b]
            cov = Nplus_B | Nplus_Q0
            return {x for x in S_rem if not (in_adj[x] & cov)}

        hit_init = set()
        for u in Q0 | Q_R:
            hit_init |= out_adj[u]
        B = S - hit_init
        U = set()
        while True:
            U_cur = U_of(B)
            new_u = U_cur - U
            if not new_u:
                break
            U |= new_u
            for x in new_u:
                B -= out_adj[x]

        assert U == U_of(B), "Fixed point failed U == U(B)!"
        Nplus_U = set()
        for x in U:
            Nplus_U |= out_adj[x]
        assert not (Nplus_U & B), "C1 violated at fixed point!"
        assert not (B & Nplus_Q0), "C2a violated!"
        reach_SB = set(Nplus_Q0) | Nplus_U
        for r in R_sf:
            reach_SB |= out_adj[r]
        assert (S - B) <= reach_SB, "C2b violated!"

        Q = Q0 | Q_R | B | U
        ok, msg = is_valid_qk(n, out_adj, Q)
        assert ok, f"Multi-Seed CL lift invalid: {msg}"
        rhs = 2 * (len(B) + len(U)) - len(S) - len(res["Nplus_S"]) - (len(P0) - len(Q0)) - len(S_rem) - len(I_cov)
        assert 2 * len(Q) - n <= rhs
        lifts += 1

        S_list = sorted(S)
        max_rhs = -10**9
        for mask in range(1 << len(S_list)):
            Bp = {S_list[i] for i in range(len(S_list)) if mask & (1 << i)}
            Up = U_of(Bp)
            Nplus_Up = set()
            for x in Up:
                Nplus_Up |= out_adj[x]
            if Nplus_Up & Bp:
                continue
            if Bp & Nplus_Q0:
                continue
            reach_p = set(Nplus_Q0) | Nplus_Up
            for r in R_sf:
                reach_p |= out_adj[r]
            if not ((S - Bp) <= reach_p):
                continue
            val = 2 * (len(Bp) + len(Up)) - len(S) - len(res["Nplus_S"]) - (len(P0) - len(Q0)) - len(S_rem) - len(I_cov)
            if val > max_rhs:
                max_rhs = val
        if max_rhs <= 0:
            assert 2 * len(Q) <= n, f"C1/C2 bound <= 0 ({max_rhs}) yet 2|Q|={2*len(Q)} > {n}!"
            c1_c2_forced += 1
        if lifts >= 200:
            break
    assert lifts >= 200
    print(f"[PASS] Audit 1(b) Universal Multi-Seed CL Repair: {lifts}/200 fixed-point lifts all valid (100% C1/C2 exact); {c1_c2_forced} forced 2|Q|<=n.")


def audit_cleandom_and_thms():
    rng = random.Random(202603)
    counts = {"A": 0, "B": 0, "C": 0}
    icov_only = 0
    for trial in range(5000):
        n = rng.choice([7, 8, 9, 10, 11, 12])
        p = rng.uniform(0.14, 0.35)
        out_adj, in_adj = gen_random_source_free(n, p, allow_digons=(trial % 2 == 0), allow_sinks=(trial % 3 != 0), rng=rng)
        for v in range(n):
            if not out_adj[v]:
                continue
            res = greedy_peel(n, out_adj, in_adj, {v}, "min")
            S_all = res["S_iso_all"]
            cov_all = set()
            for x in S_all:
                cov_all |= out_adj[x]
            if not (out_adj[v] <= cov_all):
                continue
            cov_rem = set()
            for x in res["S_rem"]:
                cov_rem |= out_adj[x]
            if not (out_adj[v] <= cov_rem):
                icov_only += 1
            A = set()
            uncov = set(out_adj[v])
            for x in sorted(S_all):
                if out_adj[x] & uncov:
                    A.add(x)
                    uncov -= out_adj[x]
            for x in list(A):
                cov_wo = set()
                for y in A - {x}:
                    cov_wo |= out_adj[y]
                if out_adj[v] <= cov_wo:
                    A.remove(x)
            assert len(A) <= len(out_adj[v])
            base = A | res["Q0"]
            r1 = set(base)
            for u in base:
                r1 |= out_adj[u]
            r2 = set(r1)
            for u in r1:
                r2 |= out_adj[u]
            if v in r2:
                Q_R = find_small_qk_sub(res["R_sf"], out_adj)
                Q = base | Q_R
                case = "A"
            elif not (in_adj[v] & res["R_sf"]):
                Q_R = find_small_qk_sub(res["R_sf"], out_adj)
                Q = {v} | res["Q0"] | Q_R
                case = "B"
            else:
                Q_p = find_small_qk_sub(res["R_sf"] | {v}, out_adj)
                Q = base | Q_p
                case = "C"
            ok, msg = is_valid_qk(n, out_adj, Q)
            assert ok, f"Clean-Dom Case {case} invalid: {msg}"
            assert 2 * len(Q) <= n, f"Clean-Dom Case {case} too big: 2*{len(Q)} > {n}"
            counts[case] += 1
            if sum(counts.values()) >= 120:
                break
        if sum(counts.values()) >= 120:
            break
    assert sum(counts.values()) >= 120

    def max_antichain_no_v(k):
        subsets = [mask for mask in range(1, 1 << (k + 1)) if mask != (1 << k)]
        best = 0
        def bt(i, chosen):
            nonlocal best
            if len(chosen) + (len(subsets) - i) <= best:
                return
            if i == len(subsets):
                best = max(best, len(chosen))
                return
            m = subsets[i]
            if all((m & c) != m and (m & c) != c for c in chosen):
                bt(i + 1, chosen + [m])
            bt(i + 1, chosen)
        bt(0, [])
        return best

    assert max_antichain_no_v(0) == 0
    assert max_antichain_no_v(1) == 1
    assert max_antichain_no_v(2) == 3
    assert max_antichain_no_v(3) == 6
    print(f"[PASS] Audit 1(c) True S_iso_all-Clean-Dom: 120/120 lifts valid (cases={counts}, I_cov-only={icov_only}); Sperner max_antichain(|P0|=0,1,2,3)=(0,1,3,6) => |P0|>=3 forced.")


if __name__ == "__main__":
    audit_hitcap()
    audit_multiseed_cl()
    audit_cleandom_and_thms()
    print("ALL LANE 165 AUDIT CHECKS PASSED.")
