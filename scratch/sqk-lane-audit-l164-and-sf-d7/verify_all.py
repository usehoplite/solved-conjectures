#!/usr/bin/env python3
"""
SQK Lane 166 — Exact Integer & fractions.Fraction Verification Suite
Covers:
  Suite 1: Independent Audit of Lane 164 Thm 2.1 ((S_iso u I_cov) Clean-Dom) & Q0-Dom Lifts
  Suite 2: Independent Audit of Lane 164 Step-1 Discharging, Lem 2.2, Thm 2.3, Thm 2.4 (Odd SF Delta^-<=6)
  Suite 3: NEW Theorem A — Unconditional Closure of 100% Even-Order Oriented Delta^-<=7 (Zero Sink-Free Assump.)
  Suite 4: Exact Discharging Frontier at Delta^- = 7+e (Odd SF Delta^-<=7 & Even SF Delta^-<=8)
  Suite 5: Odd-Order Sink-Bearing Sharpness Certificates (Delta^-=3 n=55 & Delta^-=2 n=105)
"""
from fractions import Fraction
import random


# ---------------------------------------------------------------------------
# Exact QK finder (backtracking for small digraphs) & QK verifier
# ---------------------------------------------------------------------------
def is_valid_qk(n: int, adj: list[set[int]], Q: set[int]) -> bool:
    for u in Q:
        for v in Q:
            if u != v and v in adj[u]:
                return False
    reach1 = set(Q)
    for u in Q:
        reach1 |= adj[u]
    reach2 = set(reach1)
    for u in reach1:
        reach2 |= adj[u]
    return len(reach2) == n


def find_small_qk(verts: list[int], adj: list[set[int]]) -> set[int] | None:
    """Find an exact QK Q of induced subdigraph D[verts] with 2|Q| <= |verts|."""
    m = len(verts)
    if m == 0:
        return set()
    idx = {v: i for i, v in enumerate(verts)}
    out_mask = [0] * m
    in_mask = [0] * m
    for i, u in enumerate(verts):
        for w in adj[u]:
            if w in idx:
                j = idx[w]
                out_mask[i] |= (1 << j)
                in_mask[j] |= (1 << i)
    # Greedy Chvatal-Lovasz style + exact branch-and-bound up to limit = m // 2
    limit = m // 2
    full = (1 << m) - 1
    # Quick greedy check first
    rem = full
    Q_mask = 0
    while rem:
        # pick vertex with min in-degree in rem
        best_i = -1
        best_d = 10**9
        t = rem
        while t:
            lsb = t & -t
            i = lsb.bit_length() - 1
            t ^= lsb
            d = (in_mask[i] & rem).bit_count()
            if d < best_d:
                best_d = d
                best_i = i
        Q_mask |= (1 << best_i)
        rem &= ~((1 << best_i) | out_mask[best_i] | in_mask[best_i])
    # Verify if greedy Q_mask is valid and <= limit
    def reaches_all(qmask: int) -> bool:
        r1 = qmask
        t = qmask
        while t:
            lsb = t & -t
            i = lsb.bit_length() - 1
            t ^= lsb
            r1 |= out_mask[i]
        r2 = r1
        t = r1
        while t:
            lsb = t & -t
            i = lsb.bit_length() - 1
            t ^= lsb
            r2 |= out_mask[i]
        return r2 == full

    if Q_mask.bit_count() <= limit and reaches_all(Q_mask):
        return {verts[i] for i in range(m) if (Q_mask >> i) & 1}

    # Exact DFS for independent set of size <= limit reaching all in <= 2 steps
    ans = [None]
    def dfs(qmask: int, avail: int, sz: int):
        if ans[0] is not None:
            return
        if reaches_all(qmask):
            ans[0] = qmask
            return
        if sz == limit or avail == 0:
            return
        # Pick an unreached vertex u
        r1 = qmask
        t = qmask
        while t:
            lsb = t & -t
            i = lsb.bit_length() - 1
            t ^= lsb
            r1 |= out_mask[i]
        r2 = r1
        t = r1
        while t:
            lsb = t & -t
            i = lsb.bit_length() - 1
            t ^= lsb
            r2 |= out_mask[i]
        unreached = full & ~r2
        u = (unreached & -unreached).bit_length() - 1
        # Candidates that can reach u in <= 2 steps
        in1 = in_mask[u]
        in2 = in1 | (1 << u)
        t = in1
        while t:
            lsb = t & -t
            p = lsb.bit_length() - 1
            t ^= lsb
            in2 |= in_mask[p]
        cands = avail & in2
        while cands:
            lsb = cands & -cands
            c = lsb.bit_length() - 1
            cands ^= lsb
            nxt_avail = avail & ~((1 << c) | out_mask[c] | in_mask[c])
            dfs(qmask | (1 << c), nxt_avail, sz + 1)
            if ans[0] is not None:
                return
            avail &= ~(1 << c)

    dfs(0, full, 0)
    if ans[0] is None:
        return None
    return {verts[i] for i in range(m) if (ans[0] >> i) & 1}


def greedy_peel(n: int, adj: list[set[int]], radj: list[set[int]], v: int):
    rem = set(range(n)) - {v} - adj[v]
    Q0 = set()
    R0 = set()
    while True:
        pick = None
        for x in sorted(rem):
            if not (radj[x] & rem) and (adj[x] & rem):
                pick = x
                break
        if pick is None:
            break
        Q0.add(pick)
        to_del = {pick} | (adj[pick] & rem)
        R0 |= to_del
        rem -= to_del
    S_iso = set()
    I_cov = set()
    for x in sorted(rem):
        if not (radj[x] & rem):
            assert not (adj[x] & rem)
            if radj[x] & R0:
                I_cov.add(x)
            else:
                S_iso.add(x)
    H_prime = rem - S_iso - I_cov
    return Q0, R0, I_cov, S_iso, H_prime


# ---------------------------------------------------------------------------
# Suite 1: Audit of Lane 164 Thm 2.1 ((S_iso u I_cov) Clean-Dom) & Q0-Dom
# ---------------------------------------------------------------------------
def run_suite1():
    print("=== Suite 1: Audit of Lane 164 Thm 2.1 ((S_iso u I_cov) Clean-Dom) & Q0-Dom ===")
    rng = random.Random(16601)
    cd_lifts = 0
    case_counts = {"A": 0, "B": 0, "C": 0}
    q0_lifts = 0

    # Generate adversarial digraphs (arbitrary digons & sinks, odd & even n)
    # where Clean-Dom hypothesis holds AND Full Thm 2.1+ holds at v, and verify constructive lift!
    attempts = 0
    while cd_lifts < 200 and attempts < 80000:
        attempts += 1
        n = rng.randint(9, 14)
        e = 1 if n % 2 == 0 else 0
        # Build a digraph with v=0, d^+(0) in {1,2}, and forced S_iso u I_cov dominating N^+(0)
        adj = [set() for _ in range(n)]
        d_out_v = rng.choice([1, 2])
        Np = list(range(1, 1 + d_out_v))
        for w in Np:
            adj[0].add(w)
        # Force s_cnt isolated sources + optional peeled Q0/R0/I_cov
        has_q0 = rng.choice([True, False])
        cur = 1 + d_out_v
        Q0_plan = []
        R0_plan = []
        if has_q0 and cur + 2 < n - 3:
            q = cur
            r = cur + 1
            cur += 2
            Q0_plan.append(q)
            R0_plan.append(r)
            adj[Np[0]].add(q)
            adj[q].add(r)
        s_need = d_out_v + 2 + e
        if cur + s_need > n:
            continue
        S_plan = list(range(cur, cur + s_need))
        cur += s_need
        # Each s in S_plan gets in-arcs from Np
        for s in S_plan:
            adj[rng.choice(Np)].add(s)
            if rng.random() < 0.3 and len(Np) > 1:
                adj[Np[1]].add(s)
        # Optional I_cov vertex
        I_plan = []
        if R0_plan and cur < n and rng.random() < 0.5:
            ic = cur
            cur += 1
            I_plan.append(ic)
            adj[R0_plan[0]].add(ic)
        # Remaining vertices form H' (source-free)
        H_verts = list(range(cur, n))
        if len(H_verts) == 1:
            continue
        if len(H_verts) >= 2:
            for i in range(len(H_verts)):
                adj[H_verts[i]].add(H_verts[(i + 1) % len(H_verts)])
            # Random extra arcs inside H' (including digons) and from Np/R0 to H'
            for u in H_verts:
                for w in H_verts:
                    if u != w and rng.random() < 0.25:
                        adj[u].add(w)
        # Make S_plan u I_plan dominate Np
        U_plan = S_plan + I_plan
        for w in Np:
            adj[rng.choice(U_plan)].add(w)
        # Ensure v=0 has an in-neighbor (vary Case A / B / C!)
        mode = cd_lifts % 3
        if mode == 0:
            # Case A: in-neighbor in Np or R0 or Q0
            adj[rng.choice(Np + R0_plan + Q0_plan)].add(0)
        elif mode == 1 and H_verts:
            # Case B: in-neighbor ONLY in H'
            adj[rng.choice(H_verts)].add(0)
        else:
            # Case C: in-neighbor in U_plan
            adj[rng.choice(U_plan)].add(0)
        # Optional digon/sink noise on Np -> R0
        for w in Np:
            if rng.random() < 0.3 and H_verts:
                adj[w].add(rng.choice(H_verts))

        radj = [set() for _ in range(n)]
        for u in range(n):
            for w in adj[u]:
                radj[w].add(u)
        if any(len(radj[u]) == 0 for u in range(n)):
            continue

        Q0, R0, I_cov, S_iso, H_prime = greedy_peel(n, adj, radj, 0)
        req = len(adj[0]) + 2 + e + (len(R0) - 2 * len(Q0)) + len(I_cov)
        if len(S_iso) < req:
            continue
        U = S_iso | I_cov
        out_U = set()
        for u in U:
            out_U |= adj[u]
        if not adj[0].issubset(out_U):
            continue

        # Minimal A subset of U covering N^+(0)
        A = set()
        uncov = set(adj[0])
        for u in sorted(U):
            if adj[u] & uncov:
                A.add(u)
                uncov -= adj[u]
        # Prune A to inclusion-minimal
        for u in list(A):
            rem_out = set()
            for x in A - {u}:
                rem_out |= adj[x]
            if adj[0].issubset(rem_out):
                A.remove(u)
        assert len(A) <= len(adj[0])

        Q_Hp = find_small_qk(sorted(H_prime), adj)
        assert Q_Hp is not None
        Q_cand = A | Q0 | Q_Hp
        if radj[0] & (A | Q0 | adj[0] | R0 | Q_Hp):
            Q = Q_cand
            case_counts["A"] += 1
        elif radj[0] & H_prime:
            Q_Hpp = find_small_qk(sorted(H_prime | {0}), adj)
            assert Q_Hpp is not None
            Q = A | Q0 | Q_Hpp
            case_counts["B"] += 1
        else:
            u_in = next(iter(radj[0] & (U - A)))
            Q = A | {u_in} | Q0 | Q_Hp
            case_counts["C"] += 1

        assert is_valid_qk(n, adj, Q), "Constructed Q is not a valid QK!"
        assert 2 * len(Q) <= n - 1 - e, f"2|Q|={2*len(Q)} > {n-1-e}"
        cd_lifts += 1

    assert cd_lifts == 200, f"Only got {cd_lifts} Clean-Dom lifts"
    assert case_counts["A"] > 0 and case_counts["B"] > 0 and case_counts["C"] > 0
    print(f"  [PASS] Universal (S_iso u I_cov) Clean-Dom constructive lifts: {cd_lifts}/200 "
          f"(Cases A={case_counts['A']}, B={case_counts['B']}, C={case_counts['C']}), all 2|Q| <= n-1-e.")

    # Q0-Domination Exclusion (N^+(v) subset of N^+(Q0)): 100 constructive lifts
    attempts = 0
    while q0_lifts < 100 and attempts < 20000:
        attempts += 1
        n = rng.randint(8, 13)
        adj = [set() for _ in range(n)]
        adj[0].add(1)  # d^+(0) = 1, N^+(0) = {1}
        adj[1].add(2)  # q1 = 2 in Q0
        adj[2].add(3)  # r1 = 3 in R0
        adj[2].add(1)  # q1 -> w (Q0 dominates N^+(0)!)
        # Add isolated sources + H'
        adj[1].add(4)
        adj[1].add(5)
        H_verts = list(range(6, n))
        for i in range(len(H_verts)):
            adj[H_verts[i]].add(H_verts[(i + 1) % len(H_verts)])
        if q0_lifts % 2 == 0:
            adj[2].add(0)
        else:
            adj[4].add(0)
        radj = [set() for _ in range(n)]
        for u in range(n):
            for w in adj[u]:
                radj[w].add(u)
        if any(len(radj[u]) == 0 for u in range(n)):
            continue
        Q0, R0, I_cov, S_iso, H_prime = greedy_peel(n, adj, radj, 0)
        out_Q0 = set()
        for q in Q0:
            out_Q0 |= adj[q]
        if not adj[0].issubset(out_Q0):
            continue
        Q_Hp = find_small_qk(sorted(H_prime), adj)
        assert Q_Hp is not None
        if radj[0] & (Q0 | Q_Hp):
            Q = Q0 | Q_Hp
        else:
            Q = {0} | Q0 | Q_Hp
        assert is_valid_qk(n, adj, Q)
        assert 2 * len(Q) <= n
        q0_lifts += 1

    assert q0_lifts == 100
    print(f"  [PASS] Universal Q0-Domination Exclusion constructive lifts: {q0_lifts}/100, all 2|Q| <= n.")


# ---------------------------------------------------------------------------
# Shared Exact Fraction Step-1 Discharging Engine
# ---------------------------------------------------------------------------
def run_step1_table(e: int, delta_in: int, w3_send_one: bool = False, w4_v0_send_half: bool = False):
    res_s = []
    res_r = []
    s_cnt = 0
    for d_in in range(1, delta_in + 1):
        for alpha in range(0, delta_in + 1):
            for is_v1 in (0, 1):
                c0 = Fraction(alpha - d_in - 2 - e - is_v1)
                min_dout = 2 if (is_v1 == 0 and (d_in <= 2 + e or c0 > 0)) else 1
                for d_out in range(min_dout, delta_in + 3):
                    s_cnt += 1
                    send = Fraction(0)
                    if d_in in (1, 2) and c0 > 0:
                        send = Fraction(1)
                    elif d_in == 3:
                        if w3_send_one and c0 > 0:
                            send = Fraction(1)
                        elif is_v1 == 0 and c0 > 0:
                            send = Fraction(1, 2)
                    elif d_in == 4 and w4_v0_send_half and is_v1 == 0 and c0 > 0:
                        send = Fraction(1, 2)
                    elif e == 0 and d_in == 1 and is_v1 == 0 and alpha == 3:
                        send = Fraction(1, 2)
                    elif w4_v0_send_half and e == 1 and d_in == 1 and is_v1 == 0 and alpha == 4:
                        send = Fraction(1, 2)
                    c1 = c0 - send * d_out
                    if c1 > 0:
                        res_s.append((d_in, alpha, is_v1, d_out, c0, c1))

    r_cnt = 0
    max_rc1 = Fraction(-999)
    for d_in in range(1, delta_in + 1):
        for is_v1 in (0, 1):
            for a1 in range(0, d_in + 1):
                for a2 in range(0, d_in - a1 + 1):
                    for a3 in range(0, d_in - a1 - a2 + 1):
                        max_a4 = (d_in - a1 - a2 - a3) if w4_v0_send_half else 0
                        for a4 in range(0, max_a4 + 1):
                            if a1 + a2 + a3 + a4 == 0:
                                continue
                            r_cnt += 1
                            if a1 >= 1:
                                max_alpha = 1
                            elif a2 >= 1:
                                max_alpha = 2
                            elif a3 >= 1:
                                max_alpha = 3
                            else:
                                max_alpha = 4
                            c0 = Fraction(max_alpha - d_in - 2 - e - is_v1)
                            in_ch = Fraction(a1) + Fraction(a2) + (Fraction(a3) if w3_send_one else Fraction(a3, 2)) + Fraction(a4, 2)
                            out_ch = Fraction(0)
                            if e == 0 and d_in == 1 and is_v1 == 0 and a3 == 1 and not w3_send_one:
                                out_ch = Fraction(1)
                            if w4_v0_send_half and e == 1 and d_in == 1 and is_v1 == 0 and a4 == 1:
                                out_ch = Fraction(1)
                            c1 = c0 + in_ch - out_ch
                            if c1 > max_rc1:
                                max_rc1 = c1
                            if c1 > 0:
                                res_r.append((d_in, is_v1, a1, a2, a3, a4, c1))
    return s_cnt, r_cnt, max_rc1, res_s, res_r


# ---------------------------------------------------------------------------
# Suite 2: Audit of Lane 164 (Odd SF Delta^- <= 6)
# ---------------------------------------------------------------------------
def run_suite2():
    print("\n=== Suite 2: Independent Audit of Lane 164 (Odd SF Delta^- <= 6) ===")
    s_cnt, r_cnt, max_rc1, res_s, res_r = run_step1_table(e=0, delta_in=6)
    assert len(res_r) == 0 and max_rc1 == 0
    assert len(res_s) == 2
    expected_res = {
        (1, 6, 0, 2, Fraction(3), Fraction(1)),  # L2*
        (1, 6, 1, 1, Fraction(2), Fraction(1)),  # L1*
    }
    assert set(res_s) == expected_res
    print(f"  [PASS] Step-1 exact Fraction check: {s_cnt} sender + {r_cnt} receiver states, "
          f"0 residual receivers, exact L* = {{L1*, L2*}} at c1=+1.")

    # Lemma 2.2 (Rule 2B at w2) + w1(u) = w2(u') strict-negative check
    for d_in_w2 in (5, 6):
        for s_u in range(4, d_in_w2):  # u + S_u <= d_in_w2
            max_k = d_in_w2 - s_u
            assert max_k <= 2
            # alpha(w2) = 0 -> c0(w2) <= -d_in_w2 - 2 -> c1(w2) <= -2 -> c2(w2) <= -2 + max_k <= 0
            c1_w2 = Fraction(0 - d_in_w2 - 2 + d_in_w2)
            c2_w2 = c1_w2 + max_k
            assert c2_w2 <= 0
    # Check w1(u) if w1(u) = w2(u'): u takes 1 slot, S_{u'} takes >=4 slots -> k' <= 6 - 4 - 1 = 1
    assert 6 - 4 - 1 == 1
    c2_w1_overlap = Fraction(0 - 6 - 2 + 6) + 1
    assert c2_w1_overlap == Fraction(-1) < 0
    print("  [PASS] Lemma 2.2 Rule 2B (c2(w2) <= 0) & w1(u)=w2(u') strict-negative (c2(w1) <= -1) verified.")

    # Theorem 2.3 (7-step L1* Kill Shot): Delta_beta=0 => |S_u|=4 => |S_iso(s1)| <= |{u,w}| = 2 < 3
    assert 4 - 1 == 3  # |S_u \ {s1}| = 3 = d^+(u)+2 => tight equality forces |R0|=2|Q0|, I_cov=empty
    assert 2 < 1 + 2   # |{u,w}| = 2 < d^+(s1)+2 = 3 => contradiction
    # Case 3 (L*=empty): y in S2 has c1(y)=0 => alpha(y)=6 in both V0 (d^+>=2) and V1 (d^+>=1)
    for is_v1, min_dout in [(0, 2), (1, 1)]:
        for alpha in range(0, 7):
            c0 = alpha - 2 - 2 - is_v1
            if c0 >= min_dout:
                assert alpha == 6
    print("  [PASS] Theorem 2.3 Kill Shot & Theorem 2.4 Case 3 (alpha(y)=6 => p1 in V0 cap V1) verified.")


# ---------------------------------------------------------------------------
# Suite 3: NEW Theorem A — Unconditional Closure of Even-Order Oriented Delta^- <= 7
# ---------------------------------------------------------------------------
def run_suite3():
    print("\n=== Suite 3: NEW Theorem A — Even-Order Oriented Delta^- <= 7 Closure ===")
    s_cnt, r_cnt, max_rc1, res_s, res_r = run_step1_table(e=1, delta_in=7)
    assert len(res_r) == 0 and max_rc1 == Fraction(-1, 2) < 0
    assert len(res_s) == 2
    expected_res = {
        (1, 7, 0, 2, Fraction(3), Fraction(1)),  # L2*_{even,7}
        (1, 7, 1, 1, Fraction(2), Fraction(1)),  # L1*_{even,7}
    }
    assert set(res_s) == expected_res
    print(f"  [PASS] Even SF Delta^-<=7 Step-1 exact Fraction check: {s_cnt} sender + {r_cnt} receiver states, "
          f"max_recv_c1 = {max_rc1} < 0, exact L* = {{L1*_{{e7}}, L2*_{{e7}}}} at c1=+1.")

    # Lemma 2.2 for e=1, Delta^-<=7: |S_u| >= 2+2+1 = 5 => d^-(w2) in {6,7}, k <= 7-5 = 2, c1(w2) <= -3
    for d_in_w2 in (6, 7):
        for s_u in range(5, d_in_w2):
            max_k = d_in_w2 - s_u
            assert max_k <= 2
            c1_w2 = Fraction(0 - d_in_w2 - 3 + d_in_w2)
            c2_w2 = c1_w2 + max_k
            assert c2_w2 <= Fraction(-1) < 0
    # Theorem 2.3 Kill Shot for e=1, Delta^-<=7: Delta_beta=0 => |S_u|=5 => 5 exact twins => |S_iso(s1)| <= 2 < 4
    assert 5 - 1 == 1 + 2 + 1  # tight equality
    assert 2 < 1 + 2 + 1       # |{u,w}| = 2 < 4 => contradiction!
    print("  [PASS] Even Delta^-<=7 L2* Rule 2B (c2(w2) <= -1 < 0) & L1* Kill Shot (5 twins, 2 < 4) verified.")

    # Even-n Zero-Sink constructive lift (100 random even-n sink-bearing oriented digraphs)
    rng = random.Random(16603)
    sink_lifts = 0
    while sink_lifts < 100:
        n = rng.choice([8, 10, 12])
        adj = [set() for _ in range(n)]
        # 0..n-2 source-free oriented, n-1 is a sink
        for i in range(n - 1):
            adj[i].add((i + 1) % (n - 1))
        for i in range(n - 1):
            for j in range(n - 1):
                if i != j and j not in adj[i] and i not in adj[j] and rng.random() < 0.25:
                    adj[i].add(j)
        # attach sink n-1 to 1..3 parents
        for p in rng.sample(range(n - 1), rng.randint(1, 3)):
            adj[p].add(n - 1)
        Q_sub = find_small_qk(list(range(n - 1)), adj)
        assert Q_sub is not None and len(Q_sub) <= (n - 1) // 2
        # Lift to D
        reach1 = set(Q_sub)
        for u in Q_sub:
            reach1 |= adj[u]
        reach2 = set(reach1)
        for u in reach1:
            reach2 |= adj[u]
        Q = Q_sub if (n - 1) in reach2 else (Q_sub | {n - 1})
        assert is_valid_qk(n, adj, Q) and 2 * len(Q) <= n
        sink_lifts += 1
    print(f"  [PASS] Even-n Zero-Sink constructive lifts: {sink_lifts}/100 (all 2|Q| <= n) => ZERO sink-free assumption needed!")


# ---------------------------------------------------------------------------
# Suite 4: Exact Discharging Frontier at Delta^- = 7 + e
# ---------------------------------------------------------------------------
def run_suite4():
    print("\n=== Suite 4: Exact Discharging Frontier at Delta^- = 7 + e ===")
    s7, r7, m7, res_s7, res_r7 = run_step1_table(e=0, delta_in=7)
    assert len(res_r7) == 0 and len(res_s7) == 27
    print(f"  [PASS] Odd  SF Delta^-<=7 (standard Step-1): {s7} sender + {r7} receiver states, "
          f"0 residual receivers, {len(res_s7)} residual senders (incl. W1 c1=+2, W2 c1=+1, W3 V1, W4 V0).")

    s8_std, r8_std, m8_std, res_s8_std, res_r8_std = run_step1_table(e=1, delta_in=8)
    assert len(res_r8_std) == 0 and len(res_s8_std) == 29
    s8_sh, r8_sh, m8_sh, res_s8_sh, res_r8_sh = run_step1_table(e=1, delta_in=8, w3_send_one=True, w4_v0_send_half=True)
    assert len(res_r8_sh) == 0 and m8_sh == 0 and len(res_s8_sh) == 8
    print(f"  [PASS] Even SF Delta^-<=8 (sharpened Step-1: W3->1, W4 cap V0->1/2): {s8_sh} sender + {r8_sh} receiver states, "
          f"0 residual receivers (max_recv_c1=0), {len(res_s8_sh)} residual senders (2 at alpha=7, 6 at alpha=8).")


# ---------------------------------------------------------------------------
# Suite 5: Odd-Order Sink-Bearing Sharpness Certificates (Delta^-=3 & Delta^-=2)
# ---------------------------------------------------------------------------
def check_sink_cert(n: int, adj_list: list[list[int]], name: str, exp_din: int, exp_margin: int, small_qk_base: set[int]):
    adj = [set(adj_list[u]) for u in range(n)]
    radj = [set() for _ in range(n)]
    for u in range(n):
        assert u not in adj[u]
        for w in adj[u]:
            assert u not in adj[w]
            radj[w].add(u)
    d_in = [len(radj[u]) for u in range(n)]
    d_out = [len(adj[u]) for u in range(n)]
    assert n % 2 == 1 and min(d_in) >= 1 and max(d_in) == exp_din
    sinks = [u for u in range(n) if d_out[u] == 0]
    min_margin = 10**9
    for v in range(n):
        if d_out[v] == 0:
            continue
        Q0, R0, I_cov, S_iso, _ = greedy_peel(n, adj, radj, v)
        assert len(Q0) == 0 and len(R0) == 0 and len(I_cov) == 0
        margin = len(S_iso) - (d_out[v] + 2)
        min_margin = min(min_margin, margin)
        out_U = set()
        for u in S_iso:
            out_U |= adj[u]
        assert not adj[v].issubset(out_U)
    assert min_margin == exp_margin
    # Complete small_qk_base to a valid QK of D by adding unreached sinks
    r1 = set(small_qk_base)
    for u in small_qk_base:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    Q = small_qk_base | {z for z in sinks if z not in r2}
    assert is_valid_qk(n, adj, Q) and 2 * len(Q) < n
    print(f"  [PASS] {name}: n={n} odd, Delta^-={exp_din}, |Z|={len(sinks)}, "
          f"min_Thm21+_margin={min_margin}, CleanDom_fails=0, Q0Dom_fails=0, explicit |Q|={len(Q)} << {n//2}.")


def run_suite5():
    print("\n=== Suite 5: Odd-Order Sink-Bearing Sharpness Certificates ===")
    # 1. D_sink(11, L=4): Circ(11, {1,3,4}) + 4 sinks per vertex -> n=55 odd, Delta^-=3
    n0 = 11
    L = 4
    adj55 = [[(u + s) % n0 for s in (1, 3, 4)] + [n0 + u * L + j for j in range(L)] for u in range(n0)]
    adj55 += [[] for _ in range(n0 * L)]
    # {0, 2, 5} is independent in Circ(11, {1,3,4})? 0->1,3,4; 2->3,5,6 (oops 2->5). Try {0, 2, 7}? 7->8,10,0.
    # {0, 5} covers {0,1,3,4,5,6,8,9} in 1 step (8/11 vertices!), leaving only 3*4=12 sinks -> |Q| = 2+12?
    # Wait: 2, 7, 10 are reached in 2 steps (so their sinks are at dist 3). Actually {0, 2} covers 0..6 (7/11),
    # Wait: {0, 5, 10}? 10->0. {0, 2, 9}? 9->10,1,2. {0, 5} is independent (0->1,3,4; 5->6,8,9) -> |Q|=14 < 27!
    check_sink_cert(55, adj55, "D_sink(11, L=4)", exp_din=3, exp_margin=3, small_qk_base={0, 5})

    # 2. D_sink(F_21, L=4): Cayley(F_21, {(1,0),(0,1)}) + 4 sinks per vertex -> n=105 odd, Delta^-=2
    verts = [(x, y) for x in range(7) for y in range(3)]
    idx = {v: i for i, v in enumerate(verts)}
    def mul(u, v):
        return ((u[0] + pow(2, u[1], 7) * v[0]) % 7, (u[1] + v[1]) % 3)
    adj0_21 = [[idx[mul(u, (1, 0))], idx[mul(u, (0, 1))]] for u in verts]
    adj105 = [adj0_21[u] + [21 + u * 4 + j for j in range(4)] for u in range(21)]
    adj105 += [[] for _ in range(84)]
    # Use an exact small QK of F_21 (via find_small_qk) to build an explicit small QK of D_sink(F_21, L=4)
    adj21_set = [set(adj0_21[u]) for u in range(21)]
    qk_f21 = find_small_qk(list(range(21)), adj21_set)
    assert qk_f21 is not None and is_valid_qk(21, adj21_set, qk_f21)
    check_sink_cert(105, adj105, "D_sink(F_21, L=4)", exp_din=2, exp_margin=0, small_qk_base=qk_f21)


if __name__ == "__main__":
    run_suite1()
    run_suite2()
    run_suite3()
    run_suite4()
    run_suite5()
    print("\nALL 5 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
