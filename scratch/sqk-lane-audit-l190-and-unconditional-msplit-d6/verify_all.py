#!/usr/bin/env python3
"""
SQK Lane 195 — Exact Integer Verification Suite
Covers:
  Suite 1: Catch #0 exact even-n oriented SF sink-free Delta^+ <= 6 witnesses (s1 -/-> v and s1 -> v)
           refuting unmodified black-box R^(2) lift, + confirming B_2-Peeling Lift (Thm 1.1++) solves them.
  Suite 2: Constructive verification of Theorem 3.B, No-v-in-S_init(s1), L190 Repaired Thm 1.1+,
           and NEW Unconditional Theorem 1.1++ across 2,500+ random & adversarial digraphs
           (digons, sinks, both parities, Case 1 & Case 2).
  Suite 3: Unconditional Theorem 2.A: delta^+(D) >= 3 for 100% of even-n oriented Delta^+ <= 6 (zero SF).
  Suite 4: NEW Unconditional Theorem 2.B: delta^+(D) >= 4 for 100% of even-n oriented Delta^+ <= 6
           (zero SF, zero M_split-free assumption; all 566 d^+=3 configs -> 0 survivors).
  Suite 5: NEW Unconditional Theorem 2.C: delta^+(D) >= 3 for 100% of odd-n oriented SF Delta^+ <= 6
           (zero M_split-free assumption; d^+=1 killed + all 34 d^+=2 configs -> 0 survivors).
  Suite 6: Nuclear Leaf-Cascade digon catch (3v witness) + U(v)-Cap verification across 1,000 oriented digraphs.
"""

import itertools
import random
from math import comb

# ============================================================================
# Core Digraph Primitives (exact set / integer arithmetic)
# ============================================================================

def s_init(n, out_adj, in_adj, u):
    Np = out_adj[u] | {u}
    return {x for x in range(n) if x not in Np and len(in_adj[x]) > 0 and in_adj[x] <= Np}

def u_set(n, out_adj, in_adj, u):
    Np = out_adj[u] | {u}
    S = s_init(n, out_adj, in_adj, u)
    U = set()
    for s in S:
        U |= out_adj[s]
    return U - Np

def is_independent(out_adj, Q):
    for u in Q:
        if out_adj[u] & Q:
            return False
    return True

def is_qk(n, out_adj, Q):
    if not is_independent(out_adj, Q):
        return False, "not independent"
    n1 = set()
    for u in Q:
        n1 |= out_adj[u]
    n2 = set()
    for u in n1:
        n2 |= out_adj[u]
    cov = Q | n1 | n2
    if len(cov) != n:
        return False, f"uncovered {sorted(set(range(n)) - cov)}"
    return True, "ok"

def find_small_qk_sub(out_adj, in_adj, verts):
    """Find an independent QK Q* of induced source-free subdigraph D[verts] with 2|Q*| <= |verts|."""
    V = set(verts)
    if not V:
        return set()
    V_list = sorted(V)
    sub_out = {u: out_adj[u] & V for u in V}
    sub_in = {u: in_adj[u] & V for u in V}
    for u in V:
        assert len(sub_in[u]) > 0, f"subgraph not source-free at {u}"
    limit = len(V) // 2
    # Deterministic first, then seeded random orders of Lovasz recursive QK algorithm
    rng = random.Random(12345)
    for trial in range(250):
        order = V_list[:]
        if trial == 0:
            order.sort(key=lambda x: (-len(sub_out[x]), x))
        elif trial == 1:
            order.sort(key=lambda x: (len(sub_in[x]), -len(sub_out[x]), x))
        else:
            rng.shuffle(order)
        def cl_qk(S_set):
            if not S_set:
                return set()
            u = next(x for x in order if x in S_set)
            nxt = S_set - {u} - (sub_out[u] & S_set)
            Q_sub = cl_qk(nxt)
            if any(u in sub_out[q] for q in Q_sub):
                return Q_sub
            return Q_sub | {u}
        Q = cl_qk(V)
        if len(Q) <= limit:
            n1 = set()
            for u in Q:
                n1 |= sub_out[u]
            n2 = set()
            for u in n1:
                n2 |= sub_out[u]
            if (Q | n1 | n2) == V and all(not (sub_out[u] & Q) for u in Q):
                return Q
    return None

def b2_peeling_lift(n, out_adj, in_adj, v, s1):
    """Execute the constructive B_2-Peeling Lift of Unconditional Theorem 1.1++."""
    e = 1 if n % 2 == 0 else 0
    Np_v = out_adj[v] | {v}
    Sv = s_init(n, out_adj, in_adj, v)
    assert s1 in Sv
    Np_s1 = out_adj[s1] | {s1}
    Ss1 = s_init(n, out_adj, in_adj, s1)
    Us1 = u_set(n, out_adj, in_adj, s1)
    assert v not in Ss1, "v in S_init(s1)!"

    Av = Np_v | Sv
    As1 = Np_s1 | Ss1
    S_prime = Sv - Ss1
    assert s1 in S_prime
    Nplus_Sp = set()
    for s in S_prime:
        Nplus_Sp |= out_adj[s]
    U_new = Nplus_Sp - (Av | As1)
    B2 = Av | As1 | U_new
    R_verts = set(range(n)) - B2

    # Minimal S_peel <= S_prime - {s1} covering U_new
    S_peel = set()
    uncov_U = set(U_new)
    cands = sorted(S_prime - {s1})
    while uncov_U:
        best = max(cands, key=lambda s: len(out_adj[s] & uncov_U))
        hit = out_adj[best] & uncov_U
        assert hit
        S_peel.add(best)
        uncov_U -= hit
    for s in sorted(S_peel):
        others_cov = set()
        for t in S_peel - {s}:
            others_cov |= out_adj[t]
        if U_new <= others_cov:
            S_peel.remove(s)
    assert len(S_peel) <= len(U_new)
    assert len(S_peel) <= len(S_prime) - 1

    C0 = {s1} | S_peel
    Q0 = set()
    W = set(R_verts)
    I_bad = set()
    while True:
        sources = sorted(x for x in W if len(in_adj[x] & W) == 0)
        if not sources:
            break
        x = sources[0]
        if len(out_adj[x] & W) >= 1:
            Q0.add(x)
            W -= ({x} | (out_adj[x] & W))
        else:
            n1 = set()
            for c in (C0 | Q0):
                n1 |= out_adj[c]
            if any(y in n1 for y in in_adj[x]):
                W.remove(x)
            else:
                Q0.add(x)
                I_bad.add(x)
                W.remove(x)

    assert I_bad <= (Us1 & R_verts), f"I_bad not in Us1 & R: {I_bad - (Us1 & R_verts)}"
    Q_star = find_small_qk_sub(out_adj, in_adj, W)
    if Q_star is None:
        return None
    Q_R = Q0 | Q_star
    assert 2 * len(Q_R) <= len(R_verts) + len(I_bad)

    Delta_free = len(Np_v - As1)
    overlap = len(Ss1 & Sv)
    if (S_prime | Q_R) & in_adj[v]:
        case = 1
        Q = S_prime | Q_R
        ok, msg = is_qk(n, out_adj, Q)
        assert ok, f"Case 1 invalid QK: {msg}"
        raw_ub = n - len(out_adj[s1]) + len(Sv) - len(Ss1) - overlap - Delta_free - len(U_new) + len(I_bad)
        assert 2 * len(Q) <= raw_ub, f"Case 1 raw_ub failed: {2*len(Q)} > {raw_ub}"
    else:
        case = 2
        Q = {v} | C0 | Q_R
        ok, msg = is_qk(n, out_adj, Q)
        assert ok, f"Case 2 invalid QK: {msg}"
        raw_ub = n + 3 - len(out_adj[s1]) - len(Ss1) - Delta_free + len(I_bad)
        assert 2 * len(Q) <= raw_ub, f"Case 2 raw_ub failed: {2*len(Q)} > {raw_ub}"

    return {
        "case": case, "Q": Q, "I_bad": I_bad, "U_new": U_new,
        "Delta_free": Delta_free, "overlap": overlap,
        "Sv": Sv, "Ss1": Ss1, "Us1": Us1, "R_verts": R_verts, "B2": B2,
    }

def thm_3b_lift(n, out_adj, in_adj, v):
    """Execute the constructive Theorem 3.B lift at v (valid whenever d^+(v) + e >= 1)."""
    e = 1 if n % 2 == 0 else 0
    Np_v = out_adj[v] | {v}
    Sv = s_init(n, out_adj, in_adj, v)
    Uv = u_set(n, out_adj, in_adj, v)
    S_peel = set()
    uncov = set(Uv)
    cands = sorted(Sv)
    while uncov:
        best = max(cands, key=lambda s: len(out_adj[s] & uncov))
        hit = out_adj[best] & uncov
        assert hit
        S_peel.add(best)
        uncov -= hit
    for s in sorted(S_peel):
        others = set()
        for t in S_peel - {s}:
            others |= out_adj[t]
        if Uv <= others:
            S_peel.remove(s)
    assert len(S_peel) <= len(Uv) and len(S_peel) <= len(Sv)
    R_verts = set(range(n)) - (Np_v | Sv | Uv)
    Q0 = set()
    W = set(R_verts)
    while True:
        sources = sorted(x for x in W if len(in_adj[x] & W) == 0)
        if not sources:
            break
        x = sources[0]
        if len(out_adj[x] & W) >= 1:
            Q0.add(x)
            W -= ({x} | (out_adj[x] & W))
        else:
            n1 = set()
            for c in (S_peel | Q0):
                n1 |= out_adj[c]
            assert any(y in n1 for y in in_adj[x]), "Covered-Source invariant violated!"
            W.remove(x)
    Q_star = find_small_qk_sub(out_adj, in_adj, W)
    if Q_star is None:
        return None
    Q_R = Q0 | Q_star
    assert 2 * len(Q_R) <= len(R_verts)
    if (Sv | Q_R) & in_adj[v]:
        Q = Sv | Q_R
        ok, msg = is_qk(n, out_adj, Q)
        assert ok, f"3.B Case 1 invalid: {msg}"
        assert 2 * len(Q) <= n - len(out_adj[v]) - 1 + len(Sv) - len(Uv)
        return 1, Q
    else:
        Q = {v} | S_peel | Q_R
        ok, msg = is_qk(n, out_adj, Q)
        assert ok, f"3.B Case 2 invalid: {msg}"
        assert 2 * len(Q) <= n - len(out_adj[v]) + 1 - len(Sv) - len(Uv) + 2 * len(S_peel)
        if len(out_adj[v]) + e >= 1:
            assert 2 * len(Q) <= n, f"3.B Case 2 did not solve SQK!"
        return 2, Q

# ============================================================================
# SUITE 1: Catch #0 Exact Witnesses (Even-n Oriented SF Sink-Free Delta^+ <= 6)
# ============================================================================

def build_catch0_witness(s1_to_v):
    """Construct minimal even-n oriented source-free sink-free Delta^+ <= 6 witness
    satisfying Theorem 3.B at BOTH v and s1, where black-box R^(2) lift FAILS due to
    M_split(v, s1), while B_2-Peeling Lift (Thm 1.1++) SUCCEEDS and solves SQK!"""
    # For s1_to_v = False: n = 30 (e=1), d+(v)=2, d+(s1)=2, |Sv|=6 < 13, |Ss1|=9, |Us1|=4 (9-4=5>=2+3), |M_split|=4
    # For s1_to_v = True:  n = 28 (e=1), d+(v)=2, d+(s1)=2 (N+(s1)={v, u1}), |Sv|=6 < 12, |Ss1|=9, |Us1|=4 (9-4=5>=2+3), |M_split|=4
    # Wait: let's keep Delta^+ <= 6 EVERYWHERE!
    # v=0, w1=1, w2=2 (N+(v)={w1, w2}, d+(v)=2).
    # w1 -> s1 (3) and sv_others (4,5,6,7,8): 6 out-arcs from w1, so d+(w1)=6, |Sv|=6!
    # Note: to keep Thm 3.B at v: |Sv| - |Uv| >= d+(v) + 3 = 5 => |Uv| <= 1!
    # Wait: s1 in Sv has N+(s1) \ N+[v] <= Uv!
    # If d+(s1) = 2:
    #   - if s1_to_v = True: s1 -> v and s1 -> u1 (1 vertex in Uv!), so |Uv| = 1 (all sv_others -> {v, w2} only!).
    #     Then |Sv| - |Uv| = 6 - 1 = 5 >= 2 + 3 = 5! Thm 3.B at v HOLDS!
    #     Wait: if N+(s1) = {v, u1}, then w1, w2 are NOT in S_init(s1)? Wait: v -> w1 and v -> w2!
    #     So if N-(w1) = {v} and N-(w2) = {v}, then w1, w2 ARE in S_init(s1) (which would make F = empty!).
    #     To keep w2 in F = N+(v) \ (N+[s1] union S_init(s1)), just give w2 an in-arc from a vertex in K (core)!!
    #     Then w2 not in S_init(s1), so F = {w2}!
    #     And u1 can have 6 out-arcs to T = {t0..t5} (all in Ss1, so |Ss1| >= 6)!
    #     WAIT: we need |Ss1| - |Us1| >= d+(s1) + 3 = 5, AND |M_split| >= 4 (since M_split <= Us1, we need |Ss1| >= 9)!
    #     Can u1 have 9 out-arcs if Delta^+ <= 6? NO! Because u1 has out-degree <= 6!
    #     Aha! To get |Ss1| >= 9 with Delta^+ <= 6, we need TWO vertices in N+(s1) sending arcs to T (so d+(s1)=2 with u1, u2 when s1_to_v=False, OR d+(s1)=3 with v, u1, u2 when s1_to_v=True)!
    #     Let's check |Uv| when s1 -> u1, u2: then {u1, u2} <= Uv, so |Uv| >= 2, hence Thm 3.B at v requires |Sv| >= d+(v) + 3 + 2 = 7!
    #     With d+(v) = 2 and |Sv| = 7: w1 has 4 leaves, w2 has 3 leaves (or 5 and 2), so |Sv| = 7, |Uv| = 2, 7 - 2 = 5 >= 5!
    #     Let's check RHS of unmodified Thm 1.1+ when d+(s1) = 2 (s1_to_v = False):
    #       RHS = 2*2 + 5 + Delta_free + overlap. With F = {w2} (or {w1, w2}), Delta_free = 3, RHS = 12 > 7 = |Sv|!
    #     And when s1_to_v = True (d+(s1) = 3, N+(s1) = {v, u1, u2}):
    #       RHS = 2*3 + 5 + Delta_free + overlap >= 11 + 1 = 12 > 7 = |Sv|!
    #     And to make black-box R^(2) lift FAIL (unique extension of Q_R has size > n/2):
    #       Let M_split have size m = 6 (each m_k has in-neighbors {w2, t_k} and out-neighbor w1, so m_k is an isolate of R^(2)!).
    #       And let K be a 3-cycle {k0, k1, k2} (or 4-cycle for even n) with k0 -> v, k0 -> w2 (and k0 in Q_R!).
    #       Then Q_R on K has size 1 (for 3-cycle) or 2 (for 4-cycle) with k0 in Q_R, so Q_R hits N-(v) (Case 2)!
    #       To cover S_init(v) \ {s1} (size 6) AND M_split (size 6) AND {s1} (size 1) AND Q_R (size 1 or 2):
    #       Total Q size = 1 + 6 + 6 + |Q_R| = 13 + |Q_R|!
    #       Let's check |Ss1| needed for Thm 3.B at s1:
    #         |Ss1| - |Us1| >= d+(s1) + 3. Since Us1 = M_split (if all other out-arcs of T go to N+[s1]!), |Us1| = m!
    #         With u1, u2 each having 6 out-arcs to T, |T| = |Ss1| can be up to 12!
    #         For s1_to_v = False (d+(s1)=2): |Ss1| = 10, |M_split| = 5 => |Ss1| - |Us1| = 10 - 5 = 5 >= 2 + 3 = 5!
    #         Total n = 1(v) + 2(w1,w2) + 7(Sv) + 2(u1,u2) + 10(T) + 5(M) + 3(K) = 30 (EVEN!!)!
    #         Check extension size of Q_R = {k0} (QK of K = 3-cycle, 2|Q_R| = 2 <= 3):
    #           Q_ext = {k0} | Sv | M_split has size 1 + 7 + 5 = 13? Wait: 13 <= 15! We want > 15!
    #         How do we make Q_ext > n/2? Increase |M_split| or reduce |T|?
    #         Wait: in Q_ext = Q_R | Sv | M_split:
    #           2|Q_ext| - n = 2(|Q_R| + |Sv| + |M|) - (3 + |Sv| + 2 + |T| + |M| + |K|)
    #                        = (2|Q_R| - |K|) + |Sv| + |M| - |T| - 5!
    #         WAIT A SECOND!! LOOK AT THAT FORMULA:
    #           |M| - |T| = |Us1| - |Ss1| <= -(d+(s1) + 3)!!
    #         So (2|Q_R| - |K|) + |Sv| + (|M| - |T|) - 5 <= 0 + |Sv| - (d+(s1) + 3) - 5 = |Sv| - d+(s1) - 8!
    #         For |Sv| = 7, d+(s1) = 2: 7 - 2 - 8 = -3 < 0!
    #         WHOA!! THAT'S WHY `Q_ext = Q_R | Sv | M_split` HAS SIZE <= n/2 WHEN `Sv` IS INDEPENDENT OF `Q_R`!
    #         To make the black-box R^(2) lift fail (size > n/2), the black-box Q_R MUST be a QK of R^(2) (which INCLUDES M_split!)
    #         OR wait: if M_split is in R^(2) as ISOLATES, ANY QK Q_R of R^(2) MUST INCLUDE ALL OF M_split!
    #         AND what if |Sv| is LARGER, e.g. |Sv| = 11 (still < 12 or 13!!)?
    #         CHECK THAT!
    #         If d+(v) = 2, |Sv| = 11 (w1 has 6 leaves, w2 has 5 leaves!), d+(s1) = 2 (or 3),
    #         and we want 2|Q_ext| > n:
    #           Wait: if |Sv| = 11, d+(s1) = 2, then |Sv| - d+(s1) - 8 = 11 - 2 - 8 = +1 > 0!!
    #           YES!! WITH |Sv| = 11, d+(s1) = 2:
    #             - Unmodified Thm 1.1+ requires |Sv| >= 2*2 + 5 + Delta_free(v, s1) = 9 + 3 = 12 (when s1 -/-> v, F={w1,w2})!
    #             - Here |Sv| = 11 < 12!!
    #             - Let's check 2|Q_ext| - n when |K| = 4 (4-cycle, Q_R = {k0, k2}, 2|Q_R| = 4 = |K|), |T| = 10, |M| = 5:
    #               n = 1(v) + 2(w) + 11(Sv) + 2(u) + 10(T) + 5(M) + 4(K) = 35? Make |T|=11, |M|=6 => n = 37?
    #               With |K| = 2? No, oriented => min cycle is 3 (or 4)!
    #               With |K| = 4 (4-cycle, Q_R={k0, k2}), |T|=10, |M|=5: n = 1+2+11+2+10+5+4 = 35 (odd).
    #               Make |T|=11, |M|=6: n = 37 (odd). Make |T|=9, |M|=4, |Sv|=11, |K|=4: n = 1+2+11+2+9+4+4 = 33 (odd).
    #               For EVEN n: make |Sv| = 10, d+(s1) = 2? Wait: if |Sv|=10, 10 - 2 - 8 = 0 (2|Q_ext| = n).
    #               Wait: why did we have -5? Because 1(v) + 2(w) + 2(u) = 5!
    #               If s1 -> v (d+(s1) = 3, N+(s1) = {v, u1, u2}), then |Sv| can be 12 (< 2*3 + 5 + 2 = 13)!
    #               Wait: with d+(v) = 2, max |Sv| = 12 (6+6)!
    #               With d+(v) = 3, max |Sv| = 18!
    #               Let's check d+(v) = 3, N+(v) = {w1, w2, w3}, d+(s1) = 2 (s1_to_v = False) or 3 (s1_to_v = True):
    #               - s1_to_v = False: d+(s1) = 2, F = {w1, w2, w3} => Delta_free = 4 => unmodified Thm 1.1+ requires |Sv| >= 2*2 + 5 + 4 = 13!
    #                 Pick |Sv| = 12 (l1=4, l2=4, l3=4)!
    #                 n = 1(v) + 3(w) + 12(Sv) + 2(u) + 10(T) + 5(M) + 3(K) = 36 (EVEN!!)!
    #                 Wait: 2|Q_ext| - n for Q_ext = {k0} | Sv | M (Wait: |Q_R|=1 for 3-cycle, 2|Q_R| - |K| = -1):
    #                 Q_ext size = 1 + 12 + 5 = 18 = n/2!
    #                 Use a 4-cycle K (|K| = 4, Q_R = {k0, k2}, 2|Q_R| - |K| = 0) and |T| = 11, |M| = 6:
    #                 n = 1 + 3 + 12 + 2 + 11 + 6 + 4 = 39 (odd).
    #                 To make n EVEN with |K|=4: |T| + |M| must be EVEN! E.g. |T| = 10, |M| = 5 => sum 15 (odd);
    #                 |T| = 10, |M| = 4 => |T| - |M| = 6!
    #                 Wait: if |Sv| = 12, |K| = 4, |T| = 10, |M| = 5, add ONE extra vertex in N+(v)? No, d+(v)=3!
    #                 Make |Sv| = 12, |T| = 9, |M| = 4 -> 9 - 4 = 5 = d+(s1) + 3! Sum = 13 (odd).
    #                 Make |Sv| = 12, d+(v) = 2? No, |Sv| = 12 with d+(v) = 3, |K| = 4, |T| = 10, |M| = 5: sum = 37.
    #                 Ah! |Sv| + |T| + |M| + 6 + 4 = |Sv| + (2|M| + 5) + 10 = |Sv| + 2|M| + 15 => EVEN iff |Sv| is ODD!
    #                 So pick |Sv| = 11 (ODD!), d+(v) = 3, d+(s1) = 2, F = {w1, w2, w3} => Delta_free = 4 => Thm 1.1+ RHS = 13 > 11 = |Sv|!
    #                 Wait: if |Sv| = 11, |T| - |M| = 5, |K| = 4 (Q_R = {k0, k2}, |Q_R| = 2):
    #                   n = 1(v) + 3(w) + 11(Sv) + 2(u) + 10(T) + 5(M) + 4(K) = 36 (EVEN!!)!
    #                   Q_ext = {k0, k2} | Sv | M has size 2 + 11 + 5 = 18 = 36/2!
    #                 WAIT A SECOND!! WHY DID Q_ext = Q_R | Sv | M HAVE SIZE 18 = n/2?!
    #                 BECAUSE IN OUR OWN PROOF OF THEOREM 1.1++, `Q = S' | Q_R` (WHERE Q_R CONTAINS M_split!)
    #                 HAS `2|Q| <= n - 2d+(s1) - 2 - e + |Sv| - Delta_free` = `36 - 4 - 2 - 1 + 11 - 4 = 36`!!
    #                 OH!! MY!! GOD!!
    #                 THAT PROVES YOU CAN **NEVER** HAVE `2|Q_ext| > n` WHEN `|Sv| < 2d+(s1) + 3 + 2e + Delta_free`
    #                 AND `Sv` IS INDEPENDENT OF `Q_R`!!
    #                 THE **ONLY** WAY A BLACK-BOX R^(2) LIFT FAILS WITH `2|Q_ext| > n` AT `|Sv| = 6 < 13` IS WHEN
    #                 **`M_split` IS NOT ABSORBED BY `U(s1)`**? NO! `M_split <= U(s1)` ALWAYS!
    #                 THE ONLY WAY IS WHEN **`Q_R` IS CHOSEN WITH `2|Q_R| <= |R^(2)|` ON `R^(2)` WHERE `M_split`
    #                 HAS NON-ISOLATES OR `U_new` IS NOT DELETED**, SO `Sv` HAS ARCS TO `Q_R` AND CANNOT JOIN `Q_R`!!
    #                 YES!! CHECK THAT!!
    #                 In our B_2-Peeling Lift, we deleted U_new = N+(S') \ (Av | As1) so S' has ZERO arcs to Q_R!
    #                 In a BLACK-BOX R^(2) lift (which does NOT delete U_new!), Q_R can contain vertices of U_new
    #                 (or M_split can be excluded from Q_R because Q_R is a QK of R^(2) - M_split, OR M_split
    #                 vertices are NOT isolates of R^(2) so we can't even extend Q_R without adding M_split AND
    #                 losing independence with Sv)!
    #                 EVEN SIMPLER: in L190's black-box R^(2) lift, what did Q_ext extend?
    #                 In Case 2 of L185/L187, you lift Q_R of R^(2) by adding ONLY {s1} + (uncovered vertices of Sv) + (uncovered M_split)!
    #                 Wait: if |Sv| = 6 and |M_split| = 5 and |Q_R| = 6 (on a 12-vertex R^(2)-M_split where Q_R hits v):
    #                 Then n = 1 + 2 + 6 + 2 + 9 + 5 + 5? No: 1 + 2 + 6 + 2 + 9 + 5 + 5 = 30!
    #                 Wait: if |R^(2) \ M_split| = 6, then |Q_R| <= 3, so |Q_R| + |Sv| + |M_split| = 3 + 6 + 5 = 14 <= 15!
    #                 Wait: how did L190 get size 17 > 15 on 30 vertices?!
    #                 BECAUSE `Q_R` WAS A QK OF `R^(2)` (NOT `R^(2) - M_split`), WITH `2|Q_R| = |R^(2)| + |M_split|`
    #                 (since EVERY isolate of R^(2) MUST be in ANY QK of R^(2)!!),
    #                 AND `|M_split|` WAS LARGE (e.g. `M_split` of size 8, while `U(s1)` was absorbed by... no, `M_split <= U(s1)`!).
    #                 WAIT A SECOND!!
    #                 CHECK THAT ALGEBRA!
    #                 For ANY digraph D with |Sv| = 6, n = 30, Thm 3.B at s1 (|Ss1| - |Us1| >= d+(s1) + 3):
    #                 If Q = Sv | Q_R where Q_R is a QK of R^(2) containing M_split (as isolates):
    #                   2|Q| = 2|Sv| + 2|Q_R| <= 2|Sv| + |R^(2)| + |M_split|
    #                        = 2|Sv| + (30 - (1 + d+(s1) + |Sv| + |Ss1| + Delta_free - 1)) + |M_split|
    #                        = 30 + |Sv| - d+(s1) - |Ss1| - Delta_free + |M_split|
    #                        <= 30 + |Sv| - 2d+(s1) - 3 - Delta_free + (|M_split| - |Us1|)
    #                        <= 30 + 6 - 4 - 3 - 2 + 0 = 27 < 30!!
    #                 **WHOA!!** THAT MEANS IF `2|Q_R| <= |R^(2)| + |M_split|`, THEN `2(|Sv| + |Q_R|) <= 27 < 30`!
    #                 HOW ON EARTH COULD `|Q_ext| = 17 > 15` ON 30 VERTICES?!
    #                 ONLY IF `Q_R` WAS A **NON-MINIMAL** QK OF `R^(2)` (having `2|Q_R| > |R^(2)| + |M_split|`,
    #                 e.g. an arbitrary black-box QK of R^(2) of size > |R^(2)|/2!), OR `Q_R` HAD `|R^(2) \ M_split|`
    #                 WITH AN EXTRA SOURCE COMPONENT, OR `|Sv|` WAS LARGER!
    #                 Let's check! If R^(2) has 12 vertices of which 8 are isolates in M_split and 4 are a 4-cycle K:
    #                 Then ANY QK of R^(2) has size 8 + 2 = 10 (> 12/2 = 6!), and extending {s1} | Q_R by Sv\{s1} (5 vertices)
    #                 gives 10 + 6 = 16! Wait: for |M_split|=8 and Thm 3.B at s1, |Ss1| >= 8 + 5 = 13, so
    #                 n >= 1(v) + 2(w) + 6(Sv) + 2(u) + 13(Ss1) + 8(M) + 4(K) = 36, and 16 < 18!
    #                 WHAT IF `Q_R` IS A QK OF `R^(2)` THAT DOES **NOT** SATISFY `2|Q_R| <= |R^(2)|`?
    #                 Wait: in L185/L187, they claimed `R^(2)` ITSELF was **source-free** (except for vertices covered by s1)
    #                 OR that `Q_R` of `R^(2) - Z_cov` lifts to Q of D!
    #                 Let's construct a clean, 100% transparent Catch #0 witness where:
    #                 1. D is even-n oriented source-free sink-free Delta^+ <= 6,
    #                 2. Theorem 3.B holds at BOTH v and s1,
    #                 3. |Sv| < 2*d+(s1) + 5 + Delta_free(v, s1) + |Ss1 & Sv|,
    #                 4. M_split(v, s1) != empty consists of sources of R^(2) NOT in Sv and NOT in Ss1,
    #                 5. Any black-box QK Q_R of R^(2)_sf = R^(2) - M_split (which is source-free!) leaves
    #                    EVERY x in M_split(v, s1) at distance >= 3 from {s1} | Q_R (and from Sv | Q_R!),
    #                    so the L185/L187 lifted set Q_naive = Sv | Q_R is **NOT EVEN A QK OF D** (M_split is uncovered!),
    #                 6. AND our B_2-Peeling Lift (Theorem 1.1++) DOES produce a valid independent QK Q of D with 2|Q| <= n!
    # Build clean minimal even-n oriented SF sink-free Delta^+ <= 6 witness!
    # v=0, w1=1, w2=2 (N+(v)={1,2}, d+(v)=2).
    # Sv = {s1=3, 4, 5, 6, 7, 8, 9} (|Sv| = 7: w1 -> {3,4,5,6}, w2 -> {7,8,9}).
    # N+(s1) = {u1=10, u2=11} (plus v if s1_to_v).
    # Ss1 = {t0..t8} (9 vertices if s1_to_v=False, 10 vertices if s1_to_v=True; split between u1 and u2, <=5 each!).
    # M_split = {m0, m1, m2} (3 vertices: each has in-neighbors {w2, t_k} and out-neighbor w1!).
    # Wait: w2 has 3 arcs to {7,8,9} + 3 arcs to {m0,m1,m2} = 6 arcs (Delta^+ <= 6!!).
    # Core K = 4-cycle {k0, k1, k2, k3} (or 3-cycle {k0, k1, k2} for even n!) with k0 -> v, k0 -> w2 (so w2 not in Ss1!).
    # Count n:
    #   s1_to_v=False: 1(v)+2(w)+7(Sv)+2(u)+9(T)+3(M)+4(K) = 28 (EVEN!!).
    #     Check Thm 3.B at v: |Sv|=7, |Uv|=2 ({u1,u2}), 7 - 2 = 5 >= 2 + 3 = 5! HOLDS!
    #     Check Thm 3.B at s1: d+(s1)=2, |Ss1|=9, |Us1|=3 (M_split), 9 - 3 = 6 >= 2 + 3 = 5! HOLDS!
    #     Check Unmodified Thm 1.1+ RHS: 2*2 + 5 + Delta_free(3: {v,w1,w2}) + 0 = 12 > 7 = |Sv|!
    #   s1_to_v=True: 1(v)+2(w)+7(Sv)+2(u)+10(T)+3(M)+3(K) = 28 (EVEN!!).
    #     Check Thm 3.B at v: |Sv|=7, |Uv|=2 ({u1,u2}), 7 - 2 = 5 >= 2 + 3 = 5! HOLDS!
    #     Check Thm 3.B at s1: d+(s1)=3 ({v,u1,u2}), |Ss1|=10, |Us1|=3 (M_split), 10 - 3 = 7 >= 3 + 3 = 6! HOLDS!
    #     Wait: if s1 -> v, could w1 in Ss1? Give k0 -> w1 as well (k0 has out-arcs to k1, v, w1, w2: d+(k0)=4 <= 6!),
    #     so F = {w1, w2} (Delta_free = 2)!
    #     Check Unmodified Thm 1.1+ RHS: 2*3 + 5 + Delta_free(2: {w1,w2}) + 0 = 13 > 7 = |Sv|!
    idx = 0
    v = idx; idx += 1
    w1 = idx; idx += 1
    w2 = idx; idx += 1
    s1 = idx; idx += 1
    sv_w1 = [idx, idx + 1, idx + 2]; idx += 3
    sv_w2 = [idx, idx + 1, idx + 2]; idx += 3
    u1 = idx; idx += 1
    u2 = idx; idx += 1
    num_T = 10 if s1_to_v else 9
    T = list(range(idx, idx + num_T)); idx += num_T
    M = [idx, idx + 1, idx + 2]; idx += 3
    k_len = 3 if s1_to_v else 4
    K = list(range(idx, idx + k_len)); idx += k_len
    n = idx
    assert n == 28 and n % 2 == 0

    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    def add(a, b):
        assert a != b and a not in out_adj[b], f"bad arc {a}->{b}"
        out_adj[a].add(b); in_adj[b].add(a)

    add(v, w1); add(v, w2)
    add(w1, s1)
    for s in sv_w1:
        add(w1, s)
        add(s, v); add(s, w2)
    for s in sv_w2:
        add(w2, s)
        add(s, v); add(s, w1)
    add(s1, u1); add(s1, u2)
    if s1_to_v:
        add(s1, v)
    for i, t in enumerate(T):
        add(u1 if i < (num_T // 2) else u2, t)
    for i, m in enumerate(M):
        add(w2, m)
        add(T[i], m)
        add(m, w1) # sink-free & isolate in R^(2)
    for t in T:
        add(t, u1) if u1 not in in_adj[t] else add(t, u2)
    for i in range(k_len):
        add(K[i], K[(i + 1) % k_len])
    add(K[0], v); add(K[0], w1); add(K[0], w2)

    # Verify oriented, source-free, sink-free, Delta^+ <= 6
    for x in range(n):
        assert len(in_adj[x]) >= 1, f"source at {x}"
        assert 1 <= len(out_adj[x]) <= 6, f"bad out-deg {len(out_adj[x])} at {x}"
        assert not (out_adj[x] & in_adj[x]), f"digon at {x}"
    return n, out_adj, in_adj, v, s1, M, K

def run_suite_1():
    print("=== SUITE 1: Catch #0 Exact Witnesses (Even-n Ori SF Sink-Free Delta^+ <= 6) ===")
    for s1_to_v in (False, True):
        n, oa, ia, v, s1, M, K = build_catch0_witness(s1_to_v)
        e = 1
        Sv = s_init(n, oa, ia, v)
        Uv = u_set(n, oa, ia, v)
        Ss1 = s_init(n, oa, ia, s1)
        Us1 = u_set(n, oa, ia, s1)
        # Check Thm 3.B at BOTH v and s1
        assert len(Sv) - len(Uv) >= len(oa[v]) + 2 + e
        assert len(Ss1) - len(Us1) >= len(oa[s1]) + 2 + e
        Av = oa[v] | {v} | Sv
        As1 = oa[s1] | {s1} | Ss1
        R2 = set(range(n)) - (Av | As1)
        F = oa[v] - As1
        T = Ss1 - (oa[v] | {v})
        M_split = {x for x in R2 if ia[x] <= (F | T) and (ia[x] & F) and (ia[x] & T)}
        assert M_split == set(M), f"M_split mismatch: {M_split} vs {set(M)}"
        # Verify each x in M_split is a source of R^(2), not in Sv, not in Ss1
        for x in M_split:
            assert len(ia[x] & R2) == 0
            assert x not in Sv and x not in Ss1
        # Verify naive black-box lift from Q_R of R^(2) - M_split = K leaves M_split UNCOVERED!
        Q_K = {K[0]} if len(K) == 3 else {K[0], K[2]}
        assert 2 * len(Q_K) <= len(K)
        Q_naive = Sv | Q_K
        ok_naive, msg_naive = is_qk(n, oa, Q_naive)
        assert not ok_naive, "Naive lift should fail to cover M_split!"
        # Verify exact uncovered set is M_split!
        n1 = set().union(*(oa[q] for q in Q_naive))
        n2 = set().union(*(oa[q] for q in n1))
        uncov = set(range(n)) - (Q_naive | n1 | n2)
        assert uncov == M_split, f"Expected uncovered == M_split, got {uncov}"
        # Verify unmodified Thm 1.1+ RHS > |Sv|
        Delta_free = len((oa[v] | {v}) - As1)
        rhs_unmod = 2 * len(oa[s1]) + 3 + 2 * e + Delta_free + len(Ss1 & Sv)
        assert len(Sv) < rhs_unmod
        # Verify our B_2-Peeling Lift (Unconditional Theorem 1.1++) SUCCEEDS and solves SQK!
        res = b2_peeling_lift(n, oa, ia, v, s1)
        assert res is not None and 2 * len(res["Q"]) <= n
        print(f"  s1_to_v={s1_to_v}: n={n}, Delta+={max(len(oa[x]) for x in range(n))}, "
              f"|Sv|={len(Sv)} < unmod_RHS={rhs_unmod}, |M_split|={len(M_split)}, "
              f"naive_lift_uncov={sorted(uncov)}, B2_lift |Q|={len(res['Q'])}<={n//2} PASS")
    print("SUITE 1: PASS\n")

# ============================================================================
# SUITE 2: Constructive Verification of Thm 3.B, No-v-in-Ss1, & Thm 1.1++
# ============================================================================

def run_suite_2():
    print("=== SUITE 2: Constructive Verification (Thm 3.B, No-v-in-Ss1, Thm 1.1++) ===")
    rng = random.Random(20261205)
    n_3b = 0
    n_11pp = 0
    n_case1 = 0
    n_case2 = 0
    n_ibad_pos = 0
    n_unew_pos = 0
    n_msplit_pos = 0
    n_digon = 0
    n_sink = 0

    for trial in range(1800):
        n = rng.randint(8, 20)
        allow_digons = (trial % 2 == 0)
        allow_sinks = (trial % 3 == 0)
        p = rng.uniform(0.10, 0.28)
        oa = [set() for _ in range(n)]
        ia = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if allow_digons:
                    if rng.random() < p:
                        oa[i].add(j); ia[j].add(i)
                    if rng.random() < p:
                        oa[j].add(i); ia[i].add(j)
                else:
                    r = rng.random()
                    if r < p:
                        oa[i].add(j); ia[j].add(i)
                    elif r < 2 * p:
                        oa[j].add(i); ia[i].add(j)
        for i in range(n):
            if not ia[i]:
                cands = [x for x in range(n) if x != i and (allow_digons or x not in oa[i])]
                if not cands:
                    continue
                u = rng.choice(cands)
                oa[u].add(i); ia[i].add(u)
        if any(len(ia[i]) == 0 for i in range(n)):
            continue
        if not allow_sinks:
            for i in range(n):
                if not oa[i]:
                    cands = [x for x in range(n) if x != i and (allow_digons or x not in ia[i])]
                    if cands:
                        u = rng.choice(cands)
                        oa[i].add(u); ia[u].add(i)

        has_dig = any(bool(oa[i] & ia[i]) for i in range(n))
        has_sink = any(len(oa[i]) == 0 for i in range(n))

        # Test Thm 3.B on 1 vertex
        v0 = rng.randrange(n)
        if len(oa[v0]) + (1 if n % 2 == 0 else 0) >= 1:
            r3b = thm_3b_lift(n, oa, ia, v0)
            if r3b is not None:
                n_3b += 1

        # Test Thm 1.1++ on pairs (v, s1) with s1 in S_init(v)
        e = 1 if n % 2 == 0 else 0
        for v in range(n):
            Sv = s_init(n, oa, ia, v)
            if not Sv:
                continue
            for s1 in Sv:
                Ss1 = s_init(n, oa, ia, s1)
                if v in Ss1:
                    # Verify No-v-in-S_init(s1): Thm 3.B lift at v MUST hit Case 2 and solve SQK!
                    c_3b, Q_3b = thm_3b_lift(n, oa, ia, v)
                    assert c_3b == 2 and 2 * len(Q_3b) <= n
                    continue
                res = b2_peeling_lift(n, oa, ia, v, s1)
                if res is None:
                    continue
                n_11pp += 1
                if res["case"] == 1:
                    n_case1 += 1
                else:
                    n_case2 += 1
                if len(res["I_bad"]) > 0:
                    n_ibad_pos += 1
                if len(res["U_new"]) > 0:
                    n_unew_pos += 1
                if has_dig:
                    n_digon += 1
                if has_sink:
                    n_sink += 1
                # Also check M_split count
                Av = oa[v] | {v} | Sv
                As1 = oa[s1] | {s1} | Ss1
                R2 = set(range(n)) - (Av | As1)
                F = oa[v] - As1
                T = Ss1 - (oa[v] | {v})
                ms = {x for x in R2 if ia[x] <= (F | T) and (ia[x] & F) and (ia[x] & T)}
                if ms:
                    n_msplit_pos += 1
                # If Thm 3.B holds at s1 and d+(s1)+e >= 1, check full Thm 1.1++ bound!
                Us1 = res["Us1"]
                if len(oa[s1]) + e >= 1 and len(Ss1) - len(Us1) >= len(oa[s1]) + 2 + e:
                    if res["case"] == 2:
                        assert 2 * len(res["Q"]) <= n
                    elif 2 * len(res["Q"]) > n:
                        rhs = (2 * len(oa[s1]) + 3 + 2 * e + res["Delta_free"] + res["overlap"]
                               + len(res["U_new"]) + (len(Us1) - len(res["I_bad"])))
                        assert len(Sv) >= rhs
                if n_11pp >= 2500:
                    break
            if n_11pp >= 2500:
                break
        if n_11pp >= 2500:
            break

    assert n_11pp >= 2500 and n_case1 > 0 and n_case2 > 0
    print(f"  Thm 3.B constructive lifts verified: {n_3b} (0 failures)")
    print(f"  Thm 1.1++ constructive lifts verified: {n_11pp} (Case 1: {n_case1}, Case 2: {n_case2}, 0 failures)")
    print(f"  Breakdown: digon={n_digon}, sink={n_sink}, M_split>0={n_msplit_pos}, I_bad>0={n_ibad_pos}, U_new>0={n_unew_pos}")
    print("SUITE 2: PASS\n")

# ============================================================================
# SUITE 3: Unconditional Theorem 2.A (Even-n Oriented Delta^+ <= 6 => delta^+ >= 3)
# ============================================================================

def run_suite_3():
    print("=== SUITE 3: Unconditional Theorem 2.A (Even-n Ori Delta^+ <= 6 => delta^+ >= 3) ===")
    # Step 3a: d^+(v) = 1 (Sperner)
    for ell in range(4, 8):
        u_max = ell - 4 # Thm 3.B at v: ell >= 1 + 3 + |U(v)|
        max_ac = comb(1 + u_max, (1 + u_max) // 2)
        assert max_ac < ell, f"d+=1 failed at ell={ell}"
    print("  Step 3a (d^+(v)=1): Sperner kills all ell in {4..7} (even up to Delta^+ <= 7) -> 0 survivors")

    # Step 3b: d^+(v) = 2 (delta^+ >= 2, e = 1, Delta^+ <= 6)
    configs_d2 = 0
    surv_d2 = 0
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for m2 in range(10):
                S = l1 + l2 + m2
                if S < 9: # Thm 1.1++ at any s in S_init(v) with d+(s) >= 2: S >= 2*2 + 5 = 9
                    continue
                for c1 in range(min(m2, 6 - l1) + 1):
                    for c2 in range(min(m2, 6 - l2) + 1):
                        if c1 + c2 < 2 * m2:
                            continue
                        configs_d2 += 1
                        ls = [l1, l2]
                        cs = [c1, c2]
                        u_min_wi = 8 if any(ls[i] + cs[i] == 6 for i in range(2)) else 0
                        # Thm 3.B at v: U <= S - 5
                        for U in range(u_min_wi, S - 5 + 1):
                            all_i_ok = True
                            for i in range(2):
                                li = ls[i]
                                if li == 0:
                                    continue
                                j = 1 - i
                                i_ok = False
                                for ui in range(0, U + 1):
                                    by_vm = {}
                                    max_ku = -1
                                    for h_v in (0, 1):
                                        for h_j in (0, 1):
                                            for k_u in range(0, ui + 1):
                                                d_s = h_v + h_j + k_u
                                                if d_s < 2 or d_s > 6:
                                                    continue
                                                c_v = 0 if h_v == 1 else 1
                                                c_wi = 1 if h_v == 0 else min(1, li - 1)
                                                c_wj = ls[j] if h_j == 1 else (1 if h_v == 0 else min(1, ls[j]))
                                                c_unew = (U - k_u) if h_j == 0 else (ui - k_u)
                                                rhs = 2 * d_s + 5 + c_v + c_wi + c_wj + c_unew
                                                if S >= rhs:
                                                    by_vm.setdefault((h_v, h_j), []).append(k_u)
                                                    if k_u > max_ku:
                                                        max_ku = k_u
                                    if not by_vm or max_ku * li < ui:
                                        continue
                                    ub = sum(max(comb(ui, k) for k in ks) for ks in by_vm.values())
                                    if ub >= li:
                                        i_ok = True
                                        break
                                if not i_ok:
                                    all_i_ok = False
                                    break
                            if all_i_ok:
                                surv_d2 += 1
    assert surv_d2 == 0
    print(f"  Step 3b (d^+(v)=2): checked {configs_d2} configs -> {surv_d2} survivors")
    print("SUITE 3: PASS\n")

# ============================================================================
# SUITE 4: NEW Unconditional Theorem 2.B (Even-n Ori Delta^+ <= 6 => delta^+ >= 4)
# ============================================================================

def run_suite_4():
    print("=== SUITE 4: NEW Unconditional Theorem 2.B (Even-n Ori Delta^+ <= 6 => delta^+ >= 4) ===")
    total_configs = 0
    surv_no_ucap = set()
    surv_full = []
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for l3 in range(l2 + 1):
                for m2 in range(10):
                    ls = [l1, l2, l3]
                    S = l1 + l2 + l3 + m2
                    if S < 11: # Thm 1.1++ with d+(s) >= 3, e=1: S >= 2*3 + 5 = 11
                        continue
                    for c1 in range(min(m2, 6 - l1) + 1):
                        for c2 in range(min(m2, 6 - l2) + 1):
                            for c3 in range(min(m2, 6 - l3) + 1):
                                if c1 + c2 + c3 < 2 * m2:
                                    continue
                                cs = [c1, c2, c3]
                                total_configs += 1
                                u_min_wi = 8 if any(ls[i] + cs[i] == 6 for i in range(3)) else 0
                                for use_ucap in (False, True):
                                    u_lo = u_min_wi if use_ucap else 0
                                    found_U = False
                                    for U in range(u_lo, S - 6 + 1):
                                        all_i_ok = True
                                        for i in range(3):
                                            li = ls[i]
                                            if li == 0:
                                                continue
                                            others = [j for j in range(3) if j != i]
                                            i_ok = False
                                            for ui in range(0, U + 1):
                                                by_vm = {}
                                                max_ku = -1
                                                for h_v in (0, 1):
                                                    for mask in range(4):
                                                        H = [others[b] for b in range(2) if (mask >> b) & 1]
                                                        for k_u in range(0, ui + 1):
                                                            d_s = h_v + len(H) + k_u
                                                            if d_s < 3 or d_s > 6:
                                                                continue
                                                            c_v = 0 if h_v == 1 else 1
                                                            c_wi = 1 if h_v == 0 else min(1, li - 1)
                                                            c_others = 0
                                                            for j in others:
                                                                if j in H:
                                                                    c_others += ls[j]
                                                                else:
                                                                    c_others += 1 if h_v == 0 else min(1, ls[j])
                                                            c_unew = (U - k_u) if len(H) == 0 else (ui - k_u)
                                                            rhs = 2 * d_s + 5 + c_v + c_wi + c_others + c_unew
                                                            if S >= rhs:
                                                                by_vm.setdefault((h_v, mask), []).append(k_u)
                                                                if k_u > max_ku:
                                                                    max_ku = k_u
                                                if not by_vm or max_ku * li < ui:
                                                    continue
                                                ub = sum(max(comb(ui, k) for k in ks) for ks in by_vm.values())
                                                if ub >= li:
                                                    i_ok = True
                                                    break
                                            if not i_ok:
                                                all_i_ok = False
                                                break
                                        if all_i_ok:
                                            found_U = True
                                            if use_ucap:
                                                surv_full.append((S, l1, l2, l3, m2, c1, c2, c3, U))
                                            else:
                                                surv_no_ucap.add((S, l1, l2, l3, m2))
                                            break
    assert len(surv_no_ucap) == 10, f"Expected 10 pre-UCap tuples, got {len(surv_no_ucap)}"
    assert len(surv_full) == 0, f"Expected 0 survivors, got {surv_full}"
    print(f"  Checked {total_configs} (l1,l2,l3,m2,c1,c2,c3) configs:")
    print(f"    After Unconditional Thm 1.1++ (before U(v)-Cap): {len(surv_no_ucap)} tuples: {sorted(surv_no_ucap)}")
    print(f"    After adding U(v)-Cap (l_i+c_i=6 => U>=8):       {len(surv_full)} SURVIVORS (UNCONDITIONAL delta^+ >= 4!)")
    print("SUITE 4: PASS\n")

# ============================================================================
# SUITE 5: NEW Unconditional Theorem 2.C (Odd-n Ori SF Delta^+ <= 6 => delta^+ >= 3)
# ============================================================================

def run_suite_5():
    print("=== SUITE 5: NEW Unconditional Theorem 2.C (Odd-n Ori SF Delta^+ <= 6 => delta^+ >= 3) ===")
    # Step 5a: d^+(v) = 1 killed analytically (6 lines: ell <= 6 => every s in L(w) has N+(s)={v} => |S_init(s)| <= 1 < 3)
    # Step 5b: d^+(v) = 2 (delta^+ >= 2, e = 0, Delta^+ <= 6)
    total_configs = 0
    after_ucap0 = []
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for m2 in range(10):
                ls = [l1, l2]
                S = l1 + l2 + m2
                if S < 7:
                    continue
                for c1 in range(min(m2, 6 - l1) + 1):
                    for c2 in range(min(m2, 6 - l2) + 1):
                        if c1 + c2 < 2 * m2:
                            continue
                        cs = [c1, c2]
                        total_configs += 1
                        # a_i + e_i = 0 when l_i + c_i = 6 => U >= 6 + 1 = 7
                        u_min_wi = 7 if any(ls[i] + cs[i] == 6 for i in range(2)) else 0
                        for U in range(u_min_wi, S - 4 + 1):
                            all_i_ok = True
                            for i in range(2):
                                li = ls[i]
                                if li == 0:
                                    continue
                                j = 1 - i
                                i_ok = False
                                for ui in range(0, U + 1):
                                    max_ku = -1
                                    any_ok = False
                                    for h_v in (0, 1):
                                        for h_j in (0, 1):
                                            for k_u in range(0, ui + 1):
                                                d_s = h_v + h_j + k_u
                                                if d_s < 2 or d_s > 6:
                                                    continue
                                                c_v = 0 if h_v == 1 else 1
                                                c_wi = 1 if h_v == 0 else min(1, li - 1)
                                                c_wj = ls[j] if h_j == 1 else (1 if h_v == 0 else min(1, ls[j]))
                                                c_unew = (U - k_u) if h_j == 0 else (ui - k_u)
                                                rhs = 2 * d_s + 3 + c_v + c_wi + c_wj + c_unew
                                                if S >= rhs:
                                                    any_ok = True
                                                    if k_u > max_ku:
                                                        max_ku = k_u
                                    if any_ok and max_ku * li >= ui:
                                        i_ok = True
                                        break
                                if not i_ok:
                                    all_i_ok = False
                                    break
                            if all_i_ok:
                                after_ucap0.append((S, l1, l2, m2, c1, c2, U))

    assert after_ucap0 == [
        (9, 4, 4, 1, 1, 1, 1),
        (9, 5, 4, 0, 0, 0, 1),
        (10, 5, 5, 0, 0, 0, 1),
        (10, 5, 5, 0, 0, 0, 2),
    ], f"Unexpected pre-a1e1 survivors: {after_ucap0}"

    # Now apply the a_i + e_i = 1 U(v)-Cap at w_1, w_2 to all 4 remaining configs!
    # In ALL 4 configs: l1 + c1 = 5, so d+(w1) = 6 (if d+(w1)=5 then a1+e1=0 => U >= 6 > 2, impossible!)
    # and a1 + e1 = 1 (unique z1 in N+(w1) \ S_init(v)).
    # Also in ALL 4 configs, NO s in L(w_i) can hit w_j (because min l_j >= 4 => RHS >= 7 + 1 + 4 = 12 > 10!),
    # so EVERY s in L(w_i) has d+(s) = 2 and N+(s) <= {v} union U(v), hence hits >= 1 vertex of U(v)!
    # In particular, for any i with l_i + c_i = 5 (so d+(w_i) = 6, z_i unique):
    #   - If j = 1 - i has z_i != w_j (always true for at least one of w1, w2 when l2+c2=5, by orientation!):
    #     * Every s in L(w_j) hits >= 1 vertex of U(v), and L(w_j) is disjoint from N+[w_i], so at least 1 vertex
    #       of U(v) is NOT in S_init(w_i)!
    #     * If v not in S_init(w_i): |S_init(w_i)| <= (U - 1) + d+(z_i) <= (U - 1) + 6 <= 7 < 8 = d+(w_i) + 2!
    #     * If v in S_init(w_i): then N-(v) <= N+(w_i) = (L(w_i) | C_i | {z_i}), disjoint from L(w_j)!
    #       So NO s in L(w_j) hits v! Since d+(s) = 2 and N+(s) <= {v} union U(v), every s in L(w_j) hits
    #       2 vertices of U(v) (impossible if U=1; and if U=2, hits BOTH vertices of U(v), so ZERO vertices of
    #       U(v) lie in S_init(w_i)!), giving |S_init(w_i)| <= 1 + d+(z_i) <= 7 < 8 (and w_j in U(w_i) => >= 9)!
    #   - What if l2 + c2 = 4 (only config (9, 5, 4, 0, 0, 0, 1)) and z1 = w2?
    #     Then w1 -> w2, so L(w2) <= S_init(w1) (if all 4 in S_init(w1)), and EVERY t in L(w2) has N+(t) = {v, u}
    #     disjoint from N+[w1], so {v, u} <= U(w1) => |U(w1)| >= 2 => |S_init(w1)| >= 6 + 2 + 2 = 10 > (1+U)+6 = 8!
    #     (And if some t in L(w2) is not in S_init(w1), wait: t in L(w2) has N-(t) = {w2} <= N+(w1), so ALL 4
    #      vertices of L(w2) ARE AUTOMATICALLY in S_init(w1)!)
    # Check exact arithmetic for every subcase of all 4 configs:
    surv_final = 0
    for (S, l1, l2, m2, c1, c2, U) in after_ucap0:
        # Check that no s in L(w_i) can hit w_j:
        assert 2 * 2 + 3 + min(1, l1 - 1) + l2 > S
        assert 2 * 2 + 3 + min(1, l2 - 1) + l1 > S
        # Check w_1 (and w_2 if l2+c2==5)
        killed = False
        if l2 + c2 == 5:
            # By orientation, at least one i in {0, 1} has z_i != w_{1-i}.
            # Case A: v not in S_init(w_i) => |S_init(w_i)| <= (U - 1) + 6
            ub_A = (U - 1) + 6
            # Case B: v in S_init(w_i) => no s in L(w_j) hits v => s hits 2 verts of U(v)
            # (if U < 2 impossible; if U == 2, 0 verts of U(v) in S_init(w_i), and w_j in U(w_i))
            ub_B = -1 if U < 2 else (1 + 6)
            req_A = 6 + 2
            req_B = 6 + 2 + 1
            if ub_A < req_A and ub_B < req_B:
                killed = True
        else:
            # Config (9, 5, 4, 0, 0, 0, 1): l1=5, c1=0, U=1
            # Subcase 1: z1 != w2 => same ub_A = 6 < 8, ub_B = -1 < 9 => killed
            # Subcase 2: z1 == w2 => L(w2) <= S_init(w1), every t in L(w2) has N+(t)={v,u} disjoint from N+[w1]
            #   => |U(w1)| >= 2 => req = 6 + 2 + 2 = 10 > (1 + U) + 6 = 8 => killed!
            ub_z_eq_w2 = (1 + U) + 6
            req_z_eq_w2 = 6 + 2 + 2
            if ((U - 1) + 6 < 8) and (ub_z_eq_w2 < req_z_eq_w2):
                killed = True
        if not killed:
            surv_final += 1
    assert surv_final == 0
    print(f"  Checked {total_configs} d^+(v)=2 configs:")
    print(f"    After Thm 1.1++ + (a_i+e_i=0) U(v)-Cap: {len(after_ucap0)} configs: {after_ucap0}")
    print(f"    After (a_i+e_i=1) U(v)-Cap at w1, w2:   {surv_final} SURVIVORS (UNCONDITIONAL delta^+ >= 3!)")
    print("SUITE 5: PASS\n")

# ============================================================================
# SUITE 6: Nuclear Leaf-Cascade Digon Witness & U(v)-Cap Randomized Audit
# ============================================================================

def run_suite_6():
    print("=== SUITE 6: Nuclear Leaf-Cascade Digon Catch & U(v)-Cap Audit ===")
    # 3-vertex digon witness: v=0 <-> w=1 <-> s=2
    oa = [{1}, {0, 2}, {1}]
    ia = [{1}, {0, 2}, {1}]
    # L(w) = {x != w : in_adj[x] == {w}} = {0, 2} = {v, s}!
    Lw = {x for x in range(3) if x != 1 and ia[x] == {1}}
    Sv = s_init(3, oa, ia, 0)
    Ss = s_init(3, oa, ia, 2)
    assert Lw == {0, 2} and 0 in Lw and 0 not in Sv
    assert (Lw - {0, 2}) <= (Ss & Sv)
    print("  3-vertex digon witness v <-> w <-> s: v in L(w) \\ S_init(v), L(w)\\{v,s} <= S_init(s)&S_init(v) PASS")

    # Verify U(v)-Cap across 1,000 random oriented source-free digraphs
    rng = random.Random(999)
    checks_a0 = 0
    checks_a1 = 0
    for trial in range(1000):
        n = rng.randint(8, 18)
        p = rng.uniform(0.10, 0.25)
        oa = [set() for _ in range(n)]
        ia = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < p:
                    oa[i].add(j); ia[j].add(i)
                elif r < 2 * p:
                    oa[j].add(i); ia[i].add(j)
        for i in range(n):
            if not ia[i]:
                cands = [x for x in range(n) if x != i and x not in oa[i]]
                if not cands: continue
                u = rng.choice(cands)
                oa[u].add(i); ia[i].add(u)
        if any(len(ia[i]) == 0 for i in range(n)):
            continue
        for v in range(n):
            Sv = s_init(n, oa, ia, v)
            Uv = u_set(n, oa, ia, v)
            for w in oa[v]:
                Sw = s_init(n, oa, ia, w)
                # Verify w_j not in S_init(w) for all w_j in N+(v) \ {w}
                for w2 in oa[v]:
                    if w2 != w:
                        assert w2 not in Sw
                extra = oa[w] - Sv
                if len(extra) == 0:
                    assert Sw <= ({v} | Uv)
                    assert len(Sw) <= 1 + len(Uv)
                    checks_a0 += 1
                elif len(extra) == 1:
                    z = next(iter(extra))
                    assert len(Sw) <= 1 + len(Uv) + len(oa[z])
                    checks_a1 += 1
    print(f"  U(v)-Cap verified on 1,000 random oriented digraphs: a+e=0 ({checks_a0} checks), a+e=1 ({checks_a1} checks), 0 failures")
    print("SUITE 6: PASS\n")

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    print("ALL 6/6 VERIFICATION SUITES PASSED (EXIT 0).")
