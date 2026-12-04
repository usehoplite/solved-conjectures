from fractions import Fraction
import random

# 1. Exact Fraction check of Lane 158 Thm 3.1 (Step 1 out-arc discharging)
# Sender states: (d_in, mu, is_v1, d_out)
# Constraints:
# - d_in in 1..6, mu in 0..6
# - Lemma 3.1a: if is_v1 == 0 (V0) and d_out == 1, then d_in >= 3, and if d_in == 3 then mu <= 1.
# - Wait: what is c0?
#   c0 = mu - d_in - (3 if is_v1 else 2)
# Discharging rule (Step 1):
#   - u in W1: if c0 > 0, send 1 per out-arc; if V0 and mu == 3 (c0 == 0, d_out >= 2), send 1/2 per out-arc.
#   - u in W2: if c0 > 0, send 1 per out-arc.
#   - u in W3: if c0 > 0 (must be V0, mu=6, d_out>=2), send 1/2 per out-arc.
#   - else: send 0.

def step1_send(d_in, mu, is_v1):
    c0 = mu - d_in - (3 if is_v1 else 2)
    if d_in == 1:
        if c0 > 0:
            return Fraction(1)
        if not is_v1 and mu == 3:
            return Fraction(1, 2)
        return Fraction(0)
    if d_in == 2 and c0 > 0:
        return Fraction(1)
    if d_in == 3 and c0 > 0:
        return Fraction(1, 2)
    return Fraction(0)

# Check ALL valid (d_in, mu, is_v1, d_out, in_sender_profile)
# where in_sender_profile = (a1, a2, a3, a0) with a1+a2+a3+a0 = d_in
# Constraint: if a1 > 0 => mu <= 1; elif a2 > 0 => mu <= 2; elif a3 > 0 => mu <= 3.
# Also if d_in == 1: a1=1 => p(u) in W1 => mu = 1; a2=1 => mu = 2; a3=1 => mu = 3; a0=1 => mu in 1..6.
# Note: actually if a0 = 0 and a1+a2+a3 > 0, min_in_deg is exact for d_in=1.
# More generally, if a1>0 then mu<=1; if a1=0, a2>0 then mu<=2; if a1=a2=0, a3>0 then mu<=3.
# Let's check for d_out in {1, 2, 3} (higher d_out only reduces c1 since send >= 0).

positive_states = []
total_states = 0
for d_in in range(1, 7):
    for a1 in range(d_in + 1):
        for a2 in range(d_in - a1 + 1):
            for a3 in range(d_in - a1 - a2 + 1):
                a0 = d_in - a1 - a2 - a3
                max_mu = 6
                if a1 > 0: max_mu = 1
                elif a2 > 0: max_mu = 2
                elif a3 > 0: max_mu = 3
                for mu in range(0, max_mu + 1):
                    # For d_in == 1, if a3 == 1 then p(u) in W3 so mu == 3
                    if d_in == 1 and a3 == 1 and mu != 3:
                        continue
                    if d_in == 1 and a2 == 1 and mu != 2:
                        continue
                    if d_in == 1 and a1 == 1 and mu != 1:
                        continue
                    for is_v1 in (0, 1):
                        for d_out in (1, 2, 3):
                            # Lemma 3.1a constraint
                            if not is_v1 and d_out == 1:
                                if d_in < 3:
                                    continue
                                if d_in == 3 and mu > 1:
                                    continue
                            total_states += 1
                            c0 = mu - d_in - (3 if is_v1 else 2)
                            recv = Fraction(a1) + Fraction(a2) + Fraction(a3, 2)
                            sent = step1_send(d_in, mu, is_v1) * d_out
                            c1 = c0 + recv - sent
                            if c1 > 0:
                                positive_states.append((d_in, mu, is_v1, d_out, (a1, a2, a3, a0), c1))

print(f"Step 1 exhaustive check: {total_states} states checked, {len(positive_states)} positive:")
for st in positive_states:
    print("  POS:", st)

# 2. Constructive check of (S_iso u I_cov) Clean-Source Domination Exclusion
def has_qk_size_le(n, adj, limit):
    # Backtracking for QK of size <= limit (for small n <= 14)
    # adj[u] is bitmask of N^+(u)
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    full = (1 << n) - 1
    reach2 = [0] * n
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lb = m & -m
            w = lb.bit_length() - 1
            r |= adj[w]
            m ^= lb
        reach2[u] = r
    # Simple recursion
    def rec(idx, q_mask, q_size, cov_mask):
        if cov_mask == full:
            return q_mask
        if q_size == limit or idx == n:
            return None
        # Try skipping or adding
        # Better: pick an uncovered vertex or iterate
        for u in range(idx, n):
            if (q_mask & (adj[u] | in_adj[u])) == 0:
                res = rec(u + 1, q_mask | (1 << u), q_size + 1, cov_mask | reach2[u])
                if res is not None:
                    return res
        return None
    return rec(0, 0, 0, 0)

def greedy_peel(n, adj, v):
    # Returns Q0, R0, S_iso, I_cov, D_prime_verts
    in_adj = [0] * n
    for u in range(n):
        for w in range(n):
            if (adj[u] >> w) & 1:
                in_adj[w] |= (1 << u)
    full = (1 << n) - 1
    nv_plus = (1 << v) | adj[v]
    U = full ^ nv_plus
    Q0 = 0
    R0 = 0
    while True:
        # Find a source of D[U] with d^+_{D[U]}(q) >= 1
        found = -1
        m = U
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            m ^= lb
            if (in_adj[u] & U) == 0 and (adj[u] & U) != 0:
                found = u
                break
        if found == -1:
            break
        Q0 |= (1 << found)
        removed = (1 << found) | (adj[found] & U)
        R0 |= removed
        U ^= removed
    # Now every source of D[U] is isolated in D[U]
    S_iso = 0
    I_cov = 0
    m = U
    r0_minus_q0 = R0 ^ Q0
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        m ^= lb
        if (in_adj[u] & U) == 0:
            assert (adj[u] & U) == 0
            if (in_adj[u] & r0_minus_q0) != 0:
                I_cov |= (1 << u)
            else:
                S_iso |= (1 << u)
    Dp = U ^ S_iso ^ I_cov
    return Q0, R0, S_iso, I_cov, Dp

rng = random.Random(42)
lifts_tested = 0
lifts_icov = 0
lifts_siso = 0
for trial in range(500):
    n = rng.choice([7, 8, 9, 10, 11, 12])
    adj = [0] * n
    # Make random source-free digraph (digons and sinks allowed!)
    for u in range(n):
        for w in range(n):
            if u != w and rng.random() < 0.25:
                adj[u] |= (1 << w)
    # Ensure source-free
    in_deg = [0] * n
    for u in range(n):
        for w in range(n):
            if (adj[u] >> w) & 1:
                in_deg[w] += 1
    for w in range(n):
        if in_deg[w] == 0:
            u = rng.choice([x for x in range(n) if x != w])
            adj[u] |= (1 << w)
    for v in range(n):
        if adj[v] == 0:
            continue
        Q0, R0, S_iso, I_cov, Dp = greedy_peel(n, adj, v)
        cand = S_iso | I_cov
        m = cand
        while m:
            lb = m & -m
            s = lb.bit_length() - 1
            m ^= lb
            if (adj[v] & adj[s]) == adj[v]:
                # Found dominating s in S_iso u I_cov!
                # Construct Q' on Dp
                dp_list = [i for i in range(n) if (Dp >> i) & 1]
                if len(dp_list) == 0:
                    Qp = 0
                else:
                    idx_map = {u: i for i, u in enumerate(dp_list)}
                    sub_adj = [0] * len(dp_list)
                    for i, u in enumerate(dp_list):
                        for j, w in enumerate(dp_list):
                            if (adj[u] >> w) & 1:
                                sub_adj[i] |= (1 << j)
                    sub_q = has_qk_size_le(len(dp_list), sub_adj, len(dp_list) // 2)
                    assert sub_q is not None
                    Qp = 0
                    for i, u in enumerate(dp_list):
                        if (sub_q >> i) & 1:
                            Qp |= (1 << u)
                # Construct Q2 = Q0 | Qp | {s}
                Q2 = Q0 | Qp | (1 << s)
                # Check independence of Q2
                for x in range(n):
                    if (Q2 >> x) & 1:
                        assert (adj[x] & Q2) == 0, "Q2 not independent!"
                # Compute reach2 of Q2
                r1 = Q2
                for x in range(n):
                    if (Q2 >> x) & 1:
                        r1 |= adj[x]
                r2 = r1
                for x in range(n):
                    if (r1 >> x) & 1:
                        r2 |= adj[x]
                full = (1 << n) - 1
                if (r2 >> v) & 1:
                    assert r2 == full
                    Q_final = Q2
                else:
                    Q3 = Q0 | Qp | (1 << v)
                    for x in range(n):
                        if (Q3 >> x) & 1:
                            assert (adj[x] & Q3) == 0, "Q3 not independent!"
                    r1 = Q3
                    for x in range(n):
                        if (Q3 >> x) & 1:
                            r1 |= adj[x]
                    r2 = r1
                    for x in range(n):
                        if (r1 >> x) & 1:
                            r2 |= adj[x]
                    assert r2 == full
                    Q_final = Q3
                assert 2 * Q_final.bit_count() <= n - 1
                lifts_tested += 1
                if (I_cov >> s) & 1:
                    lifts_icov += 1
                else:
                    lifts_siso += 1
                break

print(f"Constructive (S_iso u I_cov) Clean-Dom lifts verified: {lifts_tested} total ({lifts_siso} S_iso, {lifts_icov} I_cov), ALL with 2|Q| <= n-1!")
