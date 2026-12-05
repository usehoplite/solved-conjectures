import random
from fractions import Fraction
from probe_scc_and_singleqk import exact_joint_strong_sim_lp, get_b_relaxed_qks

def sources_mask(n, out_mask):
    has_in = 0
    for u in range(n):
        has_in |= out_mask[u]
    return ((1 << n) - 1) ^ has_in

def construct_b_relaxed_dist(n, out_mask, B_mask):
    """
    Constructive implementation of the Source-Peeling Lemma!
    Returns a dict {q_mask: Fraction prob} over B-relaxed QKs of (n, out_mask, B_mask),
    calling exact_joint_strong_sim_lp ONLY when the induced subdigraph is SOURCE-FREE!
    """
    if n == 0:
        return {0: Fraction(1)}
    S = sources_mask(n, out_mask)
    assert (S & ~B_mask) == 0, "S(H) must be subset of B!"
    if S == 0:
        # Source-free base case: solve ordinary JointStrongSim on H (B=0)
        qks, co = get_b_relaxed_qks(n, out_mask, 0)
        t_val, p, _ = exact_joint_strong_sim_lp(n, qks, co)
        assert t_val >= 0, f"Source-free subdigraph failed JointStrongSim! t={t_val}"
        return {qks[i]: p[i] for i in range(len(qks)) if p[i] > 0}

    # Pick first source s in S
    s = (S & -S).bit_length() - 1
    out_s = out_mask[s]
    # Branch 1: put s in Q, delete N+[s]
    del1 = (1 << s) | out_s
    rem1 = [v for v in range(n) if not ((del1 >> v) & 1)]
    n2_s = 0
    tmp = out_s
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        n2_s |= out_mask[u]
        tmp ^= lsb
    B1_orig = B_mask | n2_s

    def recurse_on(rem_list, B_orig):
        k = len(rem_list)
        if k == 0:
            return {0: Fraction(1)}
        idx = {v: i for i, v in enumerate(rem_list)}
        sub_out = [0] * k
        sub_B = 0
        for i, v in enumerate(rem_list):
            if (B_orig >> v) & 1:
                sub_B |= 1 << i
            for j, w in enumerate(rem_list):
                if (out_mask[v] >> w) & 1:
                    sub_out[i] |= 1 << j
        sub_dist = construct_b_relaxed_dist(k, sub_out, sub_B)
        lifted = {}
        for q_sub, prob in sub_dist.items():
            q_orig = 0
            for i, v in enumerate(rem_list):
                if (q_sub >> i) & 1:
                    q_orig |= 1 << v
            lifted[q_orig] = lifted.get(q_orig, Fraction(0)) + prob
        return lifted

    dist1 = recurse_on(rem1, B1_orig)

    # Branch 2: exclude s. Let H2 = H - s, W = S(H2) \ B.
    rem_H2 = [v for v in range(n) if v != s]
    # Compute sources of H2
    has_in_H2 = 0
    for u in rem_H2:
        has_in_H2 |= out_mask[u]
    S_H2 = 0
    for v in rem_H2:
        if not ((has_in_H2 >> v) & 1):
            S_H2 |= 1 << v
    W = S_H2 & ~B_mask
    # Delete s, W, and N+_{H2}(W)
    out_W = 0
    tmp = W
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        out_W |= out_mask[u]
        tmp ^= lsb
    del2 = (1 << s) | W | out_W
    rem2 = [v for v in range(n) if not ((del2 >> v) & 1)]
    n2_W = 0
    tmp = out_W
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        n2_W |= out_mask[u]
        tmp ^= lsb
    B2_orig = B_mask | n2_W
    dist2 = recurse_on(rem2, B2_orig)

    # Combine 1/2 * ({s} u dist1) + 1/2 * (W u dist2)
    res = {}
    for q, prob in dist1.items():
        q_full = q | (1 << s)
        res[q_full] = res.get(q_full, Fraction(0)) + prob * Fraction(1, 2)
    for q, prob in dist2.items():
        q_full = q | W
        res[q_full] = res.get(q_full, Fraction(0)) + prob * Fraction(1, 2)
    return res

def verify_b_relaxed_dist(n, out_mask, B_mask, dist):
    assert sum(dist.values()) == 1
    p_in = [Fraction(0)] * n
    p_co = [Fraction(0)] * n
    full = (1 << n) - 1
    need = full ^ B_mask
    for q, prob in dist.items():
        assert prob >= 0
        # Check independence
        n1 = 0
        tmp = q
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            n1 |= out_mask[u]
            tmp ^= lsb
        assert (n1 & q) == 0, "Not independent!"
        co = q | n1
        n2 = 0
        tmp = n1
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            n2 |= out_mask[u]
            tmp ^= lsb
        assert ((co | n2) & need) == need, "Not 2-reaching need!"
        for v in range(n):
            if (q >> v) & 1:
                p_in[v] += prob
            if (co >> v) & 1:
                p_co[v] += prob
    for v in range(n):
        assert p_in[v] <= Fraction(1, 2), f"v={v} p_in={p_in[v]}"
        assert p_co[v] >= Fraction(1, 2), f"v={v} p_co={p_co[v]}"

# Test constructive Source-Peeling on 300 random (H, B) with S(H) <= B, n=3..7
rng = random.Random(777)
for trial in range(300):
    n = rng.randint(3, 7)
    out = [0] * n
    p_arc = rng.choice([0.1, 0.2, 0.35, 0.5])
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p_arc:
                out[u] |= 1 << v
    B = sources_mask(n, out)
    dist = construct_b_relaxed_dist(n, out, B)
    verify_b_relaxed_dist(n, out, B, dist)
print("Constructive Source-Peeling Lemma: 300/300 EXACT PASS!")

# Now test Single-QK Joint Condition on ALL oriented circulants of order n=3..15!
print("\nTesting Single-QK Joint Condition on oriented circulants n=3..15...")
circ_tested = 0
circ_fails = 0
for n in range(3, 16):
    # Generate subsets S of {1..n-1} with S cap (-S) = empty (oriented) and S nonempty
    half = list(range(1, (n + 1) // 2))
    # For each pair {d, n-d}, choose 0 (neither), 1 (d), or 2 (n-d)
    # To keep fast for n=15, sample or enumerate for small n
    if n <= 11:
        choices = list(range(3 ** len(half)))
    else:
        choices = [rng.randrange(3 ** len(half)) for _ in range(80)]
    for code in choices:
        S = []
        tmp = code
        for d in half:
            c = tmp % 3
            tmp //= 3
            if c == 1:
                S.append(d)
            elif c == 2:
                S.append(n - d)
        if not S:
            continue
        out = [0] * n
        for u in range(n):
            for d in S:
                out[u] |= 1 << ((u + d) % n)
        # Check if there is a single QK with 2|Q| <= n and 2|N+[Q]| >= n
        qks, co = get_b_relaxed_qks(n, out, 0)
        ok = any(2 * q.bit_count() <= n and 2 * c.bit_count() >= n for q, c in zip(qks, co))
        circ_tested += 1
        if not ok:
            circ_fails += 1
            print(f"  CIRCULANT SINGLE-QK FAIL: n={n}, S={S}")
print(f"Oriented circulants n=3..15: {circ_fails}/{circ_tested} failures of Single-QK Joint Condition!")
