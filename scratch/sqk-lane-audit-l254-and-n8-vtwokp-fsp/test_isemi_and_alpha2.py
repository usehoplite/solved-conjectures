import random
from fractions import Fraction

def is_qk(adj, n, q_mask):
    # check independent
    for u in range(n):
        if (q_mask >> u) & 1:
            if adj[u] & q_mask:
                return False
    n1 = q_mask
    for u in range(n):
        if (q_mask >> u) & 1:
            n1 |= adj[u]
    n2 = n1
    for u in range(n):
        if (n1 >> u) & 1:
            n2 |= adj[u]
    return n2 == (1 << n) - 1

def cov_mask(adj, n, q_mask):
    n1 = q_mask
    for u in range(n):
        if (q_mask >> u) & 1:
            n1 |= adj[u]
    return n1

def i_semi_dual_qk(adj, n, I_set, w):
    """
    Constructive proof of the I u Semicomplete Quantitative Coverage Theorem:
    Given D = I u S (I independent, S semicomplete) and weights w >= 0,
    returns a QK Q of D with |Q| <= |I| + 1 and w(N+[Q]) >= ((n+1)/(2n)) * sum(w).
    """
    I_mask = 0
    for z in I_set:
        I_mask |= (1 << z)
    S_list = [u for u in range(n) if not ((I_mask >> u) & 1)]
    full = (1 << n) - 1

    # For each u in S, compute I0(u) = {z in I : u -/-> z and z -/-> u}
    Q_of = {}
    A_of = {}
    for z in I_set:
        Q_of[z] = I_mask
        A_of[z] = cov_mask(adj, n, I_mask)
    for u in S_list:
        i0 = 0
        for z in I_set:
            if not ((adj[u] >> z) & 1) and not ((adj[z] >> u) & 1):
                i0 |= (1 << z)
        qm = (1 << u) | i0
        Q_of[u] = qm
        A_of[u] = cov_mask(adj, n, qm)

    # Identify bad set B = {b in S : some z in I not reachable from Q_of[b] in <= 2 steps}
    B = set()
    witness_z = {}
    for b in S_list:
        n1 = A_of[b]
        n2 = n1
        for x in range(n):
            if (n1 >> x) & 1:
                n2 |= adj[x]
        missing_I = I_mask & (~n2)
        if missing_I:
            B.add(b)
            # pick any witness z in missing_I
            z = (missing_I & -missing_I).bit_length() - 1
            witness_z[b] = z
            # verify z -> b
            assert (adj[z] >> b) & 1, f"Witness z={z} does not have arc to b={b}!"

    V_prime = [u for u in range(n) if u not in B]
    vp_mask = 0
    for u in V_prime:
        vp_mask |= (1 << u)

    # Modified weights w_tilde on V_prime
    wt = {u: w[u] for u in V_prime}
    for b in B:
        wt[witness_z[b]] += w[b]

    # Verify w(A(u)) >= wt(A(u) cap V') for all u in V'
    for u in V_prime:
        w_au = sum(w[x] for x in range(n) if (A_of[u] >> x) & 1)
        wt_au = sum(wt[x] for x in V_prime if (A_of[u] >> x) & 1)
        assert w_au >= wt_au, f"Weight transfer failed for u={u}: {w_au} < {wt_au}"

    # Lexicographic maximizer of (wt(A(u) cap V'), |A(u) cap V'|) over V'
    best_u = max(
        V_prime,
        key=lambda u: (
            sum(wt[x] for x in V_prime if (A_of[u] >> x) & 1),
            (A_of[u] & vp_mask).bit_count(),
        ),
    )
    Q = Q_of[best_u]
    assert is_qk(adj, n, Q), f"Returned Q={Q} for best_u={best_u} is NOT a QK!"
    w_cov = sum(w[x] for x in range(n) if (A_of[best_u] >> x) & 1)
    total_w = sum(w)
    bound = Fraction(n + 1, 2 * n) * total_w
    assert w_cov >= bound, f"Coverage bound failed: {w_cov} < {bound}"
    assert Q.bit_count() <= len(I_set) + 1
    return Q, w_cov

rng = random.Random(261)
tested = 0
for k in [0, 1, 2, 3, 4]:
    for m in [1, 2, 3, 4, 5, 6]:
        n = k + m
        if n < 2 or n > 10:
            continue
        for trial in range(25):
            adj = [0] * n
            # S = [0..m-1] semicomplete with random digons
            for i in range(m):
                for j in range(i + 1, m):
                    r = rng.randint(1, 3) # 1: i->j, 2: j->i, 3: digon
                    if r & 1: adj[i] |= (1 << j)
                    if r & 2: adj[j] |= (1 << i)
            # I = [m..n-1] independent, arbitrary arcs to/from S
            for i in range(m):
                for z in range(m, n):
                    r = rng.randint(0, 3)
                    if r & 1: adj[i] |= (1 << z)
                    if r & 2: adj[z] |= (1 << i)
            # Random rational weights including sparse/adversarial
            if trial % 3 == 0:
                w = [Fraction(rng.randint(0, 2)) for _ in range(n)]
                if sum(w) == 0: w[0] = Fraction(1)
            else:
                w = [Fraction(rng.randint(0, 10), rng.randint(1, 5)) for _ in range(n)]
                if sum(w) == 0: w[0] = Fraction(1)
            i_semi_dual_qk(adj, n, list(range(m, n)), w)
            tested += 1

print(f"I u Semicomplete constructive dual proof PASSED {tested}/{tested} exact Fraction tests (k=0..4, m=1..6, arbitrary digons, non-SF included)!")
EOF
