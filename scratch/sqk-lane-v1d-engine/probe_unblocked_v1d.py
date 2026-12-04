import random
from fractions import Fraction

def get_in(n, out):
    in_m = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_m[v] |= (1 << u)
            m ^= lsb
    return in_m

def is_local_in_king(n, out, in_m, u):
    n1 = out[u]
    n2 = 0
    m = n1
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        n2 |= out[v]
        m ^= lsb
    return (in_m[u] & ~((1 << u) | n1 | n2)) == 0

def local_in_kings(n, out):
    in_m = get_in(n, out)
    return [u for u in range(n) if is_local_in_king(n, out, in_m, u)]

def is_lik_covered(n, out):
    in_m = get_in(n, out)
    liks = set(u for u in range(n) if is_local_in_king(n, out, in_m, u))
    lik_mask = sum(1 << u for u in liks)
    return all((in_m[v] & lik_mask) != 0 for v in range(n))

def lemma1_is(n, out, U_list, w_prime):
    """Exact Lemma 1 constructive algorithm: returns IS S subset U_list with w'(N^+[S] n U) > w'(U)/2."""
    rem = set(v for v in U_list if w_prime.get(v, 0) > 0)
    S = []
    while rem:
        # find v in rem maximizing w'(N^+[v] n rem) - w'(N^-(v) \ N^+[v] n rem)
        best_v = None
        best_val = None
        for v in rem:
            n_plus = {u for u in rem if u == v or (out[v] & (1 << u))}
            n_minus_only = {u for u in rem if (out[u] & (1 << v)) and u not in n_plus}
            val = sum(w_prime[u] for u in n_plus) - sum(w_prime[u] for u in n_minus_only)
            if best_val is None or val > best_val:
                best_val = val
                best_v = v
        assert best_val > 0
        S.append(best_v)
        # remove N[best_v] from rem
        rem = {u for u in rem if u != best_v and not (out[best_v] & (1 << u)) and not (out[u] & (1 << best_v))}
    return S

def reach2_mask(out, S_mask):
    n1 = 0
    m = S_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n1 |= out[u]
        m ^= lsb
    n2 = 0
    m = n1
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n2 |= out[u]
        m ^= lsb
    return S_mask | n1 | n2

def reach1_mask(out, S_mask):
    n1 = 0
    m = S_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n1 |= out[u]
        m ^= lsb
    return S_mask | n1

def cl_at_t(n, out, sub_mask, t):
    """Lemma 0: returns a QK of D[sub_mask] that 1-dominates t (if t in sub_mask), or any QK if t not in sub_mask."""
    # recursive Chvatal-Lovasz
    def qk_any(mask):
        if mask == 0:
            return 0
        v = (mask & -mask).bit_length() - 1
        # delete N^+[v]
        rem = mask & ~((1 << v) | out[v])
        q = qk_any(rem)
        # if q has an arc to v, return q; else q | (1<<v)
        # check if any u in q has out[u] & (1<<v)
        m = q
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if out[u] & (1 << v):
                return q
            m ^= lsb
        return q | (1 << v)
    if not (sub_mask & (1 << t)):
        return qk_any(sub_mask)
    rem = sub_mask & ~((1 << t) | out[t])
    q = qk_any(rem)
    m = q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if out[u] & (1 << t):
            return q
        m ^= lsb
    return q | (1 << t)

def verify_v1d_qk(n, out, t, q):
    # independent
    for u in range(n):
        if (q & (1 << u)) and (out[u] & q):
            return False
    # 2-dominating
    if reach2_mask(out, q) != (1 << n) - 1:
        return False
    # 1-dominating t
    if not (reach1_mask(out, q) & (1 << t)):
        return False
    return True

# Test IDEA: On a local-in-king-covered digraph D with independent set I, weight w (sum 1), target t:
# Can we ALWAYS get w(Q) <= 1/2 using ONLY 2-step lifts from local-in-kings?
# Wait: what if we test:
# Option 1: S0 = Lemma1(U, w'). Lift S0 (if t in N^+[S0] or t not in N^{++}[S0]).
# Option 2: S0' = S0 with R' = R u {t}, Q' = cl_at_t(R', t), F = S0 u Q' (works if independent & w(F)<=1/2).
# Option 3: Force u_t in S: S1 = {u_t} u Lemma1(U \ N[u_t], w'). Lift S1.
# Option 4: What if we run Lemma 1 on U \ N^+_D(t) (forbidding out-neighbors of t from S!)?
#   WAIT A SECOND!!
#   HOLD EVERYTHING!! STOP AND THINK ABOUT OPTION 4!!
#   Why did R' = R u {t} fail to be independent?!
#   ONLY BECAUSE some s in S_0 had t -> s (i.e. s in N^+_D(t))!!
#   Wait: if we FORBID N^+_D(t) from S, we might lose weight from U n N^+_D(t)!
#   WAIT: What if we run Lemma 1 on U with a DIFFERENT tie-break or on (U \ N^+[t]) vs (U n N^+[t])?
#   NO! Even simpler: what if we put t in S when t is a local-in-king?!
#   Wait: let's test Options 1-3 + see if ANY instance fails Options 1-3, and inspect it!

random.seed(1234)
fails_123 = 0
total_tests = 0
fail_examples = []

for trial in range(3000):
    n = random.randint(5, 8)
    out = [0] * n
    p = random.uniform(0.25, 0.55)
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                out[u] |= (1 << v)
    if not is_lik_covered(n, out):
        continue
    in_m = get_in(n, out)
    liks = [u for u in range(n) if is_local_in_king(n, out, in_m, u)]
    lik_set = set(liks)
    # pick a random maximal IS I
    verts = list(range(n))
    random.shuffle(verts)
    I = []
    for v in verts:
        if all(not (out[v] & (1 << u)) and not (out[u] & (1 << v)) for u in I):
            I.append(v)
    if not I:
        continue
    # random weights on I
    ws = [random.randint(1, 10) for _ in I]
    tot = sum(ws)
    w = {v: Fraction(ws[i], tot) for i, v in enumerate(I)}
    t = random.randrange(n)
    total_tests += 1

    # build U and w'
    U_map = {}
    w_prime = {}
    for v in I:
        cands = [u for u in liks if (out[u] & (1 << v))]
        u = random.choice(cands)
        U_map[v] = u
        w_prime[u] = w_prime.get(u, Fraction(0)) + w[v]
    U_list = list(w_prime.keys())

    # Try Option 1 & 2: S0 = lemma1(U, w')
    S0 = lemma1_is(n, out, U_list, w_prime)
    S0_m = sum(1 << u for u in S0)
    full = (1 << n) - 1
    ok = False

    def try_lift(S_m):
        r1 = reach1_mask(out, S_m)
        r2 = reach2_mask(out, S_m)
        R = full & ~r2
        if (r1 & (1 << t)) or not (r2 & (1 << t)):
            Q_sub = cl_at_t(n, out, R, t)
            F = S_m | Q_sub
            if verify_v1d_qk(n, out, t, F):
                wf = sum(w.get(v, Fraction(0)) for v in range(n) if F & (1 << v))
                if wf <= Fraction(1, 2):
                    return True
        else:
            # try R' = R | (1<<t)
            Q_sub = cl_at_t(n, out, R | (1 << t), t)
            F = S_m | Q_sub
            if verify_v1d_qk(n, out, t, F):
                wf = sum(w.get(v, Fraction(0)) for v in range(n) if F & (1 << v))
                if wf <= Fraction(1, 2):
                    return True
        return False

    if try_lift(S0_m):
        ok = True
    # Try Option 3: for every lik u_t in N^-(t)
    if not ok:
        for u_t in liks:
            if out[u_t] & (1 << t):
                rem_U = [u for u in U_list if u != u_t and not (out[u_t] & (1 << u)) and not (out[u] & (1 << u_t))]
                S1 = [u_t] + lemma1_is(n, out, rem_U, w_prime)
                if try_lift(sum(1 << u for u in S1)):
                    ok = True
                    break
    if not ok:
        fails_123 += 1
        if len(fail_examples) < 5:
            fail_examples.append((n, out, t, I, w, U_map))

print(f"Tested {total_tests} LIK-covered (D, t, I, w), fails of Options 1-3: {fails_123}")
for ex in fail_examples[:2]:
    print("FAIL EX:", ex)
