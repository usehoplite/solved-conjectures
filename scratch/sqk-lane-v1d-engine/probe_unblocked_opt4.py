import random
from fractions import Fraction
from probe_unblocked_v1d import (
    get_in, is_local_in_king, is_lik_covered, lemma1_is,
    reach1_mask, reach2_mask, cl_at_t, verify_v1d_qk
)

def is_unblocked(n, out):
    in_m = get_in(n, out)
    return all(is_local_in_king(n, out, in_m, u) for u in range(n))

def test_options(unblocked_only=True, trials=5000):
    random.seed(999)
    total = 0
    fails = 0
    fail_exs = []
    for _ in range(trials):
        n = random.randint(5, 8)
        out = [0] * n
        p = random.uniform(0.25, 0.55)
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < p:
                    out[u] |= (1 << v)
        if unblocked_only:
            if not is_unblocked(n, out):
                continue
            in_m = get_in(n, out)
            if any(in_m[v] == 0 for v in range(n)):
                continue
        else:
            if not is_lik_covered(n, out):
                continue
            in_m = get_in(n, out)
        liks = [u for u in range(n) if is_local_in_king(n, out, in_m, u)]
        lik_set = set(liks)
        verts = list(range(n))
        random.shuffle(verts)
        I = []
        for v in verts:
            if all(not (out[v] & (1 << u)) and not (out[u] & (1 << v)) for u in I):
                I.append(v)
        if not I:
            continue
        ws = [random.randint(1, 10) for _ in I]
        tot = sum(ws)
        w = {v: Fraction(ws[i], tot) for i, v in enumerate(I)}
        t = random.randrange(n)
        total += 1

        w_prime = {}
        for v in I:
            cands = [u for u in liks if (out[u] & (1 << v))]
            u = random.choice(cands)
            w_prime[u] = w_prime.get(u, Fraction(0)) + w[v]
        U_list = list(w_prime.keys())
        full = (1 << n) - 1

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
                Q_sub = cl_at_t(n, out, R | (1 << t), t)
                F = S_m | Q_sub
                if verify_v1d_qk(n, out, t, F):
                    wf = sum(w.get(v, Fraction(0)) for v in range(n) if F & (1 << v))
                    if wf <= Fraction(1, 2):
                        return True
            return False

        ok = False
        # Option 1 & 2: S0 = lemma1(U, w')
        S0 = lemma1_is(n, out, U_list, w_prime)
        if try_lift(sum(1 << u for u in S0)):
            ok = True
        # Option 3: force u_t in S (for lik u_t in N^-(t))
        if not ok:
            for u_t in liks:
                if out[u_t] & (1 << t):
                    rem_U = [u for u in U_list if u != u_t and not (out[u_t] & (1 << u)) and not (out[u] & (1 << u_t))]
                    S1 = [u_t] + lemma1_is(n, out, rem_U, w_prime)
                    if try_lift(sum(1 << u for u in S1)):
                        ok = True
                        break
        # Option 4: force t in S (if t is lik)
        if not ok and t in lik_set:
            rem_U = [u for u in U_list if u != t and not (out[t] & (1 << u)) and not (out[u] & (1 << t))]
            S2 = [t] + lemma1_is(n, out, rem_U, w_prime)
            if try_lift(sum(1 << u for u in S2)):
                ok = True
        # Option 5: Lemma 0 directly on D at t
        if not ok:
            F0 = cl_at_t(n, out, full, t)
            if verify_v1d_qk(n, out, t, F0):
                wf = sum(w.get(v, Fraction(0)) for v in range(n) if F0 & (1 << v))
                if wf <= Fraction(1, 2):
                    ok = True
        if not ok:
            fails += 1
            if len(fail_exs) < 3:
                fail_exs.append((n, out, t, I, w))
    print(f"unblocked_only={unblocked_only}: total={total}, fails={fails}")
    for ex in fail_exs:
        print("  FAIL:", ex)

test_options(unblocked_only=True, trials=5000)
test_options(unblocked_only=False, trials=5000)
