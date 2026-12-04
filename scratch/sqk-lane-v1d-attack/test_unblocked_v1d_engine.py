from fractions import Fraction
import random
from probe_v1d_fsqk import is_unblocked, is_source_free, all_qks

def lemma1_is(verts, out, w):
    """Exact 6-line Lemma 1: returns IS S subseteq verts with w(N^+_H[S]) > w(verts)/2."""
    rem = set(verts)
    S = []
    while rem:
        # Remove zero-weight vertices? Keep only w(v) > 0? Wait: if all rem have w=0, stop!
        pos = [v for v in rem if w[v] > 0]
        if not pos:
            break
        best_v = None
        for v in pos:
            np = sum(w[x] for x in rem if x == v or ((out[v] >> x) & 1))
            nm_only = sum(w[x] for x in rem if x != v and ((out[x] >> v) & 1) and not ((out[v] >> x) & 1))
            if np > nm_only:
                best_v = v
                break
        assert best_v is not None
        S.append(best_v)
        # Delete N_H[best_v]
        rem = {x for x in rem if x != best_v and not ((out[best_v] >> x) & 1) and not ((out[x] >> best_v) & 1)}
    return S

def cl_at_t(verts, out, t):
    """3-line Chvatal-Lovasz starting at t (returns QK Q of D[verts] with t in N^+[Q])."""
    verts = set(verts)
    if not verts:
        return set()
    assert t in verts
    # Delete N^+[t]
    rem = {x for x in verts if x != t and not ((out[t] >> x) & 1)}
    # Standard CL on rem
    def cl(V):
        if not V: return set()
        v = next(iter(V))
        V2 = {x for x in V if x != v and not ((out[v] >> x) & 1)}
        Q = cl(V2)
        if not any((out[q] >> v) & 1 for q in Q):
            Q.add(v)
        return Q
    Q = cl(rem)
    if not any((out[q] >> t) & 1 for q in Q):
        Q.add(t)
    return Q

def lift_unblocked(n, out, S, t):
    """2-step lift of unblocked IS S, using CL-at-t on remainder when t not in N^{++}[S] (or t not in N^-(S))."""
    n1 = set(S)
    for s in S:
        for v in range(n):
            if (out[s] >> v) & 1: n1.add(v)
    n2 = set(n1)
    for u in n1:
        for v in range(n):
            if (out[u] >> v) & 1: n2.add(v)
    rem = set(range(n)) - n2
    if t in n1:
        Q2 = cl_at_t(rem, out, next(iter(rem))) if rem else set()
        return set(S) | Q2, True
    elif t in rem:
        Q2 = cl_at_t(rem, out, t)
        return set(S) | Q2, True
    else:
        # t in n2 \ n1
        if not any((out[t] >> s) & 1 for s in S):
            Q2 = cl_at_t(rem | {t}, out, t)
            return set(S) | Q2, True
        return None, False

def check_engine_on_instance(n, out, t, I, w_I):
    # Push weight w_I on IS I back to in-cover U subseteq V \ I
    U = set()
    w_U = [Fraction(0)] * n
    for q in I:
        # pick first in-neighbor u_q
        u_q = next(u for u in range(n) if (out[u] >> q) & 1)
        U.add(u_q)
        w_U[u_q] += w_I[q]
    total_w = sum(w_I[q] for q in I)

    # Try 3 options:
    # Option 0: Lemma 1 on U
    S0 = lemma1_is(U, out, w_U)
    F0, ok0 = lift_unblocked(n, out, S0, t)
    if ok0 and sum(w_I[q] for q in F0 if q in I) <= total_w / 2:
        return True, "opt0"

    # Option 1: Force t in S (if t not in I, or even if t in I!)
    rem1 = {u for u in U if u != t and not ((out[t] >> u) & 1) and not ((out[u] >> t) & 1)}
    S1 = [t] + lemma1_is(rem1, out, w_U)
    F1, ok1 = lift_unblocked(n, out, S1, t)
    if ok1 and sum(w_I[q] for q in F1 if q in I) <= total_w / 2:
        return True, "opt1_t"

    # Option 2: Force any a in N^-(t) into S
    for a in range(n):
        if (out[a] >> t) & 1:
            rem2 = {u for u in U if u != a and not ((out[a] >> u) & 1) and not ((out[u] >> a) & 1)}
            S2 = [a] + lemma1_is(rem2, out, w_U)
            F2, ok2 = lift_unblocked(n, out, S2, t)
            if ok2 and sum(w_I[q] for q in F2 if q in I) <= total_w / 2:
                return True, "opt2_a"

    return False, "FAIL"

rng = random.Random(2026)
tested = 0
fails = 0
counts = {}
for n in [4, 5, 6, 7, 8]:
    for _ in range(400):
        p = rng.uniform(0.3, 0.7)
        out = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p: out[u] |= (1 << v)
        if not is_source_free(n, out) or not is_unblocked(n, out): continue
        # Find a random maximal independent set I and random weights (including extreme weights!)
        verts = list(range(n))
        rng.shuffle(verts)
        I = []
        for v in verts:
            if all(not ((out[v] >> x) & 1) and not ((out[x] >> v) & 1) for x in I):
                I.append(v)
        for mode in range(2):
            w_I = [Fraction(0)] * n
            if mode == 0:
                for q in I: w_I[q] = Fraction(rng.randint(1, 10))
            else:
                # Extreme weight on one vertex!
                w_I[I[0]] = Fraction(100)
                for q in I[1:]: w_I[q] = Fraction(1)
            for t in range(n):
                tested += 1
                ok, tag = check_engine_on_instance(n, out, t, I, w_I)
                counts[tag] = counts.get(tag, 0) + 1
                if not ok:
                    fails += 1
                    if fails <= 3:
                        print(f"ENGINE FAIL! n={n}, t={t}, I={I}, w_I={[w_I[q] for q in I]}, out={out}")
print(f"Tested={tested}, fails={fails}, breakdown={counts}")
