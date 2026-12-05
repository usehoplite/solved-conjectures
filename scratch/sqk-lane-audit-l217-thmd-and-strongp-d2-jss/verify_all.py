#!/usr/bin/env python3
"""
SQK Lane 219 — Exact integer / fractions.Fraction verification suite.

Covers:
  Suite 1: Audit of Theorem B+ (L = 3, 4, 5 direct lifts + L = 6 induction)
  Suite 2: Audit of Theorem C + sharp 5-vertex OriSC Delta+-<=2 refutation of naive L=2 + L=1 refutation
  Suite 3: Audit of Theorem A+ (Iterative-Peeling Isolated-Bridge S = S_cov + S_add)
  Suite 4: Audit of Theorem D (2-Step Non-Isolated Bridge with A_2 != empty, Subcases D1 & D2)
  Suite 5: New JSS Reductions — Theorem C+ (4-cycle arc-reversal), Theorem A++ (coupled peeling),
           Theorem D+ (peeling + A1 perp A2), Theorem E (unconditional L-ear deletion, L >= 3)
  Suite 6: Deterministic Strong-P lifting under Sink-Deletion, Thm A/A+/A++, Thm B/B+, Thm C/C+, Thm D/D+, Thm E
"""

from fractions import Fraction
import random
from collections import defaultdict

HALF = Fraction(1, 2)
ONE = Fraction(1, 1)
ZERO = Fraction(0, 1)


# ---------------------------------------------------------------------------
# Core Digraph, QK, JSS, and Strong-P Utilities (exact arithmetic)
# ---------------------------------------------------------------------------

class Digraph:
    def __init__(self, vertices, arcs):
        self.V = sorted(set(vertices))
        self.Vset = set(self.V)
        self.out = {v: set() for v in self.V}
        self.inn = {v: set() for v in self.V}
        for u, v in arcs:
            assert u in self.Vset and v in self.Vset and u != v, f"Invalid arc {(u, v)}"
            self.out[u].add(v)
            self.inn[v].add(u)

    def is_source_free(self):
        return len(self.V) > 0 and all(len(self.inn[v]) >= 1 for v in self.V)

    def is_oriented(self):
        return all(u not in self.out[v] for u in self.V for v in self.out[u])

    def is_strongly_connected(self):
        if not self.V:
            return False
        s = self.V[0]
        for adj in (self.out, self.inn):
            vis = {s}
            stack = [s]
            while stack:
                u = stack.pop()
                for w in adj[u]:
                    if w not in vis:
                        vis.add(w)
                        stack.append(w)
            if len(vis) != len(self.V):
                return False
        return True

    def is_independent(self, Q):
        Q = set(Q)
        for u in Q:
            if self.out[u] & Q:
                return False
        return True

    def nplus_closed(self, Q):
        res = set(Q)
        for u in Q:
            res |= self.out[u]
        return res

    def nplusplus_closed(self, Q):
        n1 = self.nplus_closed(Q)
        res = set(n1)
        for u in n1:
            res |= self.out[u]
        return res

    def is_qk(self, Q):
        Q = set(Q)
        return Q.issubset(self.Vset) and self.is_independent(Q) and self.nplusplus_closed(Q) == self.Vset

    def all_qks(self):
        V = self.V
        n = len(V)
        res = []
        def dfs(idx, chosen, forbidden):
            if idx == n:
                if self.nplusplus_closed(chosen) == self.Vset:
                    res.append(frozenset(chosen))
                return
            v = V[idx]
            dfs(idx + 1, chosen, forbidden)
            if v not in forbidden:
                dfs(idx + 1, chosen | {v}, forbidden | self.out[v] | self.inn[v])
        dfs(0, set(), set())
        return res

    def induced(self, subset):
        S = set(subset)
        arcs = [(u, v) for u in S for v in self.out[u] if v in S]
        return Digraph(S, arcs)

    def nminus_closed(self, v):
        return self.inn[v] | {v}

    def npm(self, v):
        return self.out[v] | self.inn[v]

    def is_half_blocked(self, A):
        A = set(A)
        if len(A) <= 1:
            return True
        common = set(self.V)
        for a in A:
            common &= self.npm(a)
        for x in self.V:
            if self.nminus_closed(x).issubset(common):
                return True
        return False


def verify_jss(D: Digraph, mu: dict, label=""):
    assert mu, f"[{label}] Empty distribution"
    total = ZERO
    p = {v: ZERO for v in D.V}
    c = {v: ZERO for v in D.V}
    for Q, w in mu.items():
        assert isinstance(w, Fraction), f"[{label}] Non-Fraction weight {w}"
        assert w >= ZERO, f"[{label}] Negative weight {w}"
        if w == ZERO:
            continue
        assert D.is_qk(Q), f"[{label}] {sorted(Q)} is NOT a QK of D"
        total += w
        for v in Q:
            p[v] += w
        for v in D.nplus_closed(Q):
            c[v] += w
    assert total == ONE, f"[{label}] Total weight {total} != 1"
    for v in D.V:
        assert p[v] <= HALF, f"[{label}] p({v}) = {p[v]} > 1/2"
        assert c[v] >= HALF, f"[{label}] c({v}) = {c[v]} < 1/2"
    return p, c


def verify_strong_p(D: Digraph, Q1, Q2, label=""):
    Q1, Q2 = frozenset(Q1), frozenset(Q2)
    assert D.is_qk(Q1), f"[{label}] Q1={sorted(Q1)} not QK"
    assert D.is_qk(Q2), f"[{label}] Q2={sorted(Q2)} not QK"
    assert Q1.isdisjoint(Q2), f"[{label}] Q1 and Q2 not disjoint: {Q1 & Q2}"
    cov = D.nplus_closed(Q1) | D.nplus_closed(Q2)
    assert cov == D.Vset, f"[{label}] Not 1-covered: missing {D.Vset - cov}"


def find_strong_p_pair(D: Digraph):
    qks = D.all_qks()
    n1 = [D.nplus_closed(Q) for Q in qks]
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]) and (n1[i] | n1[j]) == D.Vset:
                return qks[i], qks[j]
    return None


def find_jss_dist(D: Digraph, rng: random.Random):
    qks = D.all_qks()
    n1 = [D.nplus_closed(Q) for Q in qks]
    pairs = []
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]) and (n1[i] | n1[j]) == D.Vset:
                pairs.append((qks[i], qks[j]))
    if pairs:
        k = min(len(pairs), rng.choice([1, 2, 3]))
        chosen = rng.sample(pairs, k)
        raw = [rng.randint(1, 5) for _ in range(k)]
        s = sum(raw)
        mu = defaultdict(lambda: ZERO)
        for (Q1, Q2), r in zip(chosen, raw):
            w = Fraction(r, 2 * s)
            mu[Q1] += w
            mu[Q2] += w
        return dict(mu)
    if len(qks) >= 3:
        for i in range(len(qks)):
            for j in range(i + 1, len(qks)):
                for k in range(j + 1, len(qks)):
                    mu = {qks[i]: Fraction(1, 3), qks[j]: Fraction(1, 3), qks[k]: Fraction(1, 3)}
                    try:
                        verify_jss(D, mu)
                        return mu
                    except AssertionError:
                        pass
    return None


def add_prob(d, key, val):
    if val != ZERO:
        d[key] = d.get(key, ZERO) + val


# ---------------------------------------------------------------------------
# Closed-Form JSS Lifts (Exact Fraction Arithmetic)
# ---------------------------------------------------------------------------

def lift_subdiv_L3(D: Digraph, Dp: Digraph, p, u1, u2, u3, w, mu_p: dict):
    has_wp = (p in D.out[w])
    ev = {}
    a = b = c1 = c2 = ZERO
    for Q, wt in mu_p.items():
        if wt == ZERO:
            continue
        if p in Q:
            ev[Q] = 'A'; a += wt
        elif w in Q:
            ev[Q] = 'B'; b += wt
        elif Q & (D.inn[p] - {w}):
            ev[Q] = 'C1'; c1 += wt
        else:
            ev[Q] = 'C2'; c2 += wt

    nu = {}
    if not has_wp:
        g_c1 = max(ZERO, c1 - HALF)
        gamma = (g_c1 / c1) if c1 > ZERO else ZERO
        assert ZERO <= gamma <= ONE
        for Q, wt in mu_p.items():
            if wt == ZERO:
                continue
            t = ev[Q]
            if t == 'A':
                add_prob(nu, Q | {u3}, wt)
            elif t == 'B':
                add_prob(nu, Q | {u1}, wt)
            elif t == 'C1':
                add_prob(nu, Q | {u2}, wt * (ONE - gamma))
                add_prob(nu, Q | {u1, u3}, wt * gamma)
            else:
                add_prob(nu, Q | {u1}, wt)
    else:
        X = max(ZERO, b + c1 - HALF)
        d_b = min(b, X)
        g_c1 = X - d_b
        delta = (d_b / b) if b > ZERO else ZERO
        gamma = (g_c1 / c1) if c1 > ZERO else ZERO
        b_c2 = max(ZERO, HALF - a - (b - d_b) - c1)
        beta = (b_c2 / c2) if c2 > ZERO else ZERO
        assert ZERO <= delta <= ONE and ZERO <= gamma <= ONE and ZERO <= beta <= ONE
        for Q, wt in mu_p.items():
            if wt == ZERO:
                continue
            t = ev[Q]
            if t == 'A':
                add_prob(nu, Q | {u3}, wt)
            elif t == 'B':
                add_prob(nu, Q | {u2}, wt * (ONE - delta))
                add_prob(nu, Q | {u1}, wt * delta)
            elif t == 'C1':
                add_prob(nu, Q | {u2}, wt * (ONE - gamma))
                add_prob(nu, Q | {u1, u3}, wt * gamma)
            else:
                add_prob(nu, Q | {u1}, wt * (ONE - beta))
                add_prob(nu, Q | {u1, u3}, wt * beta)
    return nu


def lift_subdiv_L4(D: Digraph, Dp: Digraph, p, u1, u2, u3, u4, w, mu_p: dict):
    has_wp = (p in D.out[w])
    ev = {}
    a = b = c1 = c2 = ZERO
    for Q, wt in mu_p.items():
        if wt == ZERO:
            continue
        if p in Q:
            ev[Q] = 'A'; a += wt
        elif w in Q:
            ev[Q] = 'B'; b += wt
        elif Q & (D.inn[p] - {w}):
            ev[Q] = 'C1'; c1 += wt
        else:
            ev[Q] = 'C2'; c2 += wt

    X = HALF - c2
    if not has_wp:
        delta = ONE
        g_c1 = X - b
        gamma = (g_c1 / c1) if c1 > ZERO else ZERO
    else:
        d_b = min(b, X)
        g_c1 = X - d_b
        delta = (d_b / b) if b > ZERO else ZERO
        gamma = (g_c1 / c1) if c1 > ZERO else ZERO
    assert ZERO <= delta <= ONE and ZERO <= gamma <= ONE

    nu = {}
    for Q, wt in mu_p.items():
        if wt == ZERO:
            continue
        t = ev[Q]
        if t == 'A':
            add_prob(nu, Q | {u2, u4}, wt)
        elif t == 'B':
            add_prob(nu, Q | {u2}, wt * (ONE - delta))
            add_prob(nu, Q | {u1, u3}, wt * delta)
        elif t == 'C1':
            add_prob(nu, Q | {u2, u4}, wt * (ONE - gamma))
            add_prob(nu, Q | {u1, u3}, wt * gamma)
        else:
            add_prob(nu, Q | {u1, u3}, wt)
    return nu


def lift_subdiv_L5(D: Digraph, Dp: Digraph, p, u1, u2, u3, u4, u5, w, mu_p: dict):
    has_wp = (p in D.out[w])
    ev = {}
    a = b = c1 = c2 = ZERO
    for Q, wt in mu_p.items():
        if wt == ZERO:
            continue
        if p in Q:
            ev[Q] = 'A'; a += wt
        elif w in Q:
            ev[Q] = 'B'; b += wt
        elif Q & (D.inn[p] - {w}):
            ev[Q] = 'C1'; c1 += wt
        else:
            ev[Q] = 'C2'; c2 += wt

    X = HALF - c2
    if not has_wp:
        d_b = b
        delta = ONE
        g_c1 = X - b
    else:
        d_b = min(b, X)
        delta = (d_b / b) if b > ZERO else ZERO
        g_c1 = X - d_b
    Y = max(ZERO, HALF - a - d_b)
    g2_c1 = min(g_c1, Y)
    g1_c1 = g_c1 - g2_c1
    b_c2 = Y - g2_c1
    gamma1 = (g1_c1 / c1) if c1 > ZERO else ZERO
    gamma2 = (g2_c1 / c1) if c1 > ZERO else ZERO
    beta = (b_c2 / c2) if c2 > ZERO else ZERO
    assert ZERO <= delta <= ONE and ZERO <= gamma1 <= ONE and ZERO <= gamma2 <= ONE
    assert ZERO <= gamma1 + gamma2 <= ONE and ZERO <= beta <= ONE

    nu = {}
    for Q, wt in mu_p.items():
        if wt == ZERO:
            continue
        t = ev[Q]
        if t == 'A':
            add_prob(nu, Q | {u2, u5}, wt)
        elif t == 'B':
            add_prob(nu, Q | {u2, u4}, wt * (ONE - delta))
            add_prob(nu, Q | {u1, u3}, wt * delta)
        elif t == 'C1':
            add_prob(nu, Q | {u2, u4}, wt * (ONE - gamma1 - gamma2))
            add_prob(nu, Q | {u1, u4}, wt * gamma1)
            add_prob(nu, Q | {u1, u3, u5}, wt * gamma2)
        else:
            add_prob(nu, Q | {u1, u4}, wt * (ONE - beta))
            add_prob(nu, Q | {u1, u3, u5}, wt * beta)
    return nu


def lift_subdiv_L2_cond(D: Digraph, p, u1, u2, w, mu_p: dict):
    ev = {}
    a = b = c1 = c2 = ZERO
    for Q, wt in mu_p.items():
        if wt == ZERO:
            continue
        if p in Q:
            ev[Q] = 'A'; a += wt
        elif w in Q:
            ev[Q] = 'B'; b += wt
        elif Q & (D.inn[p] - {w}):
            ev[Q] = 'C1'; c1 += wt
        else:
            ev[Q] = 'C2'; c2 += wt
    assert a + c1 >= HALF, f"Condition a + c1 >= 1/2 failed: {a + c1}"
    g_c1 = a + c1 - HALF
    gamma = (g_c1 / c1) if c1 > ZERO else ZERO
    assert ZERO <= gamma <= ONE
    nu = {}
    for Q, wt in mu_p.items():
        if wt == ZERO:
            continue
        t = ev[Q]
        if t == 'A':
            add_prob(nu, Q | {u2}, wt)
        elif t == 'B' or t == 'C2':
            add_prob(nu, Q | {u1}, wt)
        else:
            add_prob(nu, Q | {u1}, wt * gamma)
            add_prob(nu, Q | {u2}, wt * (ONE - gamma))
    return nu


def lift_thm_aplus_or_app(D: Digraph, H: Digraph, u1, u2, S_add, mu_H: dict):
    A1 = D.inn[u1] & H.Vset
    B = set()
    for s in S_add:
        B |= (D.out[s] & H.Vset)
    AB = A1 | B
    nm_A1 = set()
    for a in A1:
        nm_A1 |= H.inn[a]
    W = D.out[u2] - {u1}
    u2_to_u1 = (u1 in D.out[u2]) or bool(W & D.inn[u1])

    ev = {}
    a2 = a1 = a0 = ZERO
    for Q, wt in mu_H.items():
        if wt == ZERO:
            continue
        if Q & AB:
            ev[Q] = 'E2'; a2 += wt
        elif u2_to_u1 or (Q & nm_A1):
            ev[Q] = 'E1'; a1 += wt
        else:
            ev[Q] = 'E0'; a0 += wt
    assert a2 <= HALF and a2 + a1 >= HALF, f"Invalid (a2,a1,a0)=({a2},{a1},{a0})"
    theta = ((HALF - a2) / a1) if a1 > ZERO else ZERO
    assert ZERO <= theta <= ONE
    S_add_f = frozenset(S_add)
    nu = {}
    for Q, wt in mu_H.items():
        if wt == ZERO:
            continue
        t = ev[Q]
        if t == 'E2':
            add_prob(nu, Q | {u2}, wt)
        elif t == 'E1':
            add_prob(nu, Q | {u2}, wt * theta)
            add_prob(nu, Q | {u1} | S_add_f, wt * (ONE - theta))
        else:
            add_prob(nu, Q | {u1} | S_add_f, wt)
    return nu


def lift_thm_d_or_dplus(D: Digraph, H: Digraph, u1, u2, S_add, mu_H: dict):
    A1 = D.inn[u1] & H.Vset
    A2 = D.inn[u2] & H.Vset
    W = D.out[u2] - {u1}
    u2_to_u1 = (u1 in D.out[u2]) or bool(W & D.inn[u1])
    nm_A1 = set()
    for a in A1:
        nm_A1 |= H.inn[a]

    ev = {}
    p10 = p00p = p11 = p01 = p00m = ZERO
    for Q, wt in mu_H.items():
        if wt == ZERO:
            continue
        h1 = bool(Q & A1)
        h2 = bool(Q & A2)
        if h1 and h2:
            ev[Q] = 'E11'; p11 += wt
        elif h1 and not h2:
            ev[Q] = 'E10'; p10 += wt
        elif not h1 and h2:
            ev[Q] = 'E01'; p01 += wt
        else:
            if u2_to_u1 or (Q & nm_A1):
                ev[Q] = 'E00p'; p00p += wt
            else:
                ev[Q] = 'E00m'; p00m += wt
    assert p10 <= HALF and p10 + p00p >= HALF, f"Invalid Thm D probs: p10={p10}, p00p={p00p}"
    theta = ((HALF - p10) / p00p) if p00p > ZERO else ZERO
    assert ZERO <= theta <= ONE
    S_add_f = frozenset(S_add)
    nu = {}
    for Q, wt in mu_H.items():
        if wt == ZERO:
            continue
        t = ev[Q]
        if t == 'E11':
            add_prob(nu, Q, wt)
        elif t == 'E10':
            add_prob(nu, Q | {u2}, wt)
        elif t == 'E01' or t == 'E00m':
            add_prob(nu, Q | {u1} | S_add_f, wt)
        else:
            add_prob(nu, Q | {u2}, wt * theta)
            add_prob(nu, Q | {u1} | S_add_f, wt * (ONE - theta))
    return nu, p11


def lift_thm_e_ear3(D: Digraph, H: Digraph, w, u1, u2, u3, mu_H: dict):
    ev = {}
    alpha = beta1 = beta0 = ZERO
    for Q, wt in mu_H.items():
        if wt == ZERO:
            continue
        if w in Q:
            ev[Q] = 'Ew'; alpha += wt
        elif Q & H.inn[w]:
            ev[Q] = 'E1'; beta1 += wt
        else:
            ev[Q] = 'E0'; beta0 += wt
    assert alpha <= HALF and beta0 <= HALF
    gamma = ((HALF - beta0) / beta1) if beta1 > ZERO else ZERO
    assert ZERO <= gamma <= ONE
    nu = {}
    for Q, wt in mu_H.items():
        if wt == ZERO:
            continue
        t = ev[Q]
        if t == 'Ew':
            add_prob(nu, Q | {u2}, wt)
        elif t == 'E0':
            add_prob(nu, Q | {u1, u3}, wt)
        else:
            add_prob(nu, Q | {u2}, wt * (ONE - gamma))
            add_prob(nu, Q | {u1, u3}, wt * gamma)
    return nu


# ---------------------------------------------------------------------------
# Deterministic Strong-P Lifts (Zero Coins / Zero Probabilities)
# ---------------------------------------------------------------------------

def strong_p_lift_sink(D: Digraph, H: Digraph, s, Q1, Q2):
    a = next(iter(D.inn[s]))
    if a not in H.nplus_closed(Q1):
        Q1, Q2 = Q2, Q1
    assert a in H.nplus_closed(Q1)
    if Q2 & D.inn[s]:
        return Q1, Q2
    return Q1, Q2 | {s}


def strong_p_lift_thm_a_family(D: Digraph, H: Digraph, u1, u2, S_add, Q1, Q2):
    A1 = D.inn[u1] & H.Vset
    B = set()
    for s in S_add:
        B |= (D.out[s] & H.Vset)
    AB = A1 | B
    if (Q2 & AB) and not (Q1 & AB):
        Q1, Q2 = Q2, Q1
    elif not (Q1 & AB) and not (Q2 & AB):
        a = next(iter(A1))
        if a not in H.nplus_closed(Q1):
            Q1, Q2 = Q2, Q1
    assert not (Q2 & AB)
    return Q1 | {u2}, Q2 | {u1} | frozenset(S_add)


def strong_p_lift_thm_d_family(D: Digraph, H: Digraph, u1, u2, S_add, Q1, Q2):
    A1 = D.inn[u1] & H.Vset
    A2 = D.inn[u2] & H.Vset
    W = D.out[u2] - {u1}
    u2_to_u1 = (u1 in D.out[u2]) or bool(W & D.inn[u1])
    nm_A1 = set()
    for a in A1:
        nm_A1 |= H.inn[a]

    def can_u2(Q):
        if Q & A2:
            return False
        return bool(Q & A1) or u2_to_u1 or bool(Q & nm_A1)

    if not can_u2(Q1):
        Q1, Q2 = Q2, Q1
    assert can_u2(Q1)
    if (Q2 & A1) and (Q2 & A2):
        return Q1 | {u2}, Q2
    return Q1 | {u2}, Q2 | {u1} | frozenset(S_add)


def strong_p_lift_subdiv_L3(D: Digraph, p, u1, u2, u3, w, Q1, Q2):
    def ev(Q):
        if p in Q: return 'A'
        if w in Q: return 'B'
        if Q & (D.inn[p] - {w}): return 'C1'
        return 'C2'
    e1, e2 = ev(Q1), ev(Q2)
    order = {'A': 0, 'B': 1, 'C1': 2, 'C2': 3}
    if order[e1] > order[e2]:
        Q1, Q2, e1, e2 = Q2, Q1, e2, e1
    pair = (e1, e2)
    if pair == ('A', 'B') or pair == ('A', 'C2'):
        return Q1 | {u3}, Q2 | {u1}
    if pair == ('A', 'C1'):
        return Q1 | {u3}, Q2 | {u2}
    if pair == ('B', 'C1'):
        return Q1 | {u1}, Q2 | {u2}
    if pair == ('B', 'C2'):
        assert p in D.out[w]
        return Q1 | {u2}, Q2 | {u1}
    if pair == ('C1', 'C1'):
        return Q1 | {u2}, Q2 | {u1, u3}
    if pair == ('C1', 'C2'):
        return Q1 | {u2}, Q2 | {u1}
    raise AssertionError(f"Impossible Strong-P pair {pair}")


def strong_p_lift_subdiv_L4(D: Digraph, p, u1, u2, u3, u4, w, Q1, Q2):
    def ev(Q):
        if p in Q: return 'A'
        if w in Q: return 'B'
        if Q & (D.inn[p] - {w}): return 'C1'
        return 'C2'
    e1, e2 = ev(Q1), ev(Q2)
    order = {'A': 0, 'B': 1, 'C1': 2, 'C2': 3}
    if order[e1] > order[e2]:
        Q1, Q2, e1, e2 = Q2, Q1, e2, e1
    pair = (e1, e2)
    if pair in (('A', 'B'), ('A', 'C1'), ('A', 'C2'), ('C1', 'C1'), ('C1', 'C2')):
        return Q1 | {u2, u4}, Q2 | {u1, u3}
    if pair == ('B', 'C1'):
        return Q1 | {u1, u3}, Q2 | {u2, u4}
    if pair == ('B', 'C2'):
        assert p in D.out[w]
        return Q1 | {u2}, Q2 | {u1, u3}
    raise AssertionError(f"Impossible Strong-P pair {pair}")


def strong_p_lift_subdiv_L5(D: Digraph, p, u1, u2, u3, u4, u5, w, Q1, Q2):
    def ev(Q):
        if p in Q: return 'A'
        if w in Q: return 'B'
        if Q & (D.inn[p] - {w}): return 'C1'
        return 'C2'
    e1, e2 = ev(Q1), ev(Q2)
    order = {'A': 0, 'B': 1, 'C1': 2, 'C2': 3}
    if order[e1] > order[e2]:
        Q1, Q2, e1, e2 = Q2, Q1, e2, e1
    pair = (e1, e2)
    if pair == ('A', 'B'):
        return Q1 | {u2, u5}, Q2 | {u1, u3}
    if pair in (('A', 'C1'), ('A', 'C2')):
        return Q1 | {u2, u5}, Q2 | {u1, u4}
    if pair == ('B', 'C1'):
        return Q1 | {u1, u3}, Q2 | {u2, u4}
    if pair == ('B', 'C2'):
        assert p in D.out[w]
        return Q1 | {u2, u4}, Q2 | {u1, u3, u5}
    if pair in (('C1', 'C1'), ('C1', 'C2')):
        return Q1 | {u2, u4}, Q2 | {u1, u3, u5}
    raise AssertionError(f"Impossible Strong-P pair {pair}")


def strong_p_lift_subdiv_L2(D: Digraph, p, u1, u2, w, Q1, Q2):
    def ev(Q):
        if p in Q: return 'A'
        if w in Q: return 'B'
        if Q & (D.inn[p] - {w}): return 'C1'
        return 'C2'
    e1, e2 = ev(Q1), ev(Q2)
    order = {'A': 0, 'B': 1, 'C1': 2, 'C2': 3}
    if order[e1] > order[e2]:
        Q1, Q2, e1, e2 = Q2, Q1, e2, e1
    pair = (e1, e2)
    if pair in (('A', 'B'), ('A', 'C1'), ('A', 'C2')):
        return Q1 | {u2}, Q2 | {u1}
    if pair in (('B', 'C1'), ('C1', 'C1'), ('C1', 'C2')):
        return Q1 | {u1}, Q2 | {u2}
    raise AssertionError(f"Impossible Strong-P pair {pair}")


def strong_p_lift_thm_e_ear3(H: Digraph, w, u1, u2, u3, Q1, Q2):
    if w not in H.nplus_closed(Q1):
        Q1, Q2 = Q2, Q1
    assert w in H.nplus_closed(Q1)
    assert w not in Q2
    return Q1 | {u2}, Q2 | {u1, u3}


# ---------------------------------------------------------------------------
# Random Base Graph Generator
# ---------------------------------------------------------------------------

def gen_random_sf_digraph(rng: random.Random, n: int, allow_digons=True, allow_sinks=False, allow_non_sc=False):
    if allow_sinks:
        allow_non_sc = True
    for _ in range(500):
        arcs = set()
        for v in range(n):
            u = rng.choice([x for x in range(n) if x != v])
            arcs.add((u, v))
        for u in range(n):
            for v in range(n):
                if u == v or (u, v) in arcs:
                    continue
                if not allow_digons and (v, u) in arcs:
                    continue
                if rng.random() < 0.25:
                    arcs.add((u, v))
        if allow_sinks:
            sink = n - 1
            arcs = {(u, v) for (u, v) in arcs if u != sink}
            if not any(v == sink for (_, v) in arcs):
                arcs.add((0, sink))
        D = Digraph(range(n), arcs)
        if not D.is_source_free():
            continue
        if not allow_non_sc and not D.is_strongly_connected():
            continue
        return D
    raise RuntimeError("Failed to generate SF digraph")


# ---------------------------------------------------------------------------
# Suite 1: Audit of Theorem B+ (L = 3, 4, 5 + L = 6 induction)
# ---------------------------------------------------------------------------

def run_suite_1():
    rng = random.Random(101)
    count = 0
    edge_flags = set()

    Dp_adv = Digraph([0, 1, 2, 3], [(0, 1), (1, 0), (0, 2), (2, 3), (3, 2), (2, 1)])
    mu_adv = {frozenset({1, 3}): HALF, frozenset({2}): HALF}
    verify_jss(Dp_adv, mu_adv, "adv_base")
    for L in (3, 4, 5):
        us = list(range(4, 4 + L))
        arcs = [(u, v) for u in Dp_adv.V for v in Dp_adv.out[u] if not (u == 0 and v == 1)]
        arcs.append((0, us[0]))
        for i in range(L - 1):
            arcs.append((us[i], us[i + 1]))
        arcs.append((us[-1], 1))
        D_adv = Digraph(Dp_adv.V + us, arcs)
        if L == 3:
            nu = lift_subdiv_L3(D_adv, Dp_adv, 0, us[0], us[1], us[2], 1, mu_adv)
        elif L == 4:
            nu = lift_subdiv_L4(D_adv, Dp_adv, 0, us[0], us[1], us[2], us[3], 1, mu_adv)
        else:
            nu = lift_subdiv_L5(D_adv, Dp_adv, 0, us[0], us[1], us[2], us[3], us[4], 1, mu_adv)
        verify_jss(D_adv, nu, f"B+_adv_b=1/2_c2=1/2_L{L}")
        edge_flags.add(f"adv_wp_L{L}")
        count += 1

    for L in (3, 4, 5):
        done_L = 0
        while done_L < 20:
            n = rng.randint(4, 6)
            allow_sinks = (done_L % 5 == 0)
            allow_non_sc = (done_L % 4 == 0)
            Dp = gen_random_sf_digraph(rng, n, allow_digons=True, allow_sinks=allow_sinks, allow_non_sc=allow_non_sc)
            mu_p = find_jss_dist(Dp, rng)
            if mu_p is None:
                continue
            all_arcs = [(u, v) for u in Dp.V for v in Dp.out[u]]
            p, w = rng.choice(all_arcs)
            keep_pw = (done_L % 3 == 0)
            us = list(range(n, n + L))
            arcs = [(u, v) for (u, v) in all_arcs if keep_pw or not (u == p and v == w)]
            arcs.append((p, us[0]))
            for i in range(L - 1):
                arcs.append((us[i], us[i + 1]))
            arcs.append((us[-1], w))
            D = Digraph(Dp.V + us, arcs)
            if L == 3:
                nu = lift_subdiv_L3(D, Dp, p, us[0], us[1], us[2], w, mu_p)
            elif L == 4:
                nu = lift_subdiv_L4(D, Dp, p, us[0], us[1], us[2], us[3], w, mu_p)
            else:
                nu = lift_subdiv_L5(D, Dp, p, us[0], us[1], us[2], us[3], us[4], w, mu_p)
            verify_jss(D, nu, f"B+_L{L}_#{done_L}")
            if keep_pw: edge_flags.add("pw_exists")
            if p in D.out[w]: edge_flags.add("wp_digon")
            if len(D.inn[w]) == 1: edge_flags.add("dw_in_1")
            if len(D.out[p]) == 1: edge_flags.add("dp_out_1")
            if any(len(D.out[v]) == 0 for v in D.V): edge_flags.add("sink")
            if not D.is_strongly_connected(): edge_flags.add("non_sc")
            done_L += 1
            count += 1

    for t in range(5):
        Dp = gen_random_sf_digraph(rng, 5, allow_digons=True, allow_sinks=(t == 0), allow_non_sc=(t == 1))
        mu_p = find_jss_dist(Dp, rng)
        while mu_p is None:
            Dp = gen_random_sf_digraph(rng, 5, allow_digons=True)
            mu_p = find_jss_dist(Dp, rng)
        p, w = next((u, v) for u in Dp.V for v in Dp.out[u])
        us = list(range(5, 11))
        arcs_mid = [(u, v) for u in Dp.V for v in Dp.out[u] if not (u == p and v == w)]
        arcs_mid += [(p, us[3]), (us[3], us[4]), (us[4], us[5]), (us[5], w)]
        D_mid = Digraph(Dp.V + us[3:], arcs_mid)
        nu_mid = lift_subdiv_L3(D_mid, Dp, p, us[3], us[4], us[5], w, mu_p)
        verify_jss(D_mid, nu_mid, f"B+_L6_mid_#{t}")
        arcs_full = [(u, v) for (u, v) in arcs_mid if not (u == p and v == us[3])]
        arcs_full += [(p, us[0]), (us[0], us[1]), (us[1], us[2]), (us[2], us[3])]
        D_full = Digraph(Dp.V + us, arcs_full)
        nu_full = lift_subdiv_L3(D_full, D_mid, p, us[0], us[1], us[2], us[3], nu_mid)
        verify_jss(D_full, nu_full, f"B+_L6_full_#{t}")
        count += 1

    assert {"pw_exists", "wp_digon", "dw_in_1", "dp_out_1", "sink", "non_sc"}.issubset(edge_flags), edge_flags
    print(f"[PASS] Suite 1 (Theorem B+ audit, L=3,4,5 + L=6 induction): {count} exact Fraction lifts, edge cases={sorted(edge_flags)}")
    return count


# ---------------------------------------------------------------------------
# Suite 2: Audit of Theorem C + Sharp Refutations of Naive L=2 and L=1
# ---------------------------------------------------------------------------

def run_suite_2():
    rng = random.Random(202)
    count = 0
    v_eq_p = 0
    v_neq_p = 0
    wp_digon_cnt = 0

    Dp_ref = Digraph([0, 1, 2, 3, 4], [(0, 1), (0, 4), (1, 3), (2, 0), (3, 2), (4, 1), (4, 2)])
    assert Dp_ref.is_oriented() and Dp_ref.is_strongly_connected()
    assert all(len(Dp_ref.out[v]) <= 2 and len(Dp_ref.inn[v]) <= 2 for v in Dp_ref.V)
    Q1_ref, Q2_ref = frozenset({1, 2}), frozenset({3, 4})
    verify_strong_p(Dp_ref, Q1_ref, Q2_ref, "L2_refutation_Dp")
    mu_ref = {Q1_ref: HALF, Q2_ref: HALF}
    verify_jss(Dp_ref, mu_ref, "L2_refutation_mu_p")
    D_ref = Digraph([0, 1, 2, 3, 4, 5, 6], [(0, 5), (5, 6), (6, 1), (0, 4), (1, 3), (2, 0), (3, 2), (4, 1), (4, 2)])
    assert D_ref.is_oriented() and D_ref.is_strongly_connected()
    for Qp in (Q1_ref, Q2_ref):
        valid_lifts = [S for S in (frozenset(), frozenset({5}), frozenset({6}), frozenset({5, 6})) if D_ref.is_qk(Qp | S)]
        assert valid_lifts == [frozenset({5})], f"Expected unique lift {{5}} for {Qp}, got {valid_lifts}"

    C3 = Digraph([0, 1, 2], [(0, 1), (1, 2), (2, 0)])
    C4 = Digraph([0, 1, 2, 3], [(0, 3), (3, 1), (1, 2), (2, 0)])
    assert C3.is_qk({0})
    c4_lifts = [S for S in (frozenset(), frozenset({3})) if C4.is_qk({0} | S)]
    assert c4_lifts == [], f"Expected zero QK-lifts of {{0}} from C3 to C4, got {c4_lifts}"

    while count < 50:
        n = rng.randint(4, 6)
        Dp = gen_random_sf_digraph(rng, n, allow_digons=True, allow_sinks=(count % 7 == 0), allow_non_sc=(count % 6 == 0))
        mu_p = find_jss_dist(Dp, rng)
        if mu_p is None:
            continue
        arcs_dp = [(u, v) for u in Dp.V for v in Dp.out[u]]
        rng.shuffle(arcs_dp)
        for p, w in arcs_dp:
            target = ((Dp.inn[p] | {p}) - {w}) & Dp.npm(w)
            witnesses = [v for v in Dp.V if v != w and Dp.nminus_closed(v).issubset(target)]
            if not witnesses:
                continue
            has_vneqp = any(v != p for v in witnesses)
            has_veqp = (p in witnesses)
            if count >= 25 and not has_vneqp:
                continue
            if count >= 40 and not (p in Dp.out[w] and has_vneqp):
                continue
            keep_pw = (count % 4 == 0)
            u1, u2 = n, n + 1
            arcs_d = [(u, v) for (u, v) in arcs_dp if keep_pw or not (u == p and v == w)]
            arcs_d += [(p, u1), (u1, u2), (u2, w)]
            D = Digraph(Dp.V + [u1, u2], arcs_d)
            nu = lift_subdiv_L2_cond(D, p, u1, u2, w, mu_p)
            verify_jss(D, nu, f"ThmC_#{count}")
            if has_veqp: v_eq_p += 1
            if has_vneqp: v_neq_p += 1
            if p in D.out[w]: wp_digon_cnt += 1
            count += 1
            break

    assert v_eq_p >= 10 and v_neq_p >= 20 and wp_digon_cnt >= 10
    print(f"[PASS] Suite 2 (Theorem C audit + L=2/L=1 refutations): {count} exact Fraction lifts (v=p:{v_eq_p}, v!=p:{v_neq_p}, w->p digon:{wp_digon_cnt}) + sharp 5v OriSC L=2 & C3->C4 L=1 refutations")
    return count


# ---------------------------------------------------------------------------
# Suite 3: Audit of Theorem A+ (Iterative-Peeling Isolated-Bridge)
# ---------------------------------------------------------------------------

def run_suite_3():
    rng = random.Random(303)
    count = 0
    modes = set()

    for t in range(50):
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True, allow_sinks=(t % 6 == 0), allow_non_sc=(t % 5 == 0))
        mu_H = find_jss_dist(H, rng)
        while mu_H is None:
            H = gen_random_sf_digraph(rng, nH, allow_digons=True)
            mu_H = find_jss_dist(H, rng)
        u1, u2 = nH, nH + 1
        nW = 0 if (t % 10 == 0) else rng.randint(1, 2)
        W = list(range(nH + 2, nH + 2 + nW))
        next_v = nH + 2 + nW
        mode = t % 4
        if nW == 0:
            S_add = []
            S_cov = [next_v] if mode == 3 else []
        else:
            if mode == 0:
                S_cov = [next_v]
                S_add = []
            elif mode == 1:
                S_cov = []
                S_add = [next_v, next_v + 1] if (t % 8 == 1) else [next_v]
            else:
                S_cov = [next_v]
                S_add = [next_v + 1]
        all_V = H.V + [u1, u2] + W + S_cov + S_add
        arcs = [(u, v) for u in H.V for v in H.out[u]]
        arcs.append((u1, u2))
        if mode == 3 or nW == 0:
            arcs.append((u2, u1))
        for w in W:
            arcs.append((u2, w))
            if rng.random() < 0.4:
                arcs.append((u1, w))
            if rng.random() < 0.3:
                arcs.append((w, rng.choice(H.V)))
        A1 = {rng.choice(H.V)}
        if t % 5 == 0:
            for v in H.V:
                if v not in A1 and H.is_half_blocked(A1 | {v}):
                    A1.add(v)
                    break
        for a in A1:
            arcs.append((a, u1))
        for s in S_add:
            arcs.append((rng.choice(W), s))
        for s in S_cov:
            if W:
                arcs.append((rng.choice(W), s))
            if S_add and rng.random() < 0.6:
                arcs.append((rng.choice(S_add), s))
            else:
                arcs.append((u1, s))
            if rng.random() < 0.5:
                arcs.append((s, rng.choice(H.V)))
            if S_add and rng.random() < 0.5:
                s_a = rng.choice(S_add)
                if (s_a, s) not in arcs:
                    arcs.append((s, s_a))
        D = Digraph(all_V, set(arcs))
        assert D.is_source_free()
        nu = lift_thm_aplus_or_app(D, H, u1, u2, S_add, mu_H)
        verify_jss(D, nu, f"ThmA+_#{t}")
        if S_cov and not S_add: modes.add("S_cov_only")
        if S_add and not S_cov: modes.add("S_add_only")
        if S_cov and S_add: modes.add("both")
        if u1 in D.out[u2]: modes.add("digon")
        if nW == 0: modes.add("W_empty")
        if len(A1) >= 2: modes.add("A1_ge_2")
        count += 1

    assert {"S_cov_only", "S_add_only", "both", "digon", "W_empty", "A1_ge_2"}.issubset(modes), modes
    print(f"[PASS] Suite 3 (Theorem A+ audit): {count} exact Fraction lifts, modes={sorted(modes)}")
    return count


# ---------------------------------------------------------------------------
# Suite 4: Audit of Theorem D (2-Step Non-Isolated Bridge with A2 != empty)
# ---------------------------------------------------------------------------

def run_suite_4():
    rng = random.Random(404)
    count = 0
    d1_cnt = d2_cnt = e11_pos_cnt = a1_ge2 = a2_ge2 = 0

    while count < 70:
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True, allow_sinks=(count % 7 == 0), allow_non_sc=(count % 6 == 0))
        mu_H = find_jss_dist(H, rng)
        if mu_H is None:
            continue
        subcase = 'D1' if (count % 2 == 0) else 'D2'
        u1, u2 = nH, nH + 1
        nW = 0 if (count % 14 == 0 and subcase == 'D1') else rng.randint(1, 2)
        W = list(range(nH + 2, nH + 2 + nW))
        arcs = [(u, v) for u in H.V for v in H.out[u]] + [(u1, u2)]
        for w in W:
            arcs.append((u2, w))

        if subcase == 'D1':
            if nW == 0 or rng.random() < 0.5:
                arcs.append((u2, u1))
            else:
                arcs.append((W[0], u1))
            A1 = {rng.choice(H.V)}
            A2 = {rng.choice(H.V)}
            if count % 4 == 0:
                for v in H.V:
                    if v not in A1 and H.is_half_blocked(A1 | {v}):
                        A1.add(v); break
            if count % 6 == 0:
                for v in H.V:
                    if v not in A2 and H.is_half_blocked(A2 | {v}):
                        A2.add(v); break
        else:
            found_pair = None
            verts = list(H.V)
            rng.shuffle(verts)
            for v in verts:
                nmv = H.nminus_closed(v)
                cands_a2 = [a for a in H.V if nmv.issubset(H.npm(a))]
                if cands_a2:
                    A2 = {cands_a2[0]}
                    if len(cands_a2) >= 2 and count % 3 == 0:
                        A2.add(cands_a2[1])
                    A1 = {v}
                    if count % 5 == 1:
                        for x in H.V:
                            if x != v and H.is_half_blocked(A1 | {x}):
                                A1.add(x); break
                    found_pair = (A1, A2)
                    break
            if found_pair is None:
                continue
            A1, A2 = found_pair

        for a in A1:
            arcs.append((a, u1))
        for a in A2:
            arcs.append((a, u2))
        D = Digraph(H.V + [u1, u2] + W, set(arcs))
        nu, p11 = lift_thm_d_or_dplus(D, H, u1, u2, [], mu_H)
        verify_jss(D, nu, f"ThmD_{subcase}_#{count}")
        if subcase == 'D1': d1_cnt += 1
        else: d2_cnt += 1
        if p11 > ZERO: e11_pos_cnt += 1
        if len(A1) >= 2: a1_ge2 += 1
        if len(A2) >= 2: a2_ge2 += 1
        count += 1

    assert d1_cnt == 35 and d2_cnt == 35 and e11_pos_cnt >= 10 and a1_ge2 >= 5 and a2_ge2 >= 5
    print(f"[PASS] Suite 4 (Theorem D audit): {count} exact Fraction lifts (D1:{d1_cnt}, D2:{d2_cnt}, E11>0:{e11_pos_cnt}, |A1|>=2:{a1_ge2}, |A2|>=2:{a2_ge2})")
    return count


# ---------------------------------------------------------------------------
# Suite 5: New JSS Reductions (Theorems C+, A++, D+, E)
# ---------------------------------------------------------------------------

def run_suite_5():
    rng = random.Random(505)
    cplus_cnt = app_cnt = dplus_cnt = ear_cnt = 0

    while cplus_cnt < 30:
        n = rng.randint(4, 6)
        Dpp = gen_random_sf_digraph(rng, n, allow_digons=True, allow_sinks=(cplus_cnt % 6 == 0))
        mu_pp = find_jss_dist(Dpp, rng)
        if mu_pp is None:
            continue
        arcs_dpp = [(u, v) for u in Dpp.V for v in Dpp.out[u]]
        rng.shuffle(arcs_dpp)
        for p, w in arcs_dpp:
            if p in Dpp.out[w]:
                continue
            if not Dpp.nminus_closed(p).issubset(Dpp.npm(w)):
                continue
            u1, u2 = n, n + 1
            arcs_d = [(u, v) for (u, v) in arcs_dpp if not (u == p and v == w)]
            arcs_d += [(p, u1), (u1, u2), (u2, w), (w, p)]
            D = Digraph(Dpp.V + [u1, u2], set(arcs_d))
            assert len(D.inn[p]) >= 2 and p in D.out[w]
            nu = lift_subdiv_L2_cond(D, p, u1, u2, w, mu_pp)
            verify_jss(D, nu, f"ThmC+_#{cplus_cnt}")
            cplus_cnt += 1
            break

    while app_cnt < 30:
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True, allow_sinks=(app_cnt % 6 == 0))
        mu_H = find_jss_dist(H, rng)
        if mu_H is None:
            continue
        u1, u2, w, s = nH, nH + 1, nH + 2, nH + 3
        a1 = rng.choice(H.V)
        cands_b = [b for b in H.nminus_closed(a1) if H.is_half_blocked({a1, b})]
        if not cands_b:
            continue
        b = rng.choice(cands_b)
        arcs = [(u, v) for u in H.V for v in H.out[u]]
        arcs += [(a1, u1), (u1, u2), (u2, w), (w, s), (s, b)]
        D = Digraph(H.V + [u1, u2, w, s], set(arcs))
        nu = lift_thm_aplus_or_app(D, H, u1, u2, [s], mu_H)
        verify_jss(D, nu, f"ThmA++_#{app_cnt}")
        app_cnt += 1

    while dplus_cnt < 20:
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True)
        mu_H = find_jss_dist(H, rng)
        if mu_H is None:
            continue
        pair = None
        for v in H.V:
            nmv = H.nminus_closed(v)
            for a2 in H.V:
                if nmv.issubset(H.npm(a2)):
                    pair = (v, a2); break
            if pair: break
        if pair is None:
            continue
        v, a2 = pair
        u1, u2, w, s = nH, nH + 1, nH + 2, nH + 3
        arcs = [(u, x) for u in H.V for x in H.out[u]]
        arcs += [(v, u1), (a2, u2), (u1, u2), (u2, w), (w, s)]
        D = Digraph(H.V + [u1, u2, w, s], set(arcs))
        nu, p11 = lift_thm_d_or_dplus(D, H, u1, u2, [s], mu_H)
        assert p11 == ZERO
        verify_jss(D, nu, f"ThmD+_#{dplus_cnt}")
        dplus_cnt += 1

    while ear_cnt < 30:
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True, allow_sinks=(ear_cnt % 6 == 0))
        mu_H = find_jss_dist(H, rng)
        if mu_H is None:
            continue
        w = rng.choice(H.V)
        u1, u2, u3 = nH, nH + 1, nH + 2
        arcs = [(u, v) for u in H.V for v in H.out[u]] + [(w, u1), (u1, u2), (u2, u3), (u3, w)]
        D = Digraph(H.V + [u1, u2, u3], set(arcs))
        assert len(D.inn[w]) >= 2
        nu = lift_thm_e_ear3(D, H, w, u1, u2, u3, mu_H)
        verify_jss(D, nu, f"ThmE_ear3_#{ear_cnt}")
        ear_cnt += 1

    total = cplus_cnt + app_cnt + dplus_cnt + ear_cnt
    print(f"[PASS] Suite 5 (New JSS Reductions): {total} exact Fraction lifts (C+:{cplus_cnt}, A++:{app_cnt}, D+:{dplus_cnt}, E:{ear_cnt})")
    return total


# ---------------------------------------------------------------------------
# Suite 6: Deterministic Strong-P Lifting Across All Reductions
# ---------------------------------------------------------------------------

def run_suite_6():
    rng = random.Random(606)
    counts = defaultdict(int)

    while counts['sink'] < 20:
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True, allow_non_sc=(counts['sink'] % 4 == 0))
        sp = find_strong_p_pair(H)
        if sp is None: continue
        s = nH
        in_s = rng.sample(H.V, rng.randint(1, 2))
        D = Digraph(H.V + [s], [(u, v) for u in H.V for v in H.out[u]] + [(a, s) for a in in_s])
        Q1, Q2 = strong_p_lift_sink(D, H, s, sp[0], sp[1])
        verify_strong_p(D, Q1, Q2, f"SP_sink_{counts['sink']}")
        counts['sink'] += 1

    while counts['thm_a'] < 30:
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True)
        sp = find_strong_p_pair(H)
        if sp is None: continue
        u1, u2, w, s = nH, nH + 1, nH + 2, nH + 3
        a1 = rng.choice(H.V)
        arcs = [(u, v) for u in H.V for v in H.out[u]] + [(a1, u1), (u1, u2), (u2, w)]
        if counts['thm_a'] < 10:
            D = Digraph(H.V + [u1, u2, w], set(arcs))
            Q1, Q2 = strong_p_lift_thm_a_family(D, H, u1, u2, [], sp[0], sp[1])
        elif counts['thm_a'] < 20:
            D = Digraph(H.V + [u1, u2, w, s], set(arcs + [(w, s)]))
            Q1, Q2 = strong_p_lift_thm_a_family(D, H, u1, u2, [s], sp[0], sp[1])
        else:
            D = Digraph(H.V + [u1, u2, w, s], set(arcs + [(w, s), (s, a1)]))
            Q1, Q2 = strong_p_lift_thm_a_family(D, H, u1, u2, [s], sp[0], sp[1])
        verify_strong_p(D, Q1, Q2, f"SP_thmA_{counts['thm_a']}")
        counts['thm_a'] += 1

    Dp_adv = Digraph([0, 1, 2, 3], [(0, 1), (1, 0), (0, 2), (2, 3), (3, 2), (2, 1)])
    sp_adv = (frozenset({1, 3}), frozenset({2}))
    for L in (3, 4, 5):
        us = list(range(4, 4 + L))
        arcs = [(u, v) for u in Dp_adv.V for v in Dp_adv.out[u] if not (u == 0 and v == 1)]
        arcs += [(0, us[0])] + [(us[i], us[i+1]) for i in range(L-1)] + [(us[-1], 1)]
        D = Digraph(Dp_adv.V + us, arcs)
        if L == 3:
            Q1, Q2 = strong_p_lift_subdiv_L3(D, 0, *us, 1, *sp_adv)
        elif L == 4:
            Q1, Q2 = strong_p_lift_subdiv_L4(D, 0, *us, 1, *sp_adv)
        else:
            Q1, Q2 = strong_p_lift_subdiv_L5(D, 0, *us, 1, *sp_adv)
        verify_strong_p(D, Q1, Q2, f"SP_B+_adv_L{L}")
        counts['thm_b'] += 1

    while counts['thm_b'] < 30:
        L = (3, 4, 5)[counts['thm_b'] % 3]
        n = rng.randint(4, 6)
        Dp = gen_random_sf_digraph(rng, n, allow_digons=True)
        sp = find_strong_p_pair(Dp)
        if sp is None: continue
        p, w = rng.choice([(u, v) for u in Dp.V for v in Dp.out[u]])
        us = list(range(n, n + L))
        arcs = [(u, v) for u in Dp.V for v in Dp.out[u] if not (u == p and v == w)]
        arcs += [(p, us[0])] + [(us[i], us[i+1]) for i in range(L-1)] + [(us[-1], w)]
        D = Digraph(Dp.V + us, arcs)
        if L == 3: Q1, Q2 = strong_p_lift_subdiv_L3(D, p, *us, w, *sp)
        elif L == 4: Q1, Q2 = strong_p_lift_subdiv_L4(D, p, *us, w, *sp)
        else: Q1, Q2 = strong_p_lift_subdiv_L5(D, p, *us, w, *sp)
        verify_strong_p(D, Q1, Q2, f"SP_B+_L{L}_{counts['thm_b']}")
        counts['thm_b'] += 1

    while counts['thm_c'] < 20:
        n = rng.randint(4, 6)
        Dp = gen_random_sf_digraph(rng, n, allow_digons=True)
        sp = find_strong_p_pair(Dp)
        if sp is None: continue
        arcs_dp = [(u, v) for u in Dp.V for v in Dp.out[u]]
        rng.shuffle(arcs_dp)
        for p, w in arcs_dp:
            if counts['thm_c'] < 10:
                target = ((Dp.inn[p] | {p}) - {w}) & Dp.npm(w)
                if not any(Dp.nminus_closed(v).issubset(target) for v in Dp.V if v != w):
                    continue
                u1, u2 = n, n + 1
                arcs_d = [(u, v) for (u, v) in arcs_dp if not (u == p and v == w)] + [(p, u1), (u1, u2), (u2, w)]
            else:
                if p in Dp.out[w] or not Dp.nminus_closed(p).issubset(Dp.npm(w)):
                    continue
                u1, u2 = n, n + 1
                arcs_d = [(u, v) for (u, v) in arcs_dp if not (u == p and v == w)] + [(p, u1), (u1, u2), (u2, w), (w, p)]
            D = Digraph(Dp.V + [u1, u2], set(arcs_d))
            Q1, Q2 = strong_p_lift_subdiv_L2(D, p, u1, u2, w, *sp)
            verify_strong_p(D, Q1, Q2, f"SP_C_{counts['thm_c']}")
            counts['thm_c'] += 1
            break

    while counts['thm_d'] < 20:
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True)
        sp = find_strong_p_pair(H)
        if sp is None: continue
        u1, u2, w = nH, nH + 1, nH + 2
        a1 = rng.choice(H.V)
        a2 = rng.choice(H.V)
        arcs = [(u, v) for u in H.V for v in H.out[u]] + [(a1, u1), (a2, u2), (u1, u2), (u2, w), (u2, u1)]
        D = Digraph(H.V + [u1, u2, w], set(arcs))
        Q1, Q2 = strong_p_lift_thm_d_family(D, H, u1, u2, [], sp[0], sp[1])
        verify_strong_p(D, Q1, Q2, f"SP_D_{counts['thm_d']}")
        counts['thm_d'] += 1

    while counts['thm_e'] < 20:
        nH = rng.randint(4, 6)
        H = gen_random_sf_digraph(rng, nH, allow_digons=True)
        sp = find_strong_p_pair(H)
        if sp is None: continue
        w = rng.choice(H.V)
        u1, u2, u3 = nH, nH + 1, nH + 2
        D = Digraph(H.V + [u1, u2, u3], [(u, v) for u in H.V for v in H.out[u]] + [(w, u1), (u1, u2), (u2, u3), (u3, w)])
        Q1, Q2 = strong_p_lift_thm_e_ear3(H, w, u1, u2, u3, sp[0], sp[1])
        verify_strong_p(D, Q1, Q2, f"SP_E_{counts['thm_e']}")
        counts['thm_e'] += 1

    total = sum(counts.values())
    print(f"[PASS] Suite 6 (Deterministic Strong-P lifting): {total} constructive lifts {dict(counts)}")
    return total


if __name__ == "__main__":
    n1 = run_suite_1()
    n2 = run_suite_2()
    n3 = run_suite_3()
    n4 = run_suite_4()
    n5 = run_suite_5()
    n6 = run_suite_6()
    print(f"\nALL 6 SUITES PASSED: {n1 + n2 + n3 + n4 + n5} exact Fraction JSS lifts + {n6} deterministic Strong-P lifts + 2 sharp refutations.")
