#!/usr/bin/env python3
"""
SQK Lane 217 — Exact integer / fractions.Fraction verification suite.
Audits Lane 215 Theorems A & B and verifies new generalizations:
  - Suite 1A: Audit of Lane 215 Theorem A (75 strict exact Fraction lifts, all edge cases)
  - Suite 1B: Audit of Lane 215 Theorem B (75 strict exact Fraction lifts, all edge cases)
  - Suite 2A: Sharp refutation witnesses for naive L=1 and L=2 subdivision contraction
              (including purely oriented SC Delta^+<=2 witness) + sharp naive-peeling witness
  - Suite 2B: New Theorem B+ (Direct L=4 and L=5 contraction => all L>=3; 60 strict lifts)
  - Suite 2C: New Theorem C (Conditional 2-vertex subdivision contraction; 60 strict lifts)
  - Suite 2D: New Theorem A+ (Iterative-Peeling Isolated-Bridge; 60 strict lifts)
  - Suite 2E: New Theorem D (2-Step Non-Isolated Bridge with A2 != empty; 60 strict lifts)
"""

from fractions import Fraction
import random

def build_bitmasks(n, adj):
    out = [0] * n
    inn = [0] * n
    for u in range(n):
        for v in adj[u]:
            if u != v:
                out[u] |= (1 << v)
                inn[v] |= (1 << u)
    return out, inn

def is_sf(n, inn, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if (inn[u] & mask) == 0:
            return False
    return True

def is_sc(n, out, inn, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    if mask == 0:
        return True
    start = (mask & -mask).bit_length() - 1
    vis = 1 << start
    q = vis
    while q:
        u = (q & -q).bit_length() - 1
        q &= q - 1
        nxt = (out[u] & mask) & ~vis
        vis |= nxt
        q |= nxt
    if vis != mask:
        return False
    vis = 1 << start
    q = vis
    while q:
        u = (q & -q).bit_length() - 1
        q &= q - 1
        nxt = (inn[u] & mask) & ~vis
        vis |= nxt
        q |= nxt
    return vis == mask

def has_digon(n, out, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    for u in range(n):
        if not ((mask >> u) & 1):
            continue
        m = out[u] & mask
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (out[v] >> u) & 1:
                return True
    return False

def has_sink(n, out, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if (out[u] & mask) == 0:
            return True
    return False

def peel_sources(inn, mask):
    core = mask
    peeled = 0
    while True:
        srcs = 0
        m = core
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            if (inn[u] & core) == 0:
                srcs |= (1 << u)
        if not srcs:
            break
        core &= ~srcs
        peeled |= srcs
    return core, peeled

def get_qks_sub(n, out, mask=None):
    """Enumerate all independent quasi-kernels of induced subdigraph on mask."""
    if mask is None:
        mask = (1 << n) - 1
    verts = [u for u in range(n) if (mask >> u) & 1]
    k = len(verts)
    qks = []
    for sm in range(1, 1 << k):
        q = 0
        for i in range(k):
            if (sm >> i) & 1:
                q |= (1 << verts[i])
        # independence
        ind = True
        m = q
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            if out[u] & q:
                ind = False
                break
        if not ind:
            continue
        # 2-reachability inside mask
        r1 = q
        m = q
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r1 |= (out[u] & mask)
        r2 = r1
        m = r1
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r2 |= (out[u] & mask)
        if r2 == mask:
            qks.append(q)
    return qks

def is_qk(n, out, q, mask=None):
    if mask is None:
        mask = (1 << n) - 1
    if (q & ~mask) != 0 or q == 0:
        return False
    m = q
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if out[u] & q:
            return False
    r1 = q
    m = q
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        r1 |= (out[u] & mask)
    r2 = r1
    m = r1
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        r2 |= (out[u] & mask)
    return r2 == mask

def verify_jss(n, out, dist, mask=None):
    """Exact Fraction verification that dist is a valid JSS distribution on mask."""
    if mask is None:
        mask = (1 << n) - 1
    assert sum(dist.values()) == Fraction(1), f"Sum != 1: {sum(dist.values())}"
    p = {u: Fraction(0) for u in range(n) if (mask >> u) & 1}
    c = {u: Fraction(0) for u in range(n) if (mask >> u) & 1}
    for q, w in dist.items():
        assert isinstance(w, Fraction) and w >= 0, f"Bad weight {w}"
        if w == 0:
            continue
        assert is_qk(n, out, q, mask), f"Set {bin(q)} is NOT a valid QK of mask {bin(mask)}"
        r1 = q
        m = q
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            p[u] += w
            r1 |= (out[u] & mask)
        for u in c:
            if (r1 >> u) & 1:
                c[u] += w
    for u in p:
        assert p[u] <= Fraction(1, 2), f"Inclusion fail at {u}: p={p[u]}"
        assert c[u] >= Fraction(1, 2), f"Coverage fail at {u}: c={c[u]}"
    return p, c

def find_jss_exact(n, out, mask, rng):
    """Find an exact Fraction JSS distribution on induced subdigraph mask (small |mask| <= 8)."""
    qks = get_qks_sub(n, out, mask)
    if not qks:
        return None
    verts = [u for u in range(n) if (mask >> u) & 1]
    r1_map = {}
    for q in qks:
        r1 = q
        m = q
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r1 |= (out[u] & mask)
        r1_map[q] = r1
    # Try 2-element, 3-element, 4-element uniform subsets (shuffled for diversity)
    qks_shuf = list(qks)
    rng.shuffle(qks_shuf)
    m_q = len(qks_shuf)
    # 2-QK uniform (1/2, 1/2)
    for i in range(m_q):
        for j in range(i + 1, m_q):
            q1, q2 = qks_shuf[i], qks_shuf[j]
            if (q1 & q2) == 0 and (r1_map[q1] | r1_map[q2]) == mask:
                return {q1: Fraction(1, 2), q2: Fraction(1, 2)}
    # 3-QK uniform (1/3, 1/3, 1/3)
    for i in range(min(m_q, 25)):
        for j in range(i + 1, min(m_q, 25)):
            for k in range(j + 1, min(m_q, 25)):
                qs = (qks_shuf[i], qks_shuf[j], qks_shuf[k])
                ok = True
                for u in verts:
                    pc = sum((q >> u) & 1 for q in qs)
                    cc = sum((r1_map[q] >> u) & 1 for q in qs)
                    if pc * 2 > 3 or cc * 2 < 3:
                        ok = False
                        break
                if ok:
                    return {qs[0]: Fraction(1, 3), qs[1]: Fraction(1, 3), qs[2]: Fraction(1, 3)}
    # 4-QK uniform (1/4 each)
    for i in range(min(m_q, 18)):
        for j in range(i + 1, min(m_q, 18)):
            for k in range(j + 1, min(m_q, 18)):
                for l in range(k + 1, min(m_q, 18)):
                    qs = (qks_shuf[i], qks_shuf[j], qks_shuf[k], qks_shuf[l])
                    ok = True
                    for u in verts:
                        pc = sum((q >> u) & 1 for q in qs)
                        cc = sum((r1_map[q] >> u) & 1 for q in qs)
                        if pc > 2 or cc < 2:
                            ok = False
                            break
                    if ok:
                        return {q: Fraction(1, 4) for q in qs}
    # Uniform over all QKs
    ok = True
    for u in verts:
        pc = sum((q >> u) & 1 for q in qks)
        cc = sum((r1_map[q] >> u) & 1 for q in qks)
        if pc * 2 > m_q or cc * 2 < m_q:
            ok = False
            break
    if ok:
        return {q: Fraction(1, m_q) for q in qks}
    return None

def is_hb_vertex(out, inn, H, A, b):
    cl = (1 << b) | (inn[b] & H)
    if cl & A:
        return False
    m = cl
    while m:
        y = (m & -m).bit_length() - 1
        m &= m - 1
        if (((out[y] | inn[y]) & H) & A) != A:
            return False
    return True

def has_hb(n, out, inn, H, A):
    if A == 0 or bin(A).count("1") == 1:
        return True
    m = H
    while m:
        b = (m & -m).bit_length() - 1
        m &= m - 1
        if is_hb_vertex(out, inn, H, A, b):
            return True
    return False

def rand_sf_digraph(n, rng, allow_digon=True, allow_sink=True, p_arc=0.35):
    """Generate a random source-free digraph on n vertices."""
    for _ in range(200):
        adj = {u: [] for u in range(n)}
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if not allow_digon and u in adj[v]:
                    continue
                if rng.random() < p_arc:
                    adj[u].append(v)
        # Ensure source-free
        for v in range(n):
            has_in = any(v in adj[u] for u in range(n))
            if not has_in:
                cands = [u for u in range(n) if u != v and (allow_digon or u not in adj[v])]
                if not cands:
                    break
                u = rng.choice(cands)
                adj[u].append(v)
        out, inn = build_bitmasks(n, adj)
        if is_sf(n, inn):
            if not allow_sink and has_sink(n, out):
                continue
            return adj, out, inn
    raise RuntimeError("Failed to generate SF digraph")

# ============================================================================
# LIFT FUNCTIONS (CONSTRUCTIVE EXACT FRACTION)
# ============================================================================

def lift_thm_A(n, out, inn, u1, u2, mu_H):
    """Constructive Theorem A lift from JSS(H) to JSS(D)."""
    W = out[u2] & ~(1 << u1)
    Z = (1 << u1) | (1 << u2) | W
    H = ((1 << n) - 1) & ~Z
    A1 = inn[u1] & H
    a0 = Fraction(0)
    a1 = Fraction(0)
    a2 = Fraction(0)
    e_type = {}
    for q, w in mu_H.items():
        if q & A1:
            e_type[q] = 0
            a0 += w
        elif is_qk(n, out, q | (1 << u2)):
            e_type[q] = 1
            a1 += w
        else:
            e_type[q] = 2
            a2 += w
    assert a0 <= Fraction(1, 2) and a2 <= Fraction(1, 2), f"Thm A bounds fail: a0={a0}, a2={a2}"
    theta = (Fraction(1, 2) - a2) / a1 if a1 > 0 else Fraction(0)
    assert Fraction(0) <= theta <= Fraction(1), f"Bad theta={theta}"
    nu = {}
    def add_w(q, w):
        if w > 0:
            nu[q] = nu.get(q, Fraction(0)) + w
    for q, w in mu_H.items():
        t = e_type[q]
        if t == 0:
            add_w(q | (1 << u2), w)
        elif t == 2:
            add_w(q | (1 << u1), w)
        else:
            add_w(q | (1 << u1), theta * w)
            add_w(q | (1 << u2), (Fraction(1) - theta) * w)
    verify_jss(n, out, nu)
    return nu, (a0, a1, a2, theta)

def classify_Dp_events(n, out_Dp, p, w, mu_Dp):
    """Partition Q' in supp(mu_Dp) into A, B1, B2, C1, C2."""
    a = b1 = b2 = c1 = c2 = Fraction(0)
    ev = {}
    for q, wt in mu_Dp.items():
        r1 = q
        m = q
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r1 |= out_Dp[u]
        p_in = bool((q >> p) & 1)
        w_in = bool((q >> w) & 1)
        p_cov = bool((r1 >> p) & 1)
        assert not (p_in and w_in), "p and w both in Q' despite p->w in D'"
        if p_in:
            ev[q] = "A"; a += wt
        elif w_in:
            if p_cov:
                ev[q] = "B1"; b1 += wt
            else:
                ev[q] = "B2"; b2 += wt
        else:
            if p_cov:
                ev[q] = "C1"; c1 += wt
            else:
                ev[q] = "C2"; c2 += wt
    return ev, (a, b1, b2, c1, c2)

def lift_thm_B_L3(n, out_D, out_Dp, p, w, u1, u2, u3, mu_Dp):
    """Constructive Theorem B (L=3) lift using exact closed-form (gamma1, beta)."""
    ev, (a, b1, b2, c1, c2) = classify_Dp_events(n, out_Dp, p, w, mu_Dp)
    g1 = min(Fraction(1), Fraction(1, 2) / c1) if c1 > 0 else Fraction(0)
    t = min(Fraction(1, 2), b1 + c1)
    beta = (t - g1 * c1) / b1 if b1 > 0 else Fraction(0)
    assert Fraction(0) <= g1 <= Fraction(1) and Fraction(0) <= beta <= Fraction(1)
    nu = {}
    def add_w(q, wt):
        if wt > 0:
            nu[q] = nu.get(q, Fraction(0)) + wt
    for q, wt in mu_Dp.items():
        e = ev[q]
        if e == "A":
            add_w(q | (1 << u3), wt)
        elif e in ("B2", "C2"):
            add_w(q | (1 << u1), wt)
        elif e == "B1":
            add_w(q | (1 << u2), beta * wt)
            add_w(q | (1 << u1), (Fraction(1) - beta) * wt)
        elif e == "C1":
            add_w(q | (1 << u2), g1 * wt)
            add_w(q | (1 << u1) | (1 << u3), (Fraction(1) - g1) * wt)
    verify_jss(n, out_D, nu)
    return nu

def lift_thm_B_L4(n, out_D, out_Dp, p, w, u1, u2, u3, u4, mu_Dp):
    """Constructive Theorem B+ (L=4) direct contraction lift."""
    ev, (a, b1, b2, c1, c2) = classify_Dp_events(n, out_Dp, p, w, mu_Dp)
    # Set t = beta*b1 + g1*c1 = 1/2 - a (always in [0, b1+c1] since a<=1/2 and a+b1+c1>=1/2)
    t = Fraction(1, 2) - a
    g1 = min(Fraction(1), t / c1) if c1 > 0 else Fraction(0)
    beta = (t - g1 * c1) / b1 if b1 > 0 else Fraction(0)
    assert Fraction(0) <= g1 <= Fraction(1) and Fraction(0) <= beta <= Fraction(1)
    nu = {}
    def add_w(q, wt):
        if wt > 0:
            nu[q] = nu.get(q, Fraction(0)) + wt
    for q, wt in mu_Dp.items():
        e = ev[q]
        if e == "A":
            add_w(q | (1 << u2) | (1 << u4), wt)
        elif e in ("B2", "C2"):
            add_w(q | (1 << u1) | (1 << u3), wt)
        elif e == "B1":
            add_w(q | (1 << u2), beta * wt)
            add_w(q | (1 << u1) | (1 << u3), (Fraction(1) - beta) * wt)
        elif e == "C1":
            add_w(q | (1 << u2) | (1 << u4), g1 * wt)
            add_w(q | (1 << u1) | (1 << u3), (Fraction(1) - g1) * wt)
    verify_jss(n, out_D, nu)
    return nu

def lift_thm_B_L5(n, out_D, out_Dp, p, w, u1, u2, u3, u4, u5, mu_Dp):
    """Constructive Theorem B+ (L=5) direct contraction lift."""
    ev, (a, b1, b2, c1, c2) = classify_Dp_events(n, out_Dp, p, w, mu_Dp)
    g1 = min(Fraction(1), Fraction(1, 2) / c1) if c1 > 0 else Fraction(0)
    t = min(Fraction(1, 2), b1 + c1)
    beta = (t - g1 * c1) / b1 if b1 > 0 else Fraction(0)
    p3_base = a + (Fraction(1) - g1) * c1
    r = Fraction(1) - t - p3_base
    delta = (Fraction(1, 2) - p3_base) / r if r > 0 else Fraction(0)
    assert Fraction(0) <= g1 <= Fraction(1) and Fraction(0) <= beta <= Fraction(1) and Fraction(0) <= delta <= Fraction(1)
    nu = {}
    def add_w(q, wt):
        if wt > 0:
            nu[q] = nu.get(q, Fraction(0)) + wt
    for q, wt in mu_Dp.items():
        e = ev[q]
        if e == "A":
            add_w(q | (1 << u3) | (1 << u5), wt)
        elif e in ("B2", "C2"):
            add_w(q | (1 << u1) | (1 << u3), delta * wt)
            add_w(q | (1 << u1) | (1 << u4), (Fraction(1) - delta) * wt)
        elif e == "B1":
            add_w(q | (1 << u2) | (1 << u4), beta * wt)
            add_w(q | (1 << u1) | (1 << u3), (Fraction(1) - beta) * delta * wt)
            add_w(q | (1 << u1) | (1 << u4), (Fraction(1) - beta) * (Fraction(1) - delta) * wt)
        elif e == "C1":
            add_w(q | (1 << u2) | (1 << u4), g1 * wt)
            add_w(q | (1 << u1) | (1 << u3) | (1 << u5), (Fraction(1) - g1) * wt)
    verify_jss(n, out_D, nu)
    return nu

def lift_thm_C_L2(n, out_D, out_Dp, p, w, u1, u2, mu_Dp):
    """Constructive Theorem C (Conditional L=2) lift when a + c1 >= 1/2."""
    ev, (a, b1, b2, c1, c2) = classify_Dp_events(n, out_Dp, p, w, mu_Dp)
    assert a <= Fraction(1, 2) and a + c1 >= Fraction(1, 2), f"Thm C condition fail: a={a}, c1={c1}"
    theta = (Fraction(1, 2) - a) / c1 if c1 > 0 else Fraction(0)
    assert Fraction(0) <= theta <= Fraction(1)
    nu = {}
    def add_w(q, wt):
        if wt > 0:
            nu[q] = nu.get(q, Fraction(0)) + wt
    for q, wt in mu_Dp.items():
        e = ev[q]
        if e == "A":
            add_w(q | (1 << u2), wt)
        elif e in ("B1", "B2", "C2"):
            add_w(q | (1 << u1), wt)
        elif e == "C1":
            add_w(q | (1 << u2), theta * wt)
            add_w(q | (1 << u1), (Fraction(1) - theta) * wt)
    verify_jss(n, out_D, nu)
    return nu

def lift_thm_A_plus(n, out, inn, u1, u2, H, R_ker, mu_H):
    """Constructive Theorem A+ (Iterative-Peeling Isolated-Bridge) lift."""
    A1 = inn[u1] & H
    a0 = a1 = a2 = Fraction(0)
    e_type = {}
    for q, w in mu_H.items():
        if q & A1:
            e_type[q] = 0; a0 += w
        elif is_qk(n, out, q | (1 << u2)):
            e_type[q] = 1; a1 += w
        else:
            e_type[q] = 2; a2 += w
    assert a0 <= Fraction(1, 2) and a2 <= Fraction(1, 2)
    theta = (Fraction(1, 2) - a2) / a1 if a1 > 0 else Fraction(0)
    nu = {}
    def add_w(q, w):
        if w > 0:
            nu[q] = nu.get(q, Fraction(0)) + w
    for q, w in mu_H.items():
        t = e_type[q]
        if t == 0:
            add_w(q | (1 << u2), w)
        elif t == 2:
            add_w(q | (1 << u1) | R_ker, w)
        else:
            add_w(q | (1 << u1) | R_ker, theta * w)
            add_w(q | (1 << u2), (Fraction(1) - theta) * w)
    verify_jss(n, out, nu)
    return nu

def lift_thm_D(n, out, inn, u1, u2, H, mu_H):
    """Constructive Theorem D (2-Step Non-Isolated Bridge with A2 != empty) lift."""
    A1 = inn[u1] & H
    A2 = inn[u2] & H
    p11 = p10 = p01 = q1 = q2 = Fraction(0)
    e_type = {}
    for q, w in mu_H.items():
        h1 = bool(q & A1)
        h2 = bool(q & A2)
        if h1 and h2:
            e_type[q] = "11"; p11 += w
        elif h1 and not h2:
            e_type[q] = "10"; p10 += w
        elif not h1 and h2:
            e_type[q] = "01"; p01 += w
        else:
            if is_qk(n, out, q | (1 << u2)):
                e_type[q] = "00+"; q1 += w
            else:
                e_type[q] = "00-"; q2 += w
    assert p10 <= Fraction(1, 2) <= p10 + q1, f"Thm D bounds fail: p10={p10}, q1={q1}"
    theta = (p10 + q1 - Fraction(1, 2)) / q1 if q1 > 0 else Fraction(0)
    assert Fraction(0) <= theta <= Fraction(1)
    nu = {}
    def add_w(q, w):
        if w > 0:
            nu[q] = nu.get(q, Fraction(0)) + w
    for q, w in mu_H.items():
        e = e_type[q]
        if e == "11":
            add_w(q, w)
        elif e == "10":
            add_w(q | (1 << u2), w)
        elif e in ("01", "00-"):
            add_w(q | (1 << u1), w)
        else:
            add_w(q | (1 << u1), theta * w)
            add_w(q | (1 << u2), (Fraction(1) - theta) * w)
    verify_jss(n, out, nu)
    return nu, (p11, p10, p01, q1, q2, theta)

# ============================================================================
# SUITE 1A: AUDIT OF LANE 215 THEOREM A (75 STRICT INSTANCES)
# ============================================================================
def run_suite_1a():
    print("=== Suite 1A: Independent Audit of Lane 215 Theorem A (2-Step Isolated-Bridge) ===")
    rng = random.Random(21701)
    stats = {"total": 0, "digon_u2u1": 0, "W_empty": 0, "W_ge2": 0, "A1_ge2_hb": 0,
             "W_to_u1u2H": 0, "H_to_W": 0, "sink_H": 0, "non_sc_H": 0, "a1_zero": 0}
    # First: explicit adversarial a1=0 instance!
    # H = digon 0 <-> 1, mu_H = 1/2 {0} + 1/2 {1}; u1=2, u2=3, W={4}.
    # A1 = {0}: on {0} -> E0 (prob 1/2); on {1}: 1->0->2 so 1 2-reaches 2 -> E1 (prob 1/2).
    # Wait: to get a1=0, we need Q in H with 0 not in Q AND 0 not in N^+(Q) -> dist(Q, 0)=2!
    # Take H = C_4: 0->1->2->3->0, mu_H = 1/2 {0,2} + 1/2 {1,3}.
    # Wait: on {1,3}, 3->0 so 0 is 1-covered!
    # Take H = C_3 + digon or 5-vertex H where a0=1/2, a2=1/2, a1=0:
    # H on {0,1,2,3}: 0->1, 1->0, 1->2, 2->3, 3->1 (0 is at dist 2 from {2}?! 2->3->1->0 is dist 3! Add 2->1!)
    # H: 0->1, 1->0, 0->2, 2->1, 2->3, 3->2!
    # Q1 = {0, 3}: 0->1,2; 3->2 -> QK! (0 in Q1 -> E0, prob 1/2)
    # Q2 = {2}: 2->1,3; 1->0 -> QK! (0 is at dist 2 from {2}, NOT 1-reached! -> E2, prob 1/2!)
    # Check JSS of mu_H = 1/2 {0,3} + 1/2 {2}:
    #   p(0)=1/2, c(0)=1/2; p(1)=0, c(1)=1; p(2)=1/2, c(2)=1; p(3)=1/2, c(3)=1!
    # Here A1={0}, u1=4, u2=5, W={6} (4->5, 5->6, 0->4): a0=1/2, a1=0, a2=1/2!!
    adj_a1z = {0: [1, 2, 4], 1: [0], 2: [1, 3], 3: [2], 4: [5], 5: [6], 6: [2]}
    out_z, inn_z = build_bitmasks(7, adj_a1z)
    mu_z = {(1<<0)|(1<<3): Fraction(1, 2), (1<<2): Fraction(1, 2)}
    verify_jss(7, out_z, mu_z, 0b1111)
    _, (a0, a1, a2, theta) = lift_thm_A(7, out_z, inn_z, 4, 5, mu_z)
    assert a1 == 0 and a0 == Fraction(1, 2) and a2 == Fraction(1, 2)
    stats["total"] += 1
    stats["a1_zero"] += 1

    # Generate 74 diverse random + adversarial instances
    while stats["total"] < 75:
        nH = rng.choice([3, 4, 5, 6])
        w_sz = 0 if stats["W_empty"] < 10 else rng.choice([1, 2, 3])
        n = nH + 2 + w_sz
        u1, u2 = nH, nH + 1
        Ws = list(range(nH + 2, n))
        adj_H, out_H, inn_H = rand_sf_digraph(nH, rng, allow_digon=True, allow_sink=True, p_arc=0.45)
        H_mask = (1 << nH) - 1
        mu_H = find_jss_exact(nH, out_H, H_mask, rng)
        if mu_H is None:
            continue
        # Build full D
        adj = {u: list(adj_H[u]) for u in range(nH)}
        adj[u1] = [u2]
        adj[u2] = list(Ws)
        for w in Ws:
            adj[w] = []
        # Optional digon u2 -> u1
        digon_flag = (stats["digon_u2u1"] < 15) or (rng.random() < 0.25)
        if digon_flag:
            adj[u2].append(u1)
        # Choose A1: either |A1|=1 or |A1|>=2 with HB in H
        want_hb = (stats["A1_ge2_hb"] < 15)
        A1_verts = None
        if want_hb:
            # Find a vertex b in H and form A1 = {a in H \ N^-_H[b] : complete to N^-_H[b]}
            for b in range(nH):
                cl = (1 << b) | (inn_H[b] & H_mask)
                cands = []
                for a in range(nH):
                    if (cl >> a) & 1:
                        continue
                    ok = True
                    m = cl
                    while m:
                        y = (m & -m).bit_length() - 1
                        m &= m - 1
                        if not (((out_H[y] | inn_H[y]) >> a) & 1):
                            ok = False
                            break
                    if ok:
                        cands.append(a)
                if len(cands) >= 2:
                    A1_verts = cands[:2]
                    break
        if A1_verts is None:
            A1_verts = [rng.randrange(nH)]
        for a in A1_verts:
            adj[a].append(u1)
        # Adversarial arcs involving W (W->u1, W->u2, W->H, H->W, u1->W, W->W)
        w_back = False
        h_to_w = False
        for w in Ws:
            if rng.random() < 0.4:
                adj[w].append(u1); w_back = True
            if rng.random() < 0.4:
                adj[w].append(u2); w_back = True
            if rng.random() < 0.5:
                adj[w].append(rng.randrange(nH)); w_back = True
            if rng.random() < 0.5:
                adj[rng.randrange(nH)].append(w); h_to_w = True
            if rng.random() < 0.4:
                adj[u1].append(w)
        out_D, inn_D = build_bitmasks(n, adj)
        A1_mask = inn_D[u1] & H_mask
        assert A1_mask != 0 and has_hb(n, out_D, inn_D, H_mask, A1_mask)
        _, (a0, a1, a2, theta) = lift_thm_A(n, out_D, inn_D, u1, u2, mu_H)
        stats["total"] += 1
        if digon_flag: stats["digon_u2u1"] += 1
        if w_sz == 0: stats["W_empty"] += 1
        if w_sz >= 2: stats["W_ge2"] += 1
        if len(A1_verts) >= 2: stats["A1_ge2_hb"] += 1
        if w_back: stats["W_to_u1u2H"] += 1
        if h_to_w: stats["H_to_W"] += 1
        if has_sink(nH, out_H, H_mask): stats["sink_H"] += 1
        if not is_sc(nH, out_H, inn_H, H_mask): stats["non_sc_H"] += 1
        if a1 == 0: stats["a1_zero"] += 1
    print(f"  [PASS] 75/75 exact Fraction lifts verified for Theorem A: {stats}")

# ============================================================================
# SUITE 1B: AUDIT OF LANE 215 THEOREM B (75 STRICT INSTANCES)
# ============================================================================
def run_suite_1b():
    print("=== Suite 1B: Independent Audit of Lane 215 Theorem B (3-Vertex Subdivision Contraction) ===")
    rng = random.Random(21702)
    stats = {"total": 0, "existing_pw": 0, "created_digon": 0, "dm_w_eq_1": 0,
             "dp_p_eq_1": 0, "sink_D": 0, "non_sc_D": 0}
    while stats["total"] < 75:
        nDp = rng.choice([3, 4, 5, 6])
        adj_Dp, out_Dp, inn_Dp = rand_sf_digraph(nDp, rng, allow_digon=True, allow_sink=True, p_arc=0.4)
        # Pick distinct p, w with p -> w in D'
        arcs = [(u, v) for u in range(nDp) for v in adj_Dp[u] if u != v]
        if not arcs:
            continue
        p, w = rng.choice(arcs)
        Dp_mask = (1 << nDp) - 1
        mu_Dp = find_jss_exact(nDp, out_Dp, Dp_mask, rng)
        if mu_Dp is None:
            continue
        # Subdivide p -> w into p -> u1 -> u2 -> u3 -> w (optionally KEEP p -> w in D!)
        keep_pw = (stats["existing_pw"] < 15) and (rng.random() < 0.5)
        n = nDp + 3
        u1, u2, u3 = nDp, nDp + 1, nDp + 2
        adj_D = {u: [v for v in adj_Dp[u] if not (u == p and v == w and not keep_pw)] for u in range(nDp)}
        adj_D[p].append(u1)
        adj_D[u1] = [u2]
        adj_D[u2] = [u3]
        adj_D[u3] = [w]
        out_D, inn_D = build_bitmasks(n, adj_D)
        assert is_sf(n, inn_D)
        # Pad out_Dp to length n for lift helper
        out_Dp_pad = out_Dp + [0, 0, 0]
        lift_thm_B_L3(n, out_D, out_Dp_pad, p, w, u1, u2, u3, mu_Dp)
        stats["total"] += 1
        if keep_pw: stats["existing_pw"] += 1
        if (out_D[w] >> p) & 1: stats["created_digon"] += 1
        if bin(inn_D[w]).count("1") == 1: stats["dm_w_eq_1"] += 1
        if bin(out_D[p]).count("1") == 1: stats["dp_p_eq_1"] += 1
        if has_sink(n, out_D): stats["sink_D"] += 1
        if not is_sc(n, out_D, inn_D): stats["non_sc_D"] += 1
    print(f"  [PASS] 75/75 exact Fraction lifts verified for Theorem B: {stats}")

# ============================================================================
# SUITE 2A: SHARP REFUTATION WITNESSES (L=1, L=2, NAIVE PEELING)
# ============================================================================
def run_suite_2a():
    print("=== Suite 2A: Sharp Counterexamples (Naive L=1, Naive L=2, Naive Peeling) ===")
    # 1. Naive L=1 contraction fails on C_3 -> C_4: {0} in QK(C_3) has ZERO QK-lifts to C_4
    adj_C3 = {0: [1], 1: [2], 2: [0]}
    out_C3, _ = build_bitmasks(3, adj_C3)
    mu_C3 = {1<<0: Fraction(1, 3), 1<<1: Fraction(1, 3), 1<<2: Fraction(1, 3)}
    verify_jss(3, out_C3, mu_C3)
    adj_C4 = {0: [3], 1: [2], 2: [0], 3: [1]} # subdivide 0->1 into 0->3->1
    out_C4, _ = build_bitmasks(4, adj_C4)
    qks_C4 = get_qks_sub(4, out_C4)
    lifts_0 = [q for q in qks_C4 if (q & 0b111) == (1 << 0)]
    assert lifts_0 == [], f"Expected 0 lifts of {{0}} in C_4, got {lifts_0}"
    print("  [PASS] Sharp L=1 counterexample verified: C_3 -> C_4, Q'={0} has 0 QK-lifts.")

    # 2. Naive L=2 contraction fails on 5-vertex purely oriented SC Delta^+- <= 2 digraph D'
    adj_Dp = {0: [1], 1: [3], 2: [0, 4], 3: [2], 4: [1]}
    out_Dp, inn_Dp = build_bitmasks(5, adj_Dp)
    assert is_sc(5, out_Dp, inn_Dp) and not has_digon(5, out_Dp)
    mu_Dp = {(1<<1)|(1<<2): Fraction(1, 2), (1<<3)|(1<<4): Fraction(1, 2)}
    verify_jss(5, out_Dp, mu_Dp)
    adj_D2 = {0: [5], 1: [3], 2: [0, 4], 3: [2], 4: [1], 5: [6], 6: [1]}
    out_D2, inn_D2 = build_bitmasks(7, adj_D2)
    assert is_sc(7, out_D2, inn_D2) and not has_digon(7, out_D2)
    qks_D2 = get_qks_sub(7, out_D2)
    lifts_q1 = [q for q in qks_D2 if (q & 0b11111) == ((1<<1)|(1<<2))]
    lifts_q2 = [q for q in qks_D2 if (q & 0b11111) == ((1<<3)|(1<<4))]
    assert lifts_q1 == [(1<<1)|(1<<2)|(1<<5)] and lifts_q2 == [(1<<3)|(1<<4)|(1<<5)]
    # Every fiberwise lift forces p(u1=5) = 1 > 1/2!
    print("  [PASS] Sharp oriented SC L=2 counterexample verified: every fiberwise lift forces p(u1)=1 > 1/2.")

    # 3. Sharp naive-peeling counterexample for Theorem A+:
    # H' = C_3 (0->1->2->0), u1=3, u2=4, W={5}, S={6}: 0->3->4->5->6->1 (6 has N^-(6)={5}, u1 -/-> 6, 6->1 in H')
    # Then Q U {u1} = Q U {3} does NOT 2-reach s=6 (dist 3: 3->4->5->6), and Q U {3,6} fails independence when 1 in Q!
    adj_np = {0: [1, 3], 1: [2], 2: [0], 3: [4], 4: [5], 5: [6], 6: [1]}
    out_np, inn_np = build_bitmasks(7, adj_np)
    assert is_sc(7, out_np, inn_np)
    # Q = {1} in H'={0,1,2} misses A1={0}, yet {1, 3} is NOT a QK of D (6 is at dist 3!) and {1, 3, 6} is NOT independent (6->1)!
    assert not is_qk(7, out_np, (1<<1)|(1<<3))
    assert not is_qk(7, out_np, (1<<1)|(1<<3)|(1<<6))
    print("  [PASS] Sharp naive-peeling counterexample verified: peeled s=6 unreached by Q U {u1} and conflicts with H'.")

# ============================================================================
# SUITE 2B: NEW THEOREM B+ (DIRECT L=4 AND L=5 CONTRACTION => ALL L>=3)
# ============================================================================
def run_suite_2b():
    print("=== Suite 2B: New Theorem B+ (Direct L=4 and L=5 Contraction => All L >= 3) ===")
    rng = random.Random(21703)
    for L in (4, 5):
        cnt = 0
        dig_cnt = 0
        pw_cnt = 0
        while cnt < 30:
            nDp = rng.choice([3, 4, 5])
            adj_Dp, out_Dp, inn_Dp = rand_sf_digraph(nDp, rng, allow_digon=True, allow_sink=True, p_arc=0.45)
            arcs = [(u, v) for u in range(nDp) for v in adj_Dp[u] if u != v]
            if not arcs:
                continue
            p, w = rng.choice(arcs)
            mu_Dp = find_jss_exact(nDp, out_Dp, (1 << nDp) - 1, rng)
            if mu_Dp is None:
                continue
            keep_pw = (pw_cnt < 6) and (rng.random() < 0.4)
            n = nDp + L
            us = list(range(nDp, n))
            adj_D = {u: [v for v in adj_Dp[u] if not (u == p and v == w and not keep_pw)] for u in range(nDp)}
            adj_D[p].append(us[0])
            for i in range(L - 1):
                adj_D[us[i]] = [us[i + 1]]
            adj_D[us[-1]] = [w]
            out_D, inn_D = build_bitmasks(n, adj_D)
            out_Dp_pad = out_Dp + [0] * L
            if L == 4:
                lift_thm_B_L4(n, out_D, out_Dp_pad, p, w, us[0], us[1], us[2], us[3], mu_Dp)
            else:
                lift_thm_B_L5(n, out_D, out_Dp_pad, p, w, us[0], us[1], us[2], us[3], us[4], mu_Dp)
            cnt += 1
            if (out_D[w] >> p) & 1: dig_cnt += 1
            if keep_pw: pw_cnt += 1
        print(f"  [PASS] L={L}: 30/30 exact Fraction direct-contraction lifts verified (digon={dig_cnt}, existing_pw={pw_cnt}).")

# ============================================================================
# SUITE 2C: NEW THEOREM C (CONDITIONAL 2-VERTEX SUBDIVISION CONTRACTION)
# ============================================================================
def run_suite_2c():
    print("=== Suite 2C: New Theorem C (Conditional 2-Vertex Subdivision Contraction) ===")
    rng = random.Random(21704)
    stats = {"total": 0, "cond_i_vp": 0, "cond_ii_v_neq_p": 0, "w_to_p_digon": 0, "dm_w_eq_1": 0}
    while stats["total"] < 60:
        nDp = rng.choice([4, 5, 6])
        adj_Dp, out_Dp, inn_Dp = rand_sf_digraph(nDp, rng, allow_digon=True, allow_sink=True, p_arc=0.5)
        Dp_mask = (1 << nDp) - 1
        # Find an arc p->w satisfying Theorem C condition
        found = None
        arcs = [(u, v) for u in range(nDp) for v in adj_Dp[u] if u != v]
        rng.shuffle(arcs)
        for p, w in arcs:
            target = ((1 << p) | inn_Dp[p]) & ~(1 << w)
            adj_w = (out_Dp[w] | inn_Dp[w]) | (1 << p)
            good = target & adj_w
            for v in range(nDp):
                if v == w:
                    continue
                cl = (1 << v) | inn_Dp[v]
                if (cl & good) == cl:
                    if stats["cond_ii_v_neq_p"] < 15 and v == p:
                        continue
                    found = (p, w, v)
                    break
            if found:
                break
        if not found:
            continue
        p, w, v = found
        mu_Dp = find_jss_exact(nDp, out_Dp, Dp_mask, rng)
        if mu_Dp is None:
            continue
        n = nDp + 2
        u1, u2 = nDp, nDp + 1
        adj_D = {u: [x for x in adj_Dp[u] if not (u == p and x == w)] for u in range(nDp)}
        adj_D[p].append(u1)
        adj_D[u1] = [u2]
        adj_D[u2] = [w]
        out_D, inn_D = build_bitmasks(n, adj_D)
        out_Dp_pad = out_Dp + [0, 0]
        lift_thm_C_L2(n, out_D, out_Dp_pad, p, w, u1, u2, mu_Dp)
        stats["total"] += 1
        if v == p: stats["cond_i_vp"] += 1
        else: stats["cond_ii_v_neq_p"] += 1
        if (out_D[w] >> p) & 1: stats["w_to_p_digon"] += 1
        if bin(inn_D[w]).count("1") == 1: stats["dm_w_eq_1"] += 1
    print(f"  [PASS] 60/60 exact Fraction lifts verified for Theorem C: {stats}")

# ============================================================================
# SUITE 2D: NEW THEOREM A+ (ITERATIVE-PEELING ISOLATED-BRIDGE)
# ============================================================================
def run_suite_2d():
    print("=== Suite 2D: New Theorem A+ (Iterative-Peeling Isolated-Bridge) ===")
    rng = random.Random(21705)
    stats = {"total": 0, "S_cov_only": 0, "S_add_only": 0, "S_both": 0,
             "digon_u2u1": 0, "multi_layer": 0, "A1_ge2_hb": 0}
    while stats["total"] < 60:
        nH = rng.choice([3, 4, 5])
        w_sz = rng.choice([1, 2])
        mode = stats["total"] % 3 # 0: S_cov only, 1: S_add only, 2: both
        n_cov = 1 if mode in (0, 2) else 0
        n_add = rng.choice([1, 2]) if mode in (1, 2) else 0
        n = nH + 2 + w_sz + n_cov + n_add
        u1, u2 = nH, nH + 1
        Ws = list(range(nH + 2, nH + 2 + w_sz))
        Scov = list(range(nH + 2 + w_sz, nH + 2 + w_sz + n_cov))
        Sadd = list(range(nH + 2 + w_sz + n_cov, n))
        adj_H, out_H, inn_H = rand_sf_digraph(nH, rng, allow_digon=True, allow_sink=True, p_arc=0.45)
        H_mask = (1 << nH) - 1
        mu_H = find_jss_exact(nH, out_H, H_mask, rng)
        if mu_H is None:
            continue
        adj = {u: list(adj_H[u]) for u in range(nH)}
        adj[u1] = [u2] + list(Scov)
        adj[u2] = list(Ws)
        digon_flag = (stats["digon_u2u1"] < 15) and (rng.random() < 0.35)
        if digon_flag:
            adj[u2].append(u1)
        for w in Ws:
            adj[w] = []
        for s in Scov:
            adj[s] = []
            # Ensure 2-reached by u2 (via W, or via digon u2->u1->s)
            if not digon_flag or rng.random() < 0.7:
                adj[rng.choice(Ws)].append(s)
            # S_cov CAN have out-arcs to H, Z, or S!
            if rng.random() < 0.7:
                adj[s].append(rng.randrange(nH))
        for idx_s, s in enumerate(Sadd):
            adj[s] = []
            # Ensure 2-reached by u2 via W
            adj[rng.choice(Ws)].append(s)
            # S_add has NO out-arcs to H or u1, may point to W or u2 or other S
            if rng.random() < 0.5:
                adj[s].append(rng.choice(Ws))
        # Optional arc inside Sadd (acyclic so kernel exists) -> creates 2-layer peeling if we add Scov->Sadd or Sadd[0]->Sadd[1]
        ml = False
        if len(Sadd) == 2:
            adj[Sadd[0]].append(Sadd[1]) # kernel is {Sadd[0]}!
            ml = True
        elif Scov and Sadd:
            adj[Scov[0]].append(Sadd[0])
            ml = True
        # Choose A1 (|A1|=1 or HB in H)
        a1_verts = None
        if stats["A1_ge2_hb"] < 12:
            for b in range(nH):
                cl = (1 << b) | (inn_H[b] & H_mask)
                cands = [a for a in range(nH) if not ((cl >> a) & 1) and all(
                    ((out_H[y] | inn_H[y]) >> a) & 1 for y in range(nH) if (cl >> y) & 1
                )]
                if len(cands) >= 2:
                    a1_verts = cands[:2]
                    break
        if a1_verts is None:
            a1_verts = [rng.randrange(nH)]
        for a in a1_verts:
            adj[a].append(u1)
        out_D, inn_D = build_bitmasks(n, adj)
        # Verify peeling produces exact H_mask
        Z = (1 << u1) | (1 << u2)
        for w in Ws: Z |= (1 << w)
        core, peeled = peel_sources(inn_D, ((1 << n) - 1) & ~Z)
        if core != H_mask or peeled == 0:
            continue
        # Kernel R_ker of D[Sadd]:
        R_ker = (1 << Sadd[0]) if Sadd else 0
        lift_thm_A_plus(n, out_D, inn_D, u1, u2, H_mask, R_ker, mu_H)
        stats["total"] += 1
        if mode == 0: stats["S_cov_only"] += 1
        elif mode == 1: stats["S_add_only"] += 1
        else: stats["S_both"] += 1
        if digon_flag: stats["digon_u2u1"] += 1
        if ml: stats["multi_layer"] += 1
        if len(a1_verts) >= 2: stats["A1_ge2_hb"] += 1
    print(f"  [PASS] 60/60 exact Fraction lifts verified for Theorem A+: {stats}")

# ============================================================================
# SUITE 2E: NEW THEOREM D (2-STEP NON-ISOLATED BRIDGE WITH A2 != EMPTY)
# ============================================================================
def run_suite_2e():
    print("=== Suite 2E: New Theorem D (2-Step Non-Isolated Bridge with A2 != empty) ===")
    rng = random.Random(21706)
    stats = {"total": 0, "cond_i_u2r2u1": 0, "cond_ii_v_hb_A2": 0,
             "p11_pos": 0, "A2_ge2": 0, "digon": 0, "non_sc_H": 0, "sink_H": 0}
    while stats["total"] < 60:
        nH = rng.choice([4, 5, 6])
        w_sz = rng.choice([1, 2])
        n = nH + 2 + w_sz
        u1, u2 = nH, nH + 1
        Ws = list(range(nH + 2, n))
        adj_H, out_H, inn_H = rand_sf_digraph(nH, rng, allow_digon=True, allow_sink=True, p_arc=0.5)
        H_mask = (1 << nH) - 1
        mu_H = find_jss_exact(nH, out_H, H_mask, rng)
        if mu_H is None:
            continue
        adj = {u: list(adj_H[u]) for u in range(nH)}
        adj[u1] = [u2]
        adj[u2] = list(Ws)
        for w in Ws:
            adj[w] = [rng.randrange(nH)] if rng.random() < 0.5 else []
        want_i = (stats["total"] % 2 == 0)
        if want_i:
            # Condition (i): u2 ->^{<=2} u1 in Z (either u2->u1 or w->u1), |A1|=1, |A2|=1 (or HB)
            if rng.random() < 0.5:
                adj[u2].append(u1)
            else:
                adj[Ws[0]].append(u1)
            a1_v = rng.randrange(nH)
            a2_v = rng.randrange(nH)
            adj[a1_v].append(u1)
            adj[a2_v].append(u2)
            cond_used = "i"
        else:
            # Condition (ii): pick v in H, find A2 != empty for which v is an HB in H!
            picked = None
            for v in range(nH):
                cl = (1 << v) | (inn_H[v] & H_mask)
                cands = []
                for a in range(nH):
                    if (cl >> a) & 1:
                        continue
                    ok = True
                    m = cl
                    while m:
                        y = (m & -m).bit_length() - 1
                        m &= m - 1
                        if not (((out_H[y] | inn_H[y]) >> a) & 1):
                            ok = False
                            break
                    if ok:
                        cands.append(a)
                if cands:
                    picked = (v, cands[:min(len(cands), 2)])
                    break
            if not picked:
                continue
            v, a2_list = picked
            adj[v].append(u1)
            for a in a2_list:
                adj[a].append(u2)
            cond_used = "ii"
        out_D, inn_D = build_bitmasks(n, adj)
        A2_mask = inn_D[u2] & H_mask
        assert A2_mask != 0
        _, (p11, p10, p01, q1, q2, theta) = lift_thm_D(n, out_D, inn_D, u1, u2, H_mask, mu_H)
        stats["total"] += 1
        if cond_used == "i": stats["cond_i_u2r2u1"] += 1
        else: stats["cond_ii_v_hb_A2"] += 1
        if p11 > 0: stats["p11_pos"] += 1
        if bin(A2_mask).count("1") >= 2: stats["A2_ge2"] += 1
        if has_digon(n, out_D): stats["digon"] += 1
        if not is_sc(nH, out_H, inn_H, H_mask): stats["non_sc_H"] += 1
        if has_sink(nH, out_H, H_mask): stats["sink_H"] += 1
    print(f"  [PASS] 60/60 exact Fraction lifts verified for Theorem D: {stats}")

if __name__ == "__main__":
    run_suite_1a()
    run_suite_1b()
    run_suite_2a()
    run_suite_2b()
    run_suite_2c()
    run_suite_2d()
    run_suite_2e()
    print("\nALL 7 SUITES PASSED (0 failures, 390 constructive exact Fraction lifts + 3 sharp witnesses).")
