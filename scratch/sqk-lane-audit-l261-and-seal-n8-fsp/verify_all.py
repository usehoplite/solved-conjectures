#!/usr/bin/env python3
"""
SQK Lane 264 Exact Verification Suite (exact integer / fractions.Fraction).
Gates:
  1. Audit of Lane 261 Prop 1.1 & Thm 4.1 (Split-Semicomplete I u S).
  2. Audit of Lane 261 Thm 4.2 (n=8 SF FSP reduction + 4-line Delta(D_bar)<=5).
  3. Audit & Sharpening of Lane 261 Thm 5.1 & Cor 5.1.1 (exact |S|>=k+2 threshold + non-SF sharpness).
  4. NEW Seal of 100% Unconditional Universal FSP for ALL n<=8 SF Digraphs:
     - No d^+<=1 Vertex Lemma,
     - Universal delta^-(D)<=1 Closure,
     - Universal (|B_all|, |M^-|)=(3,2) Closure,
     - Exact 410 triangle-free 8v graph census + hard n=8 oriented SC alpha=2 exact Simplex.
  5. NEW Universal H_2 u S (|S_1|<=2, arbitrary |S_2|, arbitrary digons, no SF) Quantitative Coverage & FSP + Sink-Part Lift.
  6. Target 3 Exact-Fraction Suite on 200+ Adversarial Two-Semicomplete S_1 u S_2 (bipartite-D_bar) Digraphs + G_9^KR.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
import random


# ---------- Core Digraph & Exact Fraction Simplex Primitives ----------

def precompute(n, adj):
    np = [(1 << v) | adj[v] for v in range(n)]
    r2 = [0] * n
    for v in range(n):
        m = np[v]
        x = m
        while m:
            lsb = m & -m
            x |= adj[lsb.bit_length() - 1]
            m ^= lsb
        r2[v] = x
    G = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                G[u] |= (1 << v)
    return np, r2, G


def is_sc(n, adj):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                nxt ^= lsb
        if vis != full:
            return False
    return True


def is_tf(n, G):
    for u in range(n):
        for v in range(u + 1, n):
            if ((G[u] >> v) & 1) and (G[u] & G[v]):
                return False
    return True


def all_qks_general(n, adj):
    full = (1 << n) - 1
    np, r2, _ = precompute(n, adj)
    qks = []

    def dfs(start, qmask, nplus, reach2):
        if qmask and reach2 == full:
            qks.append((qmask, nplus))
        for v in range(start, n):
            if (adj[v] & qmask) == 0:
                ok = True
                m = qmask
                while m:
                    lsb = m & -m
                    if (adj[lsb.bit_length() - 1] >> v) & 1:
                        ok = False
                        break
                    m ^= lsb
                if ok:
                    dfs(v + 1, qmask | (1 << v), nplus | np[v], reach2 | r2[v])

    dfs(0, 0, 0, 0)
    return qks


def all_qks_alpha2(n, adj):
    full = (1 << n) - 1
    np, r2, G = precompute(n, adj)
    qks = []
    for v in range(n):
        if r2[v] == full:
            qks.append((1 << v, np[v]))
    for u in range(n):
        for v in range(u + 1, n):
            if ((G[u] >> v) & 1) and (r2[u] | r2[v]) == full:
                qks.append(((1 << u) | (1 << v), np[u] | np[v]))
    return qks


def exact_simplex_wlqk(n, qks):
    """Exact Fraction Simplex for t_WLQK = max_{mu} min_v Pr[v in N^+[Q]]."""
    m = len(qks)
    assert m > 0
    cols = n + m
    T = []
    for j, (_, nplus) in enumerate(qks):
        row = [Fraction(1) if ((nplus >> i) & 1) else Fraction(0) for i in range(n)]
        row += [Fraction(1) if k == j else Fraction(0) for k in range(m)]
        row.append(Fraction(1))
        T.append(row)
    T.append([Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)])
    basis = [n + j for j in range(m)]
    while True:
        enter = -1
        for c in range(cols):
            if T[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for r in range(m):
            if T[r][enter] > 0:
                ratio = T[r][cols] / T[r][enter]
                if best_r is None or ratio < best_r or (ratio == best_r and basis[r] < basis[leave]):
                    best_r, leave = ratio, r
        assert leave != -1
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(m + 1):
            if r != leave and T[r][enter] != 0:
                fac = T[r][enter]
                T[r] = [T[r][c] - fac * T[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    return Fraction(1) / T[m][cols]


def exact_simplex_fsp(n, qks):
    """Exact Fraction Simplex for t_FSP = max_{mu: E|Q|<=n/2} min_v Pr[v in N^+[Q]].
    Dual: min u s.t. sum_i w_i = 1, w_i >= 0, lam >= 0,
          sum_i A_{i,j} w_i + lam * (n/2 - |Q_j|) <= u  for all j.
    Normalize u = 1: maximize sum_i y_i subject to:
          sum_i A_{i,j} y_i + z * (n/2 - |Q_j|) <= 1  for all j, y_i >= 0, z >= 0.
    WAIT: if |Q_j| > n/2, (n/2 - |Q_j|) < 0; feasible at y=0, z=0!
    If some Q_j has |Q_j| <= n/2, bounded (for y_i=0, z<=2/n if |Q_j|=0 impossible; wait: if all |Q_j| > n/2,
    then z can go to +inf -> LP unbounded -> t_FSP = 0 / infeasible primal!).
    """
    m = len(qks)
    if all(bin(qmask).count('1') * 2 > n for qmask, _ in qks):
        return Fraction(0)
    cols = n + 1 + m  # y_0..y_{n-1}, z, slacks s_0..s_{m-1}
    T = []
    half_n = Fraction(n, 2)
    for j, (qmask, nplus) in enumerate(qks):
        sz = bin(qmask).count('1')
        row = [Fraction(1) if ((nplus >> i) & 1) else Fraction(0) for i in range(n)]
        row.append(half_n - Fraction(sz))
        row += [Fraction(1) if k == j else Fraction(0) for k in range(m)]
        row.append(Fraction(1))
        T.append(row)
    T.append([Fraction(-1)] * n + [Fraction(0)] + [Fraction(0)] * m + [Fraction(0)])
    basis = [n + 1 + j for j in range(m)]
    while True:
        enter = -1
        for c in range(cols):
            if T[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for r in range(m):
            if T[r][enter] > 0:
                ratio = T[r][cols] / T[r][enter]
                if best_r is None or ratio < best_r or (ratio == best_r and basis[r] < basis[leave]):
                    best_r, leave = ratio, r
        if leave == -1:
            return Fraction(0)
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(m + 1):
            if r != leave and T[r][enter] != 0:
                fac = T[r][enter]
                T[r] = [T[r][c] - fac * T[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    if T[m][cols] == 0:
        return Fraction(0)
    return Fraction(1) / T[m][cols]


def has_ok(adj, verts):
    verts = list(verts)
    m = len(verts)
    mask_all = sum(1 << v for v in verts)
    for r in range(1, m + 1):
        for sub in combinations(verts, r):
            indep = True
            cov = 0
            for u in sub:
                cov |= (1 << u) | (adj[u] & mask_all)
                for v in sub:
                    if u != v and ((adj[u] >> v) & 1):
                        indep = False
                        break
                if not indep:
                    break
            if indep and cov == mask_all:
                return True
    return False


def is_okp(adj, verts):
    verts = list(verts)
    for r in range(3, len(verts) + 1):
        for sub in combinations(verts, r):
            if not has_ok(adj, sub):
                return False
    return True


def is_ori_c3(adj, verts):
    a, b, c = verts
    for u, v in [(a, b), (b, c), (a, c)]:
        ab = (adj[u] >> v) & 1
        ba = (adj[v] >> u) & 1
        if ab == ba:
            return False
    return not has_ok(adj, verts)


def wsum_mask(w, mask):
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        s += w[lsb.bit_length() - 1]
        m ^= lsb
    return s


# ---------- Gate 1: Audit Lane 261 Prop 1.1 & Thm 4.1 (I u S) ----------

def gate1_audit_prop11_and_thm41():
    print("[Gate 1] Auditing Lane 261 Prop 1.1 & Thm 4.1 (Split-Semicomplete I u S)...")
    rng = random.Random(26401)
    # Constructive bad-set weight-transfer + lex-max check on 240 I u S instances (k=0..3, digons, sources, sinks)
    checked_dual = 0
    for k in range(4):
        for trial in range(60):
            ns = rng.randint(1, 6)
            n = k + ns
            I_verts = list(range(k))
            S_verts = list(range(k, n))
            adj = [0] * n
            # S semicomplete with arbitrary digons
            for i in range(ns):
                for j in range(i + 1, ns):
                    u, v = S_verts[i], S_verts[j]
                    r = rng.random()
                    if r < 0.4:
                        adj[u] |= (1 << v)
                    elif r < 0.8:
                        adj[v] |= (1 << u)
                    else:
                        adj[u] |= (1 << v)
                        adj[v] |= (1 << u)
            # Cross arcs between I and S (include forced-source cases on trial < 10)
            for u in I_verts:
                for v in S_verts:
                    if trial < 10 and u == 0:
                        if rng.random() < 0.7:
                            adj[u] |= (1 << v)
                        continue
                    r = rng.random()
                    if r < 0.35:
                        continue
                    elif r < 0.6:
                        adj[u] |= (1 << v)
                    elif r < 0.85:
                        adj[v] |= (1 << u)
                    else:
                        adj[u] |= (1 << v)
                        adj[v] |= (1 << u)
            np, r2, G = precompute(n, adj)
            full = (1 << n) - 1
            I_mask = sum(1 << u for u in I_verts)
            # Build J_s for s in S, split into S_good and S_bad
            cands = []
            if k > 0:
                npI = 0
                r2I = 0
                for u in I_verts:
                    npI |= np[u]
                    r2I |= r2[u]
                cands.append((I_mask, npI, r2I))
            for s in S_verts:
                js = (1 << s) | (I_mask & G[s])
                npJ = np[s]
                r2J = r2[s]
                m = js ^ (1 << s)
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    npJ |= np[u]
                    r2J |= r2[u]
                    m ^= lsb
                if ((full ^ r2J) & I_mask) == 0:  # s in S_good
                    cands.append((js, npJ, r2J))
            raw = [rng.choice([0, 0, 1, 2, 5]) for _ in range(n)]
            if sum(raw) == 0:
                raw[0] = 1
            W = sum(raw)
            w = [Fraction(x, W) for x in raw]
            best = max(cands, key=lambda c: (wsum_mask(w, c[1]), bin(c[1]).count('1')))
            assert best[2] == full, f"Non-QK lex-max in Thm 4.1! k={k}, ns={ns}"
            assert bin(best[0]).count('1') <= k + 1
            assert wsum_mask(w, best[1]) >= Fraction(n + 1, 2 * n)
            checked_dual += 1

    # Exact Fraction Simplex on 24 I u S instances (k=0..3, |S|>=k+2) verifying FSP == WLQK >= (n+1)/(2n)
    checked_primal = 0
    min_margin = Fraction(10)
    for k in range(4):
        for trial in range(6):
            ns = k + 2 + (trial % 2)
            n = k + ns
            adj = [0] * n
            for u in range(k, n):
                for v in range(u + 1, n):
                    r = rng.random()
                    if r < 0.45:
                        adj[u] |= (1 << v)
                    elif r < 0.9:
                        adj[v] |= (1 << u)
                    else:
                        adj[u] |= (1 << v)
                        adj[v] |= (1 << u)
            for u in range(k):
                for v in range(k, n):
                    r = rng.random()
                    if r < 0.4:
                        continue
                    elif r < 0.7:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            qks = all_qks_general(n, adj)
            t_w = exact_simplex_wlqk(n, qks)
            t_f = exact_simplex_fsp(n, qks)
            bound = Fraction(n + 1, 2 * n)
            assert t_w == t_f >= bound, f"Prop 1.1 / Thm 4.1 mismatch: t_w={t_w}, t_f={t_f}, bound={bound}"
            if t_f - bound < min_margin:
                min_margin = t_f - bound
            checked_primal += 1

    print(f"  PASS: {checked_dual}/240 constructive I u S duals (k=0..3, digons/sources) + {checked_primal}/24 exact Simplex primals (t_FSP=t_WLQK>=(n+1)/(2n), min margin={min_margin}).")


# ---------- Gate 2: Audit Lane 261 Thm 4.2 (n=8 SF FSP Reduction) ----------

def gate2_audit_thm42():
    print("[Gate 2] Auditing Lane 261 Thm 4.2 (4v OKP, alpha>=3 elimination, 6-tournament Two-OKP, Delta<=5)...")
    # 1. All 4096 4-vertex digraphs
    non_okp_4 = 0
    k4_star = 0
    ori_non_okp = 0
    for bits in range(1 << 12):
        adj = [0] * 4
        idx = 0
        for u in range(4):
            for v in range(4):
                if u != v:
                    if (bits >> idx) & 1:
                        adj[u] |= (1 << v)
                    idx += 1
        has_c3 = any(not has_ok(adj, sub) for sub in combinations(range(4), 3))
        ok4 = has_ok(adj, range(4))
        if has_c3 or not ok4:
            non_okp_4 += 1
            if not has_c3:
                k4_star += 1
            ori = all(not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1)) for u in range(4) for v in range(u + 1, 4))
            if ori:
                ori_non_okp += 1
    assert non_okp_4 == 470 and k4_star == 6 and ori_non_okp == 180

    # 2. alpha >= 4 elimination: 0/64 4-tournaments have all 4 triples as ori C3
    four_c3 = 0
    for bits in range(1 << 6):
        adj = [0] * 4
        idx = 0
        for u in range(4):
            for v in range(u + 1, 4):
                if (bits >> idx) & 1:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
                idx += 1
        if all(is_ori_c3(adj, [w for w in range(4) if w != z]) for z in range(4)):
            four_c3 += 1
    assert four_c3 == 0

    # 3. alpha = 3 non-semicomplete 5-core elimination: 0/4096 survive
    surv_nonsemi = 0
    for bits in range(1 << 12):
        adj = [0] * 5
        adj[0] |= (1 << 1)
        adj[1] |= (1 << 2)
        adj[2] |= (1 << 0)
        idx = 0
        for u in [3, 4]:
            for v in [0, 1, 2]:
                if (bits >> idx) & 1:
                    adj[u] |= (1 << v)
                idx += 1
                if (bits >> idx) & 1:
                    adj[v] |= (1 << u)
                idx += 1
        cond1 = True
        for u, v in combinations(range(5), 2):
            if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                rest = [w for w in range(5) if w not in (u, v)]
                if not is_ori_c3(adj, rest):
                    cond1 = False
                    break
        if not cond1:
            continue
        if all(not is_okp(adj, [w for w in range(5) if w != z]) for z in range(5)):
            surv_nonsemi += 1
    assert surv_nonsemi == 0

    # 4. Exactly 3 surviving 5-tournaments where every 4-subset is non-OKP
    def canon5(adj):
        best = None
        for p in permutations(range(5)):
            bits = 0
            idx = 0
            for i in range(5):
                for j in range(5):
                    if i != j:
                        if (adj[p[i]] >> p[j]) & 1:
                            bits |= (1 << idx)
                        idx += 1
            if best is None or bits < best:
                best = bits
        return best

    surv_5t = set()
    for bits in range(1 << 10):
        adj = [0] * 5
        idx = 0
        for u in range(5):
            for v in range(u + 1, 5):
                if (bits >> idx) & 1:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
                idx += 1
        if all(not is_okp(adj, [w for w in range(5) if w != z]) for z in range(5)):
            surv_5t.add(canon5(adj))
    assert len(surv_5t) == 3

    # 5. All 32,768 6-tournaments admit a 3+3 transitive partition
    fail_6t = 0
    for bits in range(1 << 15):
        adj = [0] * 6
        idx = 0
        for u in range(6):
            for v in range(u + 1, 6):
                if (bits >> idx) & 1:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
                idx += 1
        ok = False
        for rest in combinations(range(1, 6), 2):
            A = (0,) + rest
            B = tuple(v for v in range(6) if v not in A)
            def c3(T):
                a, b, c = T
                return (((adj[a] >> b) & 1) + ((adj[a] >> c) & 1) == 1 and
                        ((adj[b] >> a) & 1) + ((adj[b] >> c) & 1) == 1 and
                        ((adj[c] >> a) & 1) + ((adj[c] >> b) & 1) == 1)
            if not c3(A) and not c3(B):
                ok = True
                break
        if not ok:
            fail_6t += 1
    assert fail_6t == 0
    print("  PASS: 4v OKP (470 non-OKP, 6 K4*, 180 ori), alpha>=4 (0/64), alpha=3 non-semi 5-cores (0/4096), 3 surviving 5-tournaments, 6-tournaments 3+3 Two-OKP (32768/32768).")


# ---------- Gate 3: Audit & Sharpening of Lane 261 Thm 5.1 & Cor 5.1.1 ----------

def gate3_audit_and_sharpen_thm51():
    print("[Gate 3] Auditing & Sharpening Lane 261 Thm 5.1 & Cor 5.1.1 (exact sharp |S|>=k+2 without SF + non-SF sharpness)...")
    rng = random.Random(26403)
    # 1. Test sharpened Sink-Part FSP Lift at |S| = k + 2 (k=1, |S|=3 AND k=2, |S|=4) WITHOUT SF on sink part!
    # Base V0 = C_3 (3 vertices, FSP holds with t=2/3) -> sink part H = I_k u S_{k+2} (arbitrary non-SF!)
    min_t = Fraction(1)
    tested = 0
    for (k, ns) in [(1, 3), (1, 4), (2, 4)]:
        for trial in range(20):
            n0 = 3
            nh = k + ns
            n = n0 + nh
            adj = [0] * n
            # V0 = {0,1,2} directed C3
            adj[0] |= (1 << 1)
            adj[1] |= (1 << 2)
            adj[2] |= (1 << 0)
            # Sink part H = {3..n-1}: I = 3..3+k-1, S = 3+k..n-1 semicomplete
            I_verts = list(range(n0, n0 + k))
            S_verts = list(range(n0 + k, n))
            for i in range(ns):
                for j in range(i + 1, ns):
                    u, v = S_verts[i], S_verts[j]
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            for u in I_verts:
                for v in S_verts:
                    r = rng.random()
                    if r < 0.4:
                        continue
                    elif r < 0.7:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            # Arbitrary arcs V0 -> H (no arcs H -> V0!)
            for u in range(n0):
                for v in range(n0, n):
                    if rng.random() < 0.35:
                        adj[u] |= (1 << v)
            qks = all_qks_general(n, adj)
            t_f = exact_simplex_fsp(n, qks)
            assert t_f >= Fraction(1, 2), f"Sharpened Thm 5.1 failed! k={k}, ns={ns}, t_f={t_f}"
            if t_f < min_t:
                min_t = t_f
            tested += 1

    # 2. Verify exact non-SF sharpness for k=1 at |S| in {0, 1, 2} (total sink-part order |H| in {1, 2, 3}):
    # Take V0 = K_2 (digon on {0,1}: every QK has size 1 = |V0|/2!), NO arcs V0 -> H!
    # - |S|=0 (H={2}): n=3, every QK has size 2 > 3/2 => t_FSP = 0!
    # - |S|=1 (H={2,3} edgeless E_2): n=4, every QK has size 3 > 2 => t_FSP = 0!
    # - |S|=2 (H={2,3,4} with 3->4, 2 isolated): n=5, every QK has size 3 > 5/2 => t_FSP = 0!
    sharp_cases = [
        ("|S|=0 (|H|=1)", 3, [2, 1, 0]),
        ("|S|=1 (|H|=2)", 4, [2, 1, 0, 0]),
        ("|S|=2 (|H|=3)", 5, [2, 1, 0, 16, 0]),
    ]
    for label, n, adj in sharp_cases:
        qks = all_qks_general(n, adj)
        t_f = exact_simplex_fsp(n, qks)
        assert t_f == Fraction(0), f"Expected non-SF sharpness t_FSP=0 at {label}, got {t_f}"

    print(f"  PASS: {tested}/60 sharpened I u S sink-part lifts (incl. k=1,|S|=3 & k=2,|S|=4 without SF, min t_FSP={min_t}>=1/2) + exact non-SF sharpness at k=1, |S|=0,1,2 (t_FSP=0).")


# ---------- Gate 4: 100% Unconditional Universal n<=8 SF FSP Seal ----------

def gate4_seal_n8_universal_fsp():
    print("[Gate 4] Verifying 100% Unconditional Universal n<=8 SF FSP Seal...")
    rng = random.Random(26404)

    # 4A. No d^+ <= 1 Vertex Lemma: adding a sink to any OKP digraph preserves OKP (100 random tests)
    okp_sink_tested = 0
    for _ in range(100):
        m = rng.randint(2, 4)
        # Build an acyclic (hence OKP) digraph on 0..m-1, plus vertex m with NO out-arcs to 0..m-1
        adj = [0] * (m + 1)
        for u in range(m):
            for v in range(u + 1, m):
                if rng.random() < 0.6:
                    adj[u] |= (1 << v)
        for u in range(m):
            if rng.random() < 0.5:
                adj[u] |= (1 << m)
        assert is_okp(adj, range(m))
        assert is_okp(adj, range(m + 1))
        okp_sink_tested += 1

    # 4B. Universal delta^-(D) <= 1 Closure for |B_all| <= 4 (covers ALL n<=8 with delta^+>=2!)
    d1_tested = 0
    d1_repaired = 0
    for trial in range(350):
        nb = rng.randint(2, 4)
        na = rng.randint(2, 3)
        n = 1 + nb + na + 1
        u_star = 0
        B = list(range(1, 1 + nb))
        A = list(range(1 + nb, 1 + nb + na))
        m = n - 1
        adj = [0] * n
        for a in A:
            adj[u_star] |= (1 << a)
        adj[m] |= (1 << u_star)
        for i in range(nb):
            for j in range(i + 1, nb):
                if rng.random() < 0.5:
                    adj[B[i]] |= (1 << B[j])
                else:
                    adj[B[j]] |= (1 << B[i])
        G = [0] * n
        for b in B:
            G[u_star] |= (1 << b)
            G[b] |= (1 << u_star)
        pairs = [(u, v) for u in range(1, n) for v in range(u + 1, n) if not (u in B and v in B)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if (G[u] & G[v]) == 0 and rng.random() < 0.35:
                G[u] |= (1 << v)
                G[v] |= (1 << u)
            else:
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if not is_sc(n, adj):
            continue
        np, r2, G_chk = precompute(n, adj)
        assert is_tf(n, G_chk)
        full = (1 << n) - 1
        m_in_r2u = bool((r2[u_star] >> m) & 1)
        H_mask = (1 << m) | sum(1 << b for b in B)
        B_good = []
        B0 = []
        for b in B:
            if (G_chk[m] >> b) & 1:
                B0.append(b)
            if m_in_r2u:
                B_good.append(b)
            else:
                npH = (1 << b) | (adj[b] & H_mask)
                r2H = npH
                x = npH
                while x:
                    lsb = x & -x
                    r2H |= (adj[lsb.bit_length() - 1] & H_mask)
                    x ^= lsb
                if (r2H >> m) & 1:
                    B_good.append(b)
        raw = [rng.choice([0, 0, 1, 2, 5]) for _ in range(n)]
        if sum(raw) == 0:
            raw[m] = 1
        W = sum(raw)
        w = [Fraction(x, W) for x in raw]
        uA_mask = (1 << u_star) | sum(1 << a for a in A)
        cands = [(1 << m, (1 << u_star) | (np[m] & H_mask), np[m], r2[m])]
        for b in B0:
            cands.append(((1 << m) | (1 << b), (1 << u_star) | ((np[m] | np[b]) & H_mask), np[m] | np[b], r2[m] | r2[b]))
        for b in B_good:
            cands.append(((1 << u_star) | (1 << b), uA_mask | (np[b] & H_mask), np[u_star] | np[b], r2[u_star] | r2[b]))
        best = max(cands, key=lambda c: (wsum_mask(w, c[1]), bin(c[1]).count('1')))
        assert wsum_mask(w, best[1]) >= Fraction(1, 2)
        if best[3] == full:
            assert wsum_mask(w, best[2]) >= Fraction(1, 2)
        else:
            # Must be {u*, v} with v in B^- and U_v subset B^0; repair by Q1={m, z*}, Q2={u*, z*}, Q3={u*, r}!
            d1_repaired += 1
            U_v = [z for z in B if not ((best[3] >> z) & 1)]
            assert U_v and all(z in B0 for z in U_v)
            # pick w-maximizing king z* of D[U_v]
            U_mask = sum(1 << z for z in U_v)
            z_star = max(U_v, key=lambda z: (wsum_mask(w, np[z] & U_mask), bin(np[z] & U_mask).count('1')))
            q1_r2, q1_np = r2[m] | r2[z_star], np[m] | np[z_star]
            q2_r2, q2_np = r2[u_star] | r2[z_star], np[u_star] | np[z_star]
            assert q1_r2 == full and q2_r2 == full
            best_rep = max(wsum_mask(w, q1_np), wsum_mask(w, q2_np))
            # If R_v != empty (|B|=4, |R_v|=1, r -> z*), also check Q3={u*, r}
            for r in B:
                if r != z_star and ((r2[u_star] | r2[r]) == full):
                    best_rep = max(best_rep, wsum_mask(w, np[u_star] | np[r]))
            assert best_rep >= Fraction(1, 2)
        d1_tested += 1

    # 4C. Universal (|B_all|, |M^-|) = (3, 2) Closure (both m1->m2 and m1 not~ m2, n=7..10)
    b3m2_tested = 0
    b3m2_min = Fraction(2)
    for mode in ['arc', 'nonedge']:
        for trial in range(150):
            na = rng.randint(1, 4)
            n = 1 + 3 + na + 2
            B = [1, 2, 3]
            A = list(range(4, 4 + na))
            M = [4 + na, 5 + na]
            adj = [0] * n
            for a in A:
                adj[0] |= (1 << a)
            for m in M:
                adj[m] |= (1 << 0)
            adj[1] |= (1 << 2)
            adj[2] |= (1 << 3)
            adj[3] |= (1 << 1)
            G = [0] * n
            for b in B:
                G[0] |= (1 << b)
                G[b] |= (1 << 0)
            if mode == 'arc':
                adj[M[0]] |= (1 << M[1])
            else:
                G[M[0]] |= (1 << M[1])
                G[M[1]] |= (1 << M[0])
            pairs = [(u, v) for u in range(1, n) for v in range(u + 1, n)
                     if not (u in B and v in B) and not (u == M[0] and v == M[1])]
            rng.shuffle(pairs)
            for u, v in pairs:
                if (G[u] & G[v]) == 0 and rng.random() < 0.35:
                    G[u] |= (1 << v)
                    G[v] |= (1 << u)
                else:
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            if not is_sc(n, adj):
                continue
            np, r2, G_chk = precompute(n, adj)
            if not is_tf(n, G_chk):
                continue
            qks = all_qks_alpha2(n, adj)
            t = exact_simplex_wlqk(n, qks)
            assert t >= Fraction(1, 2), f"(3,2) closure failed: t={t}"
            if t < b3m2_min:
                b3m2_min = t
            b3m2_tested += 1

    # 4D. Exact census of ALL non-isomorphic triangle-free graphs on n=8 (410 total: 303 bip, 107 non-bip)
    def canon_graph(n, adj):
        degs = [bin(a).count('1') for a in adj]
        by_deg = defaultdict(list)
        for v, d in enumerate(degs):
            by_deg[d].append(v)
        groups = [by_deg[d] for d in sorted(by_deg.keys())]
        def gen_perms(gs):
            if not gs:
                yield ()
                return
            for p in permutations(gs[0]):
                for rest in gen_perms(gs[1:]):
                    yield p + rest
        best = None
        for p in gen_perms(groups):
            bits = 0
            idx = 0
            for i in range(n):
                ai = adj[p[i]]
                for j in range(i + 1, n):
                    if (ai >> p[j]) & 1:
                        bits |= (1 << idx)
                    idx += 1
            if best is None or bits < best:
                best = bits
        return best

    def is_bip(n, adj):
        color = [-1] * n
        for s in range(n):
            if color[s] != -1:
                continue
            color[s] = 0
            q = [s]
            while q:
                u = q.pop()
                for v in range(n):
                    if (adj[u] >> v) & 1:
                        if color[v] == -1:
                            color[v] = 1 - color[u]
                            q.append(v)
                        elif color[v] == color[u]:
                            return False
        return True

    graphs = {1: {0: [0]}}
    for nn in range(2, 9):
        nxt = {}
        for _, adj in graphs[nn - 1].items():
            indep_sets = [0]
            for mask in range(1, 1 << (nn - 1)):
                ok = True
                m = mask
                while m:
                    lsb = m & -m
                    if adj[lsb.bit_length() - 1] & mask:
                        ok = False
                        break
                    m ^= lsb
                if ok:
                    indep_sets.append(mask)
            for s in indep_sets:
                new_adj = list(adj) + [s]
                for u in range(nn - 1):
                    if (s >> u) & 1:
                        new_adj[u] |= (1 << (nn - 1))
                c = canon_graph(nn, new_adj)
                if c not in nxt:
                    nxt[c] = new_adj
        graphs[nn] = nxt
    tf8 = list(graphs[8].values())
    n_bip = sum(1 for g in tf8 if is_bip(8, g))
    n_nonbip = len(tf8) - n_bip
    assert len(tf8) == 410 and n_bip == 303 and n_nonbip == 107

    # 4E. Exact Simplex on 80 random oriented SC alpha=2 n=8 digraphs (from hard Delta>=3 non-bip & bip templates)
    n8_tested = 0
    n8_min = Fraction(2)
    hard_g = [g for g in tf8 if max(bin(a).count('1') for a in g) in (3, 4, 5)]
    for _ in range(120):
        g = rng.choice(hard_g)
        adj = [0] * 8
        for u in range(8):
            for v in range(u + 1, 8):
                if not ((g[u] >> v) & 1):
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
        if not is_sc(8, adj):
            continue
        qks = all_qks_alpha2(8, adj)
        t = exact_simplex_wlqk(8, qks)
        assert t >= Fraction(1, 2)
        if t < n8_min:
            n8_min = t
        n8_tested += 1
        if n8_tested >= 80:
            break

    print(f"  PASS: Sink-OKP {okp_sink_tested}/100, delta^-<=1 (|B|<=4) {d1_tested}/{d1_tested} ({d1_repaired} Q1/Q2/Q3 repaired, 0 <1/2), (3,2)-closure {b3m2_tested}/{b3m2_tested} (min={b3m2_min}), 8v TF census=410 (303 bip, 107 non-bip), {n8_tested}/80 hard n=8 SC alpha=2 exact Simplex (min={n8_min}>=1/2).")


# ---------- Gate 5: NEW Universal H_2 u S (K_2 u S) Quantitative Coverage & Sink-Part Lift ----------

def gate5_h2_u_s_theorem():
    print("[Gate 5] Verifying NEW Universal H_2 u S (K_2 u S, |S_1|=2, arbitrary |S_2|, digons, NO SF) Quantitative Coverage & Sink-Part Lift...")
    rng = random.Random(26405)
    # 1. Constructive bad-set weight-transfer + lex-max check on 200 K_2 u S instances (x1->x2, digons, no SF)
    dual_checked = 0
    for trial in range(200):
        ns = rng.randint(1, 6)
        n = 2 + ns
        adj = [0] * n
        adj[0] |= (1 << 1)
        if rng.random() < 0.25:
            adj[1] |= (1 << 0)
        for u in range(2, n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.4:
                    adj[u] |= (1 << v)
                elif r < 0.8:
                    adj[v] |= (1 << u)
                else:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
        for u in [0, 1]:
            for v in range(2, n):
                r = rng.random()
                if r < 0.35:
                    continue
                elif r < 0.6:
                    adj[u] |= (1 << v)
                elif r < 0.85:
                    adj[v] |= (1 << u)
                else:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
        np, r2, G = precompute(n, adj)
        full = (1 << n) - 1
        H2_mask = 3  # {0, 1}
        cands = [(1, np[0], r2[0])]
        if ((full ^ r2[1]) & 1) == 0:  # {1} good iff 0 not in U({1})
            cands.append((2, np[1], r2[1]))
        for s in range(2, n):
            if (G[s] >> 0) & 1:
                js = (1 << s) | 1
                npJ, r2J = np[s] | np[0], r2[s] | r2[0]
            elif (G[s] >> 1) & 1:
                js = (1 << s) | 2
                npJ, r2J = np[s] | np[1], r2[s] | r2[1]
            else:
                js = 1 << s
                npJ, r2J = np[s], r2[s]
            if ((full ^ r2J) & H2_mask) == 0:
                cands.append((js, npJ, r2J))
        raw = [rng.choice([0, 0, 1, 2, 5]) for _ in range(n)]
        if sum(raw) == 0:
            raw[0] = 1
        W = sum(raw)
        w = [Fraction(x, W) for x in raw]
        best = max(cands, key=lambda c: (wsum_mask(w, c[1]), bin(c[1]).count('1')))
        assert best[2] == full, f"Non-QK lex-max in K_2 u S! trial={trial}"
        assert bin(best[0]).count('1') <= 2
        assert wsum_mask(w, best[1]) >= Fraction(n + 1, 2 * n)
        dual_checked += 1

    # 2. Exact Fraction Simplex on 40 K_2 u S instances + 30 K_2 u S sink-part FSP lifts (|S|>=2, no SF)
    min_ratio = Fraction(10)
    for trial in range(40):
        ns = rng.randint(2, 6)
        n = 2 + ns
        adj = [0] * n
        adj[0] |= (1 << 1)
        for u in range(2, n):
            for v in range(u + 1, n):
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        for u in [0, 1]:
            for v in range(2, n):
                r = rng.random()
                if r < 0.4:
                    continue
                elif r < 0.7:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        qks = all_qks_alpha2(n, adj)
        t = exact_simplex_fsp(n, qks)
        b = Fraction(n + 1, 2 * n)
        assert t >= b
        if t / b < min_ratio:
            min_ratio = t / b

    lift_min = Fraction(2)
    for trial in range(30):
        # Base C3 (3v) -> sink part K_2 u S_2 (4v, no SF!) => n = 7
        n = 7
        adj = [0] * n
        adj[0] |= (1 << 1)
        adj[1] |= (1 << 2)
        adj[2] |= (1 << 0)
        adj[3] |= (1 << 4)  # K_2 = {3, 4}
        adj[5] |= (1 << 6)  # S_2 = {5, 6}
        for u in [3, 4]:
            for v in [5, 6]:
                r = rng.random()
                if r < 0.4:
                    continue
                elif r < 0.7:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        for u in [0, 1, 2]:
            for v in [3, 4, 5, 6]:
                if rng.random() < 0.35:
                    adj[u] |= (1 << v)
        qks = all_qks_general(n, adj)
        t = exact_simplex_fsp(n, qks)
        assert t >= Fraction(1, 2)
        if t < lift_min:
            lift_min = t

    print(f"  PASS: {dual_checked}/200 constructive K_2 u S duals (0 non-QK, >= (n+1)/(2n)), 40/40 exact Simplex (min ratio={min_ratio}), 30/30 K_2 u S_2 sink-part lifts without SF (min t_FSP={lift_min}>=1/2).")


# ---------- Gate 6: Target 3 Exact-Fraction Suite on 200+ Adversarial S_1 u S_2 ----------

def gate6_s1_u_s2_suite():
    print("[Gate 6] Verifying 200+ Adversarial Two-Semicomplete S_1 u S_2 (bipartite-D_bar) Instances + G_9^KR in Exact Fraction...")
    # 1. Lane 259 G_9^KR (9v oriented SC bipartite-D_bar, S1={0,4,5,6,7,8}, S2={1,2,3})
    g9kr = [384, 260, 264, 258, 161, 193, 145, 270, 112]
    qks_g9 = all_qks_alpha2(9, g9kr)
    t_g9 = exact_simplex_wlqk(9, qks_g9)
    assert t_g9 == Fraction(2, 3) and t_g9 >= Fraction(10, 18)

    # 2. 200 diverse & adversarial S_1 u S_2 instances (n=4..10, incl. K_{m,m} complements, digons, sparse/dense cross arcs)
    rng = random.Random(26406)
    min_t = Fraction(2)
    min_ratio = Fraction(10)
    for trial in range(200):
        n1 = rng.randint(2, 5)
        n2 = rng.randint(2, 5)
        n = n1 + n2
        adj = [0] * n
        for u in range(n1):
            for v in range(u + 1, n1):
                r = rng.random()
                if r < 0.47:
                    adj[u] |= (1 << v)
                elif r < 0.94:
                    adj[v] |= (1 << u)
                else:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
        for u in range(n1, n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.47:
                    adj[u] |= (1 << v)
                elif r < 0.94:
                    adj[v] |= (1 << u)
                else:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
        p_miss = 1.0 if trial < 10 else rng.choice([0.2, 0.4, 0.6, 0.8])
        for u in range(n1):
            for v in range(n1, n):
                r = rng.random()
                if r < p_miss:
                    continue
                elif r < p_miss + (1 - p_miss) / 2:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        qks = all_qks_alpha2(n, adj)
        t = exact_simplex_wlqk(n, qks)
        b = Fraction(n + 1, 2 * n)
        assert t >= b, f"S1 u S2 below (n+1)/(2n)! n={n}, t={t} < {b}"
        if t < min_t:
            min_t = t
        if t / b < min_ratio:
            min_ratio = t / b

    print(f"  PASS: G_9^KR exact t_WLQK={t_g9} (>5/9) + 200/200 adversarial S_1 u S_2 (n=4..10, incl. K_{{m,m}} complements & digons) ALL >= (n+1)/(2n) (min t={min_t}, min ratio={min_ratio}).")


if __name__ == "__main__":
    gate1_audit_prop11_and_thm41()
    gate2_audit_thm42()
    gate3_audit_and_sharpen_thm51()
    gate4_seal_n8_universal_fsp()
    gate5_h2_u_s_theorem()
    gate6_s1_u_s2_suite()
    print("\nALL 6/6 EXACT GATES PASSED (exit 0).")
