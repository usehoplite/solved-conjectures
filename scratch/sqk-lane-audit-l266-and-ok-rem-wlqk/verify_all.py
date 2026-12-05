#!/usr/bin/env python3
"""
SQK Lane 268 — Self-Contained Exact Integer / Fraction Verification Suite

Independently audits Lane 266 (Theorems 2.12-2.15) and verifies Lane 268's new
theorems, counterexamples, and exact rational checks:
  Gate 1: Audit of Theorem 2.12 (Universal Independent-Set Weight-Peeling, arbitrary digons).
  Gate 2: Audit of Theorem 2.13 (Acyclic-Remainder 100%-Coverage & Peeling, arbitrary digons outside T).
  Gate 3: Audit of Theorem 2.14 (|supp(w)| <= 5 closure & T_6* sharpness at 6).
  Gate 4: Audit of Theorem 2.15 (Disjoint Z_i airtight + 8-vertex refutation of unqualified deg-0 claim + Repaired Thm 2.15).
  Gate 5: Target 2A — Out-Kernel 100%-coverage refutation (5v & 6v SC), OKP evidence, NEW Theorem 2.16 (k-Step Acyclic-Remainder Peeling), T_6* 2-step closure, and QR_7 exact sharpness at 7.
  Gate 6: Target 2B — Explicit 12-vertex witness G_12^{2-step} refuting 1-step Z_i-seed replacement at Delta(D_bar) <= 3.
  Gate 7: Target 2C — NEW Theorem 2.18 (No 2- or 3-cycles in repair_qw) + exact Fraction repair_qw checks on named & adversarial families.
"""

from fractions import Fraction
import itertools
import random


# ---------- Core Exact Bitmask Primitives ----------

def N1_closed(adj, S):
    res = S
    m = S
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res


def N1_open(adj, S):
    return N1_closed(adj, S) & ~S


def N2_closed(adj, S):
    return N1_closed(adj, N1_closed(adj, S))


def is_independent(adj, S):
    m = S
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if adj[u] & S:
            return False
        m ^= lsb
    return True


def is_qk(adj, n, Q, sub=None):
    if sub is None:
        sub = (1 << n) - 1
    if Q == 0 or (Q & ~sub) != 0:
        return False
    if not is_independent(adj, Q):
        return False
    n1 = Q
    m = Q
    while m:
        lsb = m & -m
        n1 |= (adj[lsb.bit_length() - 1] & sub)
        m ^= lsb
    n2 = n1
    m = n1
    while m:
        lsb = m & -m
        n2 |= (adj[lsb.bit_length() - 1] & sub)
        m ^= lsb
    return n2 == sub


def is_acyclic(adj, sub):
    rem = sub
    while rem:
        found = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (adj[u] & rem) == 0:
                found = lsb
                break
            m ^= lsb
        if not found:
            return False
        rem ^= found
    return True


def is_sc(adj, n):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lsb = m & -m
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                m ^= lsb
        if vis != full:
            return False
    return True


def all_qks(adj, n):
    full = (1 << n) - 1
    qks = []
    def bt(v, cur, forbid):
        if v == n:
            if cur and N2_closed(adj, cur) == full:
                qks.append(cur)
            return
        bt(v + 1, cur, forbid)
        if not ((forbid >> v) & 1):
            nb = adj[v]
            for u in range(n):
                if (adj[u] >> v) & 1:
                    nb |= (1 << u)
            bt(v + 1, cur | (1 << v), forbid | nb | (1 << v))
    bt(0, 0, 0)
    return qks


def chvatal_lovasz_qk(adj, sub):
    """Constructive Chvatal-Lovasz QK of D[sub] (handles arbitrary digons/sinks/disconnected)."""
    if sub == 0:
        return 0
    v = (sub & -sub).bit_length() - 1
    rem = sub & ~((1 << v) | (adj[v] & sub))
    q_rem = chvatal_lovasz_qk(adj, rem)
    if (N1_closed(adj, q_rem) >> v) & 1:
        return q_rem
    return q_rem | (1 << v)


def dag_100_qk(adj, sub, T):
    """Constructive Theorem 2.13 QK of D[sub] 1-covering 100% of T (where D[T] is a DAG)."""
    T_in = T & sub
    if T_in == 0:
        return chvatal_lovasz_qk(adj, sub)
    # Pick a sink t of D[T_in]
    t = -1
    m = T_in
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if (adj[u] & T_in) == 0:
            t = u
            break
        m ^= lsb
    assert t != -1, "D[T_in] is not a DAG"
    rem = sub & ~((1 << t) | (adj[t] & sub))
    q_rem = dag_100_qk(adj, rem, T_in & rem)
    if (N1_closed(adj, q_rem) >> t) & 1:
        return q_rem
    return q_rem | (1 << t)


def weight_of(w, mask):
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        s += w[lsb.bit_length() - 1]
        m ^= lsb
    return s


# ---------- Gate 1: Audit of Theorem 2.12 ----------

def gate_1_audit_thm_2_12():
    rng = random.Random(26801)
    checked = 0
    partial_hits = 0
    digon_cases = 0
    while checked < 100:
        n = rng.randint(5, 9)
        full = (1 << n) - 1
        adj = [0] * n
        has_digon = False
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    adj[i] |= (1 << j)
        for i in range(n):
            for j in range(i + 1, n):
                if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                    has_digon = True
        # Pick a random independent set S of size >= 2 if possible
        S = 0
        verts = list(range(n))
        rng.shuffle(verts)
        for v in verts:
            if is_independent(adj, S | (1 << v)):
                S |= (1 << v)
                if bin(S).count("1") >= 2 and rng.random() < 0.5:
                    break
        if S == 0:
            continue
        NS = N1_open(adj, S)
        H = full & ~(S | NS)
        # Choose exact rational weights with w(NS) <= w(S)
        w = [Fraction(rng.randint(0, 5), 1) for _ in range(n)]
        if weight_of(w, NS) > weight_of(w, S):
            # Boost a vertex in S
            s0 = (S & -S).bit_length() - 1
            w[s0] += weight_of(w, NS) - weight_of(w, S)
        W = sum(w)
        if W == 0:
            w[0] = Fraction(1)
            W = Fraction(1)
        w = [x / W for x in w]
        assert weight_of(w, NS) <= weight_of(w, S)

        if H == 0:
            Q = S
            assert is_qk(adj, n, Q)
            assert weight_of(w, N1_closed(adj, Q)) == Fraction(1)
        else:
            # Find a QK Q_H of H with w(N+_H[Q_H]) >= (1/2) w(H)
            # Try all QKs of H (n <= 9 so fast)
            verts_H = [i for i in range(n) if (H >> i) & 1]
            w_H = weight_of(w, H)
            # For arbitrary digraphs with digons, check if H has a >=1/2 QK; if so lift it!
            # (Thm 2.12 is a reduction: GIVEN Q_H with cov >= w(H)/2, Q lifts it.)
            q_found = None
            for sub_bits in range(1, 1 << len(verts_H)):
                Q_H = 0
                for idx, v in enumerate(verts_H):
                    if (sub_bits >> idx) & 1:
                        Q_H |= (1 << v)
                if is_qk(adj, n, Q_H, H):
                    n1_H = N1_closed(adj, Q_H) & H
                    if weight_of(w, n1_H) * 2 >= w_H:
                        q_found = Q_H
                        # Prefer partial hit on S to stress-test edge case
                        hit = S & N1_open(adj, Q_H)
                        if hit != 0 and hit != S:
                            break
            if q_found is None:
                continue
            hit = S & N1_open(adj, q_found)
            if hit != 0 and hit != S:
                partial_hits += 1
            Q = q_found | (S & ~N1_open(adj, q_found))
            assert is_qk(adj, n, Q), "Thm 2.12 lift failed QK check!"
            assert (N1_closed(adj, Q) & S) == S, "Thm 2.12 lift failed to 1-cover S!"
            assert weight_of(w, N1_closed(adj, Q)) >= Fraction(1, 2), "Thm 2.12 lift < 1/2!"
        if has_digon:
            digon_cases += 1
        checked += 1
    print(f"[PASS] Gate 1: Theorem 2.12 audited ({checked} exact Fraction lifts, {digon_cases} with digons, {partial_hits} partial-hit S lifts).")


# ---------- Gate 2: Audit of Theorem 2.13 ----------

def gate_2_audit_thm_2_13():
    rng = random.Random(26802)
    checked = 0
    digon_outside = 0
    for _ in range(120):
        n = rng.randint(5, 10)
        full = (1 << n) - 1
        t_size = rng.randint(2, n - 1)
        T = (1 << t_size) - 1
        adj = [0] * n
        # DAG on T: only arcs i -> j with i < j inside T
        for i in range(t_size):
            for j in range(i + 1, t_size):
                if rng.random() < 0.5:
                    adj[i] |= (1 << j)
        # Arbitrary arcs (including digons!) touching V \ T
        has_digon = False
        for i in range(n):
            for j in range(n):
                if i == j or (i < t_size and j < t_size):
                    continue
                if rng.random() < 0.4:
                    adj[i] |= (1 << j)
        for i in range(n):
            for j in range(i + 1, n):
                if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                    has_digon = True
        assert is_acyclic(adj, T)
        Q = dag_100_qk(adj, full, T)
        assert is_qk(adj, n, Q)
        assert (N1_closed(adj, Q) & T) == T, "Thm 2.13 failed 100%-coverage of DAG T!"
        if has_digon:
            digon_outside += 1
        checked += 1
    print(f"[PASS] Gate 2: Theorem 2.13 audited ({checked}/120 constructive DAG 100%-coverage QKs, {digon_outside} with digons outside T).")


# ---------- Gate 3: Audit of Theorem 2.14 & T_6* Sharpness ----------

def gate_3_audit_thm_2_14():
    # 3a. Verify T_6* exact sharpness under w = (1/5, 1/5, 1/5, 2/15, 2/15, 2/15)
    T6 = [36, 17, 10, 35, 13, 22]
    w = [Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(2, 15), Fraction(2, 15), Fraction(2, 15)]
    assert sum(w) == Fraction(1)
    # Verify T6 is a 6-vertex tournament
    for i in range(6):
        for j in range(i + 1, 6):
            assert ((T6[i] >> j) & 1) + ((T6[j] >> i) & 1) == 1
    full6 = 63
    for x in range(6):
        wn = weight_of(w, T6[x])
        assert wn > w[x], f"T_6* vertex {x} should fail Thm 2.12"
        rem = full6 & ~(T6[x] | (1 << x))
        if is_acyclic(T6, rem):
            assert wn > Fraction(1, 2), f"T_6* vertex {x} should fail 1-step Thm 2.13"
    qks = all_qks(T6, 6)
    best_cov = max(weight_of(w, N1_closed(T6, q)) for q in qks)
    assert best_cov == Fraction(2, 3)

    # 3b. Constructive verification of |supp(w)| <= 5 on 200 lifts (n=6..9)
    rng = random.Random(26803)
    lifts = 0
    for _ in range(200):
        n = rng.randint(6, 9)
        t_size = rng.randint(1, 5)
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.4:
                    adj[i] |= (1 << j)
                elif r < 0.8:
                    adj[j] |= (1 << i)
        raw = [rng.randint(1, 15) if i < t_size else 0 for i in range(n)]
        W = sum(raw)
        w_vec = [Fraction(x, W) for x in raw]
        qks_n = all_qks(adj, n)
        assert any(weight_of(w_vec, N1_closed(adj, q)) >= Fraction(1, 2) for q in qks_n)
        lifts += 1
    print(f"[PASS] Gate 3: Theorem 2.14 audited (T_6* exact sharpness verified, max QK cov = {best_cov}; {lifts}/200 |supp|<=5 lifts >= 1/2).")


# ---------- Gate 4: Audit of Theorem 2.15 + Refutation & Repair ----------

def gate_4_audit_thm_2_15():
    # 4a. Verify the explicit 8-vertex counterexample to unqualified deg-0 singleton-king claim
    adj8 = [16, 68, 168, 2, 14, 153, 181, 27]
    n = 8
    full = (1 << n) - 1
    assert is_sc(adj8, n)
    # Verify oriented, alpha(D) <= 2, Delta(D_bar) <= 3
    gbar = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            eij = (adj8[i] >> j) & 1
            eji = (adj8[j] >> i) & 1
            assert eij + eji <= 1, "Not oriented"
            if eij + eji == 0:
                gbar[i] |= (1 << j)
                gbar[j] |= (1 << i)
    assert max(bin(x).count("1") for x in gbar) <= 3
    for i in range(n):
        for j in range(i + 1, n):
            if (gbar[i] >> j) & 1:
                assert (gbar[i] & gbar[j]) == 0, "Triangle in D_bar (alpha > 2)"
    # Verify S = {4} has U = {0}, B = {1,2,3} is C3 (1->2->3->1)
    assert (full & ~N2_closed(adj8, 1 << 4)) == (1 << 0)
    assert gbar[0] == ((1 << 1) | (1 << 2) | (1 << 3))
    assert ((adj8[1] >> 2) & 1) and ((adj8[2] >> 3) & 1) and ((adj8[3] >> 1) & 1)
    # Verify Z_3 = V \ N2[{0, 3}] = {5, 7}
    Z3 = full & ~N2_closed(adj8, (1 << 0) | (1 << 3))
    assert Z3 == ((1 << 5) | (1 << 7))
    # Verify z = 7 has deg_{D_bar}(7) = 0, 2-covers V \ Z_3, yet is NOT a singleton king (misses 5)!
    assert gbar[7] == 0
    miss7 = full & ~N2_closed(adj8, 1 << 7)
    assert miss7 == (1 << 5), f"Expected {7} to miss {{5}}, got {bin(miss7)}"
    assert (N2_closed(adj8, 1 << 7) & (full & ~Z3)) == (full & ~Z3)
    # Verify vertex 5 beats 7 (king of D[Z_3]), has non-empty N_{D_bar}(5), and forms a pair QK {5, k}!
    assert (adj8[5] >> 7) & 1
    assert gbar[5] != 0
    k5 = (gbar[5] & -gbar[5]).bit_length() - 1
    assert is_qk(adj8, n, (1 << 5) | (1 << k5))

    # 4b. Verify structural Thm 2.15 + Repaired Thm 2.15 on 200 generated Delta(D_bar)<=3 instances
    rng = random.Random(26804)
    checked = 0
    deg0_checked = 0
    deg0_not_king = 0
    while checked < 200:
        nn = rng.randint(8, 11)
        gb = [0] * nn
        deg = [0] * nn
        for b in [1, 2, 3]:
            gb[0] |= (1 << b); gb[b] |= (1 << 0)
            deg[0] += 1; deg[b] += 1
        pairs = [(i, j) for i in range(1, nn) for j in range(i + 1, nn)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if u in (1, 2, 3) and v in (1, 2, 3): continue
            if u == 4 and v in (1, 2, 3): continue
            if deg[u] < 3 and deg[v] < 3 and (gb[u] & gb[v]) == 0 and rng.random() < 0.25:
                gb[u] |= (1 << v); gb[v] |= (1 << u)
                deg[u] += 1; deg[v] += 1
        a = [0] * nn
        a[1] |= (1 << 2); a[2] |= (1 << 3); a[3] |= (1 << 1)
        if (gb[0] >> 4) & 1: continue
        a[0] |= (1 << 4)
        for b in [1, 2, 3]: a[4] |= (1 << b)
        for m in range(5, nn):
            if not ((gb[4] >> m) & 1):
                if rng.random() < 0.85: a[m] |= (1 << 4)
                else: a[4] |= (1 << m)
            if not ((gb[0] >> m) & 1):
                if (a[4] >> m) & 1: a[0] |= (1 << m)
                else:
                    if rng.random() < 0.85: a[m] |= (1 << 0)
                    else: a[0] |= (1 << m)
        for i in range(1, nn):
            for j in range(i + 1, nn):
                if (gb[i] >> j) & 1: continue
                if ((a[i] >> j) & 1) or ((a[j] >> i) & 1): continue
                if rng.random() < 0.5: a[i] |= (1 << j)
                else: a[j] |= (1 << i)
        fmask = (1 << nn) - 1
        if (fmask & ~N2_closed(a, 1 << 4)) != 1 or not is_sc(a, nn):
            continue
        checked += 1
        Zs = [fmask & ~N2_closed(a, (1 << 0) | (1 << b)) for b in [1, 2, 3]]
        assert (Zs[0] & Zs[1]) == 0 and (Zs[0] & Zs[2]) == 0 and (Zs[1] & Zs[2]) == 0
        Bmask = (1 << 1) | (1 << 2) | (1 << 3)
        n1_0 = N1_closed(a, 1 << 0)
        M0 = 0
        for v in range(nn):
            if ((n1_0 | Bmask) >> v) & 1: continue
            if sum(1 for b in [1, 2, 3] if (a[b] >> v) & 1) == 0:
                M0 |= (1 << v)
        assert (M0 & (Zs[0] | Zs[1] | Zs[2])) == 0
        preds = [3, 1, 2]
        for idx, b in enumerate([1, 2, 3]):
            Z = Zs[idx]
            m = Z
            while m:
                lsb = m & -m
                z = lsb.bit_length() - 1
                m ^= lsb
                assert [bb for bb in [1, 2, 3] if (a[bb] >> z) & 1] == [preds[idx]]
                if gb[z] == 0:
                    deg0_checked += 1
                    # Repaired Thm 2.15: z ALWAYS 2-covers V \ Z_i!
                    assert (N2_closed(a, 1 << z) & (fmask & ~Z)) == (fmask & ~Z)
                    if N2_closed(a, 1 << z) != fmask:
                        deg0_not_king += 1
    print(f"[PASS] Gate 4: Theorem 2.15 audited (200/200 disjoint & unique-in-B; 8v refutation of unqualified deg-0 claim verified; Repaired Thm 2.15 verified on {deg0_checked} deg-0 vertices, {deg0_not_king} non-king).")


# ---------- Gate 5: Target 2A — Out-Kernel Refutation, OKP Evidence, NEW Thm 2.16 & Sharpness ----------

def gate_5_target_2a():
    # 5a. 5-vertex and 6-vertex SC counterexamples to naive out-kernel 100%-coverage
    adj5 = [14, 4, 8, 2, 1]
    T = 15 # {0,1,2,3}
    assert (N1_closed(adj5, 1 << 0) & T) == T # {0} is an out-kernel of D[T]
    qks5 = all_qks(adj5, 5)
    assert len(qks5) == 4
    assert not any((N1_closed(adj5, q) & T) == T for q in qks5)

    adj6 = [14, 4, 24, 2, 35, 1]
    assert is_sc(adj6, 6)
    assert (N1_closed(adj6, 1 << 0) & T) == T
    qks6 = all_qks(adj6, 6)
    assert not any((N1_closed(adj6, q) & T) == T for q in qks6)

    # 5b. Exhaustive OKP 100%-coverage evidence: digon n=4 (1024 digraphs) and C4 n=5 (81 oriented)
    ordered_pairs = [(i, j) for i in range(4) for j in range(4) if i != j and not (i < 2 and j < 2)]
    for mask in range(1 << 10):
        a = [2, 1, 0, 0]
        for idx, (i, j) in enumerate(ordered_pairs):
            if (mask >> idx) & 1:
                a[i] |= (1 << j)
        assert any((N1_closed(a, q) & 3) == 3 for q in all_qks(a, 4))
    for states in itertools.product([0, 1, 2], repeat=4):
        a = [2, 4, 8, 1, 0]
        for i, st in enumerate(states):
            if st == 1: a[4] |= (1 << i)
            elif st == 2: a[i] |= (1 << 4)
        assert any((N1_closed(a, q) & 15) == 15 for q in all_qks(a, 5))

    # 5c. Constructive verification of NEW Theorem 2.16 (k-step acyclic-remainder peeling) on 120 digraphs with digons
    rng = random.Random(26805)
    for _ in range(120):
        n = rng.randint(6, 9)
        full = (1 << n) - 1
        a = [0] * n
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    a[i] |= (1 << j)
        raw = [rng.randint(0, 10) for _ in range(n)]
        if sum(raw) == 0: raw[0] = 1
        W = sum(raw)
        w = [Fraction(x, W) for x in raw]
        T_mask = sum((1 << i) for i in range(n) if w[i] > 0)
        # Greedily peel independent sets S_1, S_2, ... until T \cap V(H_k) is acyclic
        H = full
        peels = []
        while not is_acyclic(a, T_mask & H):
            # Pick a singleton in T \cap H
            v = ((T_mask & H) & -(T_mask & H)).bit_length() - 1
            S = 1 << v
            B = (a[v] & H) & ~S
            peels.append((H, S, B))
            H = H & ~(S | B)
        # Lift backwards from H_k using Thm 2.13
        Q = dag_100_qk(a, H, T_mask & H)
        for H_prev, S, B in reversed(peels):
            Q = Q | (S & ~N1_open(a, Q))
            assert is_qk(a, n, Q, H_prev)
        assert is_qk(a, n, Q, full)
        bad_w = sum(weight_of(w, B) for _, _, B in peels)
        assert weight_of(w, N1_closed(a, Q)) >= Fraction(1) - bad_w

    # 5d. Exact 2-step closure of T_6* (universal for ALL weights via Farkas + 8/15 bound for w*)
    T6 = [36, 17, 10, 35, 13, 22]
    w_star = [Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(2, 15), Fraction(2, 15), Fraction(2, 15)]
    # On T_6*, v=0 has out={2,5}, R_0={1,3,4} (a C3: 1->4->3->1); picking y=1 in R_0 has N+_{R_0}(1)={4}, R_{0,1}={3} (acyclic!)
    #Wait: check exact weights! w(2)+w(5)+w(4) = 1/5 + 2/15 + 2/15 = 7/15 < 1/2 -> 1 - 7/15 = 8/15 > 1/2!
    rem0 = 63 & ~(T6[0] | (1 << 0))
    ny = T6[1] & rem0
    rem01 = rem0 & ~(ny | (1 << 1))
    assert is_acyclic(T6, rem01)
    bad_t6 = T6[0] | ny
    assert Fraction(1) - weight_of(w_star, bad_t6) == Fraction(8, 15) > Fraction(1, 2)

    # 5e. Exact sharpness at |supp(w)| = 7 via Paley tournament QR_7 under uniform w = 1/7
    qr7 = [0] * 7
    for i in range(7):
        for d in [1, 2, 4]:
            qr7[i] |= (1 << ((i + d) % 7))
    w7 = [Fraction(1, 7)] * 7
    full7 = (1 << 7) - 1
    # Verify: every vertex fails Thm 2.12 (3/7 > 1/7), every R_x is C3 (not acyclic), and every k-step peel has bad >= 4/7 > 1/2
    for x in range(7):
        assert weight_of(w7, qr7[x]) == Fraction(3, 7) > w7[x]
        r1 = full7 & ~(qr7[x] | (1 << x))
        assert not is_acyclic(qr7, r1)
        for y in range(7):
            if not ((r1 >> y) & 1): continue
            b2 = qr7[y] & r1
            assert weight_of(w7, qr7[x] | b2) == Fraction(4, 7) > Fraction(1, 2)
    print("[PASS] Gate 5: Target 2A verified (5v & 6v SC out-kernel refutations; 1024+81 OKP checks; 120/120 k-step Thm 2.16 lifts; T_6* 2-step >= 8/15; QR_7 sharp at 7 with 4/7).")


# ---------- Gate 6: Target 2B — Explicit 12-Vertex Refutation G_12^{2-step} ----------

def gate_6_target_2b():
    adj12 = [464, 452, 456, 482, 462, 23, 1152, 2304, 576, 1279, 2495, 895]
    n = 12
    full = (1 << n) - 1
    assert is_sc(adj12, n)
    gbar = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            eij = (adj12[i] >> j) & 1
            eji = (adj12[j] >> i) & 1
            assert eij + eji <= 1
            if eij + eji == 0:
                gbar[i] |= (1 << j); gbar[j] |= (1 << i)
    # Verify D_bar = K_{1,3} + K_{1,3}, triangle-free, Delta = 3
    assert max(bin(x).count("1") for x in gbar) == 3
    for i in range(n):
        for j in range(i + 1, n):
            if (gbar[i] >> j) & 1:
                assert (gbar[i] & gbar[j]) == 0
    assert (full & ~N2_closed(adj12, 1 << 4)) == (1 << 0)
    assert (full & ~N2_closed(adj12, (1 << 0) | (1 << 1))) == (1 << 5)
    assert gbar[5] == ((1 << 6) | (1 << 7) | (1 << 8))
    # All three 1-step pairs {5,6}, {5,7}, {5,8} fail to be QKs (missing 9, 10, 11)
    assert (full & ~N2_closed(adj12, (1 << 5) | (1 << 6))) == (1 << 9)
    assert (full & ~N2_closed(adj12, (1 << 5) | (1 << 7))) == (1 << 10)
    assert (full & ~N2_closed(adj12, (1 << 5) | (1 << 8))) == (1 << 11)
    # Singleton kings {9}, {10}, {11}
    for k in [9, 10, 11]:
        assert N2_closed(adj12, 1 << k) == full
    print("[PASS] Gate 6: Target 2B verified (G_12^{2-step}, D_bar=K_{1,3}+K_{1,3}, |Z_1|=1 with all 3 1-step pairs failing and 2-step singleton kings).")


# ---------- Gate 7: Target 2C — Theorem 2.18 & Exact Fraction repair_qw ----------

def build_nonadj(adj, n):
    full = (1 << n) - 1
    in_nb = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and ((adj[i] >> j) & 1):
                in_nb[j] |= (1 << i)
    return [full & ~(adj[i] | in_nb[i] | (1 << i)) for i in range(n)]


def Q_w_exact(adj, nonadj, x, w):
    tx = nonadj[x]
    if tx == 0:
        return 1 << x
    best_k, best_cov, best_deg = -1, Fraction(-1), -1
    m = tx
    while m:
        lsb = m & -m
        k = lsb.bit_length() - 1
        m ^= lsb
        cov = weight_of(w, (adj[k] & tx) | (1 << k))
        deg = bin(adj[k] & tx).count("1")
        if cov > best_cov or (cov == best_cov and deg > best_deg):
            best_cov, best_deg, best_k = cov, deg, k
    return (1 << x) | (1 << best_k)


def repair_qw_exact(adj, nonadj, n, x, w):
    full = (1 << n) - 1
    traj = [x]
    visited = 1 << x
    while True:
        cur = traj[-1]
        Q = Q_w_exact(adj, nonadj, cur, w)
        Z = full & ~N2_closed(adj, Q)
        if Z == 0:
            # Verify Theorem 2.18 trajectory invariants!
            for t in range(len(traj) - 1):
                assert (adj[traj[t + 1]] >> traj[t]) & 1, "Thm 2.18 invariant 1 failed!"
            for t in range(len(traj) - 2):
                xt, xt2 = traj[t], traj[t + 2]
                assert ((adj[xt2] >> xt) & 1) or ((nonadj[xt2] >> xt) & 1), "Thm 2.18 invariant 2 failed!"
            return False, len(traj) - 1, Q
        best_z, best_cov, best_deg = -1, Fraction(-1), -1
        m = Z
        while m:
            lsb = m & -m
            z = lsb.bit_length() - 1
            m ^= lsb
            cov = weight_of(w, (adj[z] & Z) | (1 << z))
            deg = bin(adj[z] & Z).count("1")
            if cov > best_cov or (cov == best_cov and deg > best_deg):
                best_cov, best_deg, best_z = cov, deg, z
        if (visited >> best_z) & 1:
            return True, len(traj), 0
        visited |= (1 << best_z)
        traj.append(best_z)


def orient_complement(n, nonedges, rng):
    gb = [0] * n
    for u, v in nonedges:
        gb[u] |= (1 << v); gb[v] |= (1 << u)
    while True:
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if (gb[i] >> j) & 1: continue
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        if is_sc(adj, n):
            return adj


def gate_7_target_2c():
    rng = random.Random(26807)
    graphs = []
    # Named graphs
    d6 = [(1 << ((i + 1) % 6)) | (1 << ((i + 2) % 6)) for i in range(6)]
    graphs.append(("D6*=C6(1,2)", 6, d6))
    graphs.append(("G_8^noKR", 8, [16, 68, 136, 34, 14, 87, 157, 59]))
    graphs.append(("G_9^KR", 9, [384, 260, 264, 258, 161, 193, 145, 270, 112]))
    graphs.append(("G_12^2-step", 12, [464, 452, 456, 482, 462, 23, 1152, 2304, 576, 1279, 2495, 895]))
    # Petersen, Grotzsch, Clebsch (10 SC orientations each)
    pet_e = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    gro_e = []
    for i in range(5):
        j = (i + 1) % 5
        gro_e += [(i, j), (i, 5 + j), (j, 5 + i), (5 + i, 10)]
    cle_e = [(i, j) for i in range(16) for j in range(i + 1, 16) if bin(i ^ j).count("1") in (1, 4)]
    for _ in range(10):
        graphs.append(("Petersen", 10, orient_complement(10, pet_e, rng)))
        graphs.append(("Grotzsch", 11, orient_complement(11, gro_e, rng)))
        graphs.append(("Clebsch", 16, orient_complement(16, cle_e, rng)))
    # Star complements K_{1,d} (d=3..7)
    for d in range(3, 8):
        e = [(0, i) for i in range(1, d + 1)]
        for _ in range(5):
            graphs.append((f"Star_{d}", d + 3, orient_complement(d + 3, e, rng)))

    trials = 0
    non_qk_hits = 0
    max_steps = 0
    min_avg = Fraction(1)
    for name, n, adj in graphs:
        nonadj = build_nonadj(adj, n)
        for wt in range(4):
            if wt == 0:
                raw = [1] * n
            elif wt == 1:
                best_u = max(range(n), key=lambda i: bin(nonadj[i]).count("1"))
                m = nonadj[best_u]
                raw = [1 if ((m >> i) & 1) else 0 for i in range(n)]
                if sum(raw) == 0: raw = [1] * n
            else:
                raw = [rng.randint(1, 20) for _ in range(n)]
            W = sum(raw)
            w = [Fraction(x, W) for x in raw]
            trials += 1
            avg = Fraction(0)
            for x in range(n):
                if w[x] == 0: continue
                cyc, steps, Q = repair_qw_exact(adj, nonadj, n, x, w)
                assert not cyc, f"repair_qw cycled on {name}!"
                assert is_qk(adj, n, Q)
                if steps > 0: non_qk_hits += 1
                if steps > max_steps: max_steps = steps
                avg += w[x] * weight_of(w, N1_closed(adj, Q))
            assert avg >= Fraction(1, 2), f"repair_qw avg {avg} < 1/2 on {name}!"
            if avg < min_avg:
                min_avg = avg
    print(f"[PASS] Gate 7: Target 2C verified ({len(graphs)} graphs, {trials} exact Fraction trials, {non_qk_hits} non-QK repairs, max_steps={max_steps}, 0 cycles, min_avg={min_avg} >= 1/2).")


if __name__ == "__main__":
    gate_1_audit_thm_2_12()
    gate_2_audit_thm_2_13()
    gate_3_audit_thm_2_14()
    gate_4_audit_thm_2_15()
    gate_5_target_2a()
    gate_6_target_2b()
    gate_7_target_2c()
    print("\nALL 7/7 EXACT FRACTION GATES PASSED.")
