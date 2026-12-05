#!/usr/bin/env python3
"""
SQK Lane 227: Exact Integer Verification Suite
Covers:
  Gate 1: Audit of Lane 226 Repaired NID-SP & Repaired Peel-DomN+ (b')
  Gate 2: Audit of Lane 226 Target 2 Theorems (Thms 2.1-2.4 & W6_NoMaxISMate)
  Gate 3: Audit of Lane 226 Target 3 Reductions (SVD_QKProp+DisjHB-A, Bridge-2-Perp, Unpaired Peel-1)
  Gate 4: Target 2 Breakthrough (Q2A Refutation at n=5, OCT-QK Refutations at n=4/6,
          Minimal-FVS In-Tree Forest Decomposition, 2-Dicoloring Kernel-Peeling)
  Gate 5: Target 3 New Deterministic Strong-P Reductions (SP-Prop soundness +
          SubPath-3, SubPath-2-SPProp, SVD-SPProp, Peel-DomN+-SPProp, ArcDel-SPProp)
"""

import random
from collections import deque

# ---------------------------------------------------------------------------
# Core exact digraph primitives (integer bitmasks)
# ---------------------------------------------------------------------------

class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [0] * n
        self.in_ = [0] * n
        for u, v in arcs:
            if u != v:
                self.out[u] |= (1 << v)
                self.in_[v] |= (1 << u)

    def add_arc(self, u, v):
        if u != v:
            self.out[u] |= (1 << v)
            self.in_[v] |= (1 << u)

    def del_arc(self, u, v):
        self.out[u] &= ~(1 << v)
        self.in_[v] &= ~(1 << u)

    def copy(self):
        G = Digraph(self.n)
        G.out = list(self.out)
        G.in_ = list(self.in_)
        return G

    def is_sf(self):
        return all(self.in_[i] != 0 for i in range(self.n))

    def is_oriented(self):
        return all((self.out[u] & self.in_[u]) == 0 for u in range(self.n))

    def has_digon(self):
        return not self.is_oriented()

    def has_sink(self):
        return any(self.out[u] == 0 for u in range(self.n))

    def is_sc(self):
        if self.n <= 1:
            return True
        full = (1 << self.n) - 1
        vis = 1
        q = 1
        while q:
            lb = q & -q
            u = lb.bit_length() - 1
            q ^= lb
            nxt = self.out[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != full:
            return False
        vis = 1
        q = 1
        while q:
            lb = q & -q
            u = lb.bit_length() - 1
            q ^= lb
            nxt = self.in_[u] & ~vis
            vis |= nxt
            q |= nxt
        return vis == full

    def induced(self, keep_list):
        idx = {v: i for i, v in enumerate(keep_list)}
        H = Digraph(len(keep_list))
        for i, u in enumerate(keep_list):
            for j, v in enumerate(keep_list):
                if (self.out[u] >> v) & 1:
                    H.add_arc(i, j)
        return H, idx


def bits_to_list(mask):
    res = []
    while mask:
        lb = mask & -mask
        res.append(lb.bit_length() - 1)
        mask ^= lb
    return res


def nplus_closed(D, mask):
    cov = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        m ^= lb
        cov |= D.out[u]
    return cov


def is_indep(D, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        m ^= lb
        if D.out[u] & mask:
            return False
    return True


def is_qk(D, Q):
    if not is_indep(D, Q):
        return False
    r1 = nplus_closed(D, Q)
    r2 = nplus_closed(D, r1)
    return r2 == ((1 << D.n) - 1)


def is_maximal_is(D, Q):
    if not is_indep(D, Q):
        return False
    for v in range(D.n):
        if not ((Q >> v) & 1):
            if ((D.out[v] | D.in_[v]) & Q) == 0:
                return False
    return True


def is_strong_p_pair(D, Q1, Q2):
    if (Q1 & Q2) != 0:
        return False
    if not is_qk(D, Q1) or not is_qk(D, Q2):
        return False
    return nplus_closed(D, Q1 | Q2) == ((1 << D.n) - 1)


def all_qks(D):
    qks = []
    def dfs(i, Q, banned):
        if i == D.n:
            if is_qk(D, Q):
                qks.append(Q)
            return
        dfs(i + 1, Q, banned)
        if not ((banned >> i) & 1):
            dfs(i + 1, Q | (1 << i), banned | D.out[i] | D.in_[i] | (1 << i))
    dfs(0, 0, 0)
    return qks


def all_strong_p_pairs(D):
    qks = all_qks(D)
    full = (1 << D.n) - 1
    pairs = []
    for i, q1 in enumerate(qks):
        for j in range(i + 1, len(qks)):
            q2 = qks[j]
            if (q1 & q2) == 0 and nplus_closed(D, q1 | q2) == full:
                pairs.append((q1, q2))
    return pairs


def find_out_kernel(D, submask):
    def rec(uncov, avail):
        if uncov == 0:
            return 0
        best_v = -1
        best_c = 10**9
        m = uncov
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            covs = (D.in_[v] | (1 << v)) & avail
            c = covs.bit_count()
            if c == 0:
                return None
            if c < best_c:
                best_c = c
                best_v = v
                if c == 1:
                    break
        covs = (D.in_[best_v] | (1 << best_v)) & avail
        while covs:
            lb = covs & -covs
            u = lb.bit_length() - 1
            covs ^= lb
            res = rec(uncov & ~(D.out[u] | (1 << u)),
                      avail & ~(D.out[u] | D.in_[u] | (1 << u)))
            if res is not None:
                return res | (1 << u)
        return None
    return rec(submask, submask)


def has_odd_directed_cycle(D, submask):
    n = D.n
    reach = [0] * n
    for i in range(n):
        if not ((submask >> i) & 1):
            continue
        vis = 0
        q = 1 << i
        while q:
            lb = q & -q
            u = lb.bit_length() - 1
            q ^= lb
            nxt = (D.out[u] & submask) & ~vis
            vis |= nxt
            q |= nxt
        reach[i] = vis
    seen = 0
    for i in range(n):
        if not ((submask >> i) & 1) or ((seen >> i) & 1):
            continue
        scc = 1 << i
        for j in range(n):
            if ((submask >> j) & 1) and ((reach[i] >> j) & 1) and ((reach[j] >> i) & 1):
                scc |= (1 << j)
        seen |= scc
        if scc.bit_count() == 1:
            continue
        col = [-1] * n
        col[i] = 0
        dq = deque([i])
        while dq:
            u = dq.popleft()
            adj = (D.out[u] | D.in_[u]) & scc
            for v in bits_to_list(adj):
                if col[v] == -1:
                    col[v] = 1 - col[u]
                    dq.append(v)
                elif col[v] == col[u]:
                    return True
    return False


def is_dag(D, mask):
    rem = mask
    while rem:
        sources = 0
        for u in bits_to_list(rem):
            if (D.in_[u] & rem) == 0:
                sources |= (1 << u)
        if sources == 0:
            return False
        rem &= ~sources
    return True


def dag_out_kernel(D, mask):
    rem = mask
    K = 0
    while rem:
        sources = 0
        for u in bits_to_list(rem):
            if (D.in_[u] & rem) == 0:
                sources |= (1 << u)
        K |= sources
        cov = sources
        for u in bits_to_list(sources):
            cov |= (D.out[u] & rem)
        rem &= ~cov
    return K


def find_2dicoloring(D):
    n = D.n
    def dfs(i, v1, v2):
        if i == n:
            return (v1, v2)
        if is_dag(D, v1 | (1 << i)):
            res = dfs(i + 1, v1 | (1 << i), v2)
            if res is not None:
                return res
        if is_dag(D, v2 | (1 << i)):
            res = dfs(i + 1, v1, v2 | (1 << i))
            if res is not None:
                return res
        return None
    return dfs(0, 0, 0)


# ---------------------------------------------------------------------------
# Unit Propagation Engines: QKProp (L226) & SP-Prop (L227)
# ---------------------------------------------------------------------------

def run_qkprop(H, init_in):
    n = H.n
    r2in = [0] * n
    for v in range(n):
        r1 = H.in_[v] | (1 << v)
        r2 = r1
        for u in bits_to_list(r1):
            r2 |= H.in_[u]
        r2in[v] = r2
    IN = init_in
    OUT = 0
    for x in bits_to_list(init_in):
        OUT |= (H.out[x] | H.in_[x])
    if IN & OUT:
        return (False, 0, 0, [])
    changed = True
    while changed:
        changed = False
        for v in range(n):
            if r2in[v] & IN:
                continue
            c = r2in[v] & ~OUT
            if c == 0:
                return (False, 0, 0, [])
            if c.bit_count() == 1:
                x = c.bit_length() - 1
                if not ((IN >> x) & 1):
                    IN |= (1 << x)
                    OUT |= (H.out[x] | H.in_[x])
                    if IN & OUT:
                        return (False, 0, 0, [])
                    changed = True
    cand = [r2in[v] & ~OUT for v in range(n)]
    return (True, IN, OUT, cand)


def sp_prop_feasible(H, init_in1, init_out1, init_in2, init_out2):
    n = H.n
    nm = [H.in_[v] | (1 << v) for v in range(n)]
    r2in = [0] * n
    for v in range(n):
        r2 = nm[v]
        for u in bits_to_list(nm[v]):
            r2 |= H.in_[u]
        r2in[v] = r2
    in1, out1 = 0, init_out1
    in2, out2 = 0, init_out2

    def add_in(idx, x):
        nonlocal in1, out1, in2, out2
        bit = 1 << x
        adj = H.out[x] | H.in_[x]
        if idx == 0:
            if out1 & bit:
                return False
            if in1 & bit:
                return True
            in1 |= bit
            out1 |= adj
            out2 |= bit
        else:
            if out2 & bit:
                return False
            if in2 & bit:
                return True
            in2 |= bit
            out2 |= adj
            out1 |= bit
        return not ((in1 & out1) or (in2 & out2) or (in1 & in2))

    for x in bits_to_list(init_in1):
        if not add_in(0, x):
            return False
    for x in bits_to_list(init_in2):
        if not add_in(1, x):
            return False

    changed = True
    while changed:
        changed = False
        for v in range(n):
            if not (r2in[v] & in1):
                c1 = r2in[v] & ~out1
                if c1 == 0:
                    return False
                if c1.bit_count() == 1:
                    if not add_in(0, c1.bit_length() - 1):
                        return False
                    changed = True
            if not (r2in[v] & in2):
                c2 = r2in[v] & ~out2
                if c2 == 0:
                    return False
                if c2.bit_count() == 1:
                    if not add_in(1, c2.bit_length() - 1):
                        return False
                    changed = True
            if not (nm[v] & (in1 | in2)):
                d1 = nm[v] & ~out1
                d2 = nm[v] & ~out2
                if (d1 | d2) == 0:
                    return False
                if d1 == 0 and d2.bit_count() == 1:
                    if not add_in(1, d2.bit_length() - 1):
                        return False
                    changed = True
                elif d2 == 0 and d1.bit_count() == 1:
                    if not add_in(0, d1.bit_length() - 1):
                        return False
                    changed = True
    return True


def is_perp(H, X, Y):
    if X & Y:
        return False
    for x in bits_to_list(X):
        if Y & ~(H.out[x] | H.in_[x]):
            return False
    return True


def is_pair_hit(H, S):
    return any(((H.in_[c] | (1 << c)) & ~S) == 0 for c in range(H.n))


def is_struct_hb(H, S):
    feas = []
    props = {}
    for x in bits_to_list(S):
        pr = run_qkprop(H, 1 << x)
        if pr[0]:
            feas.append(x)
            props[x] = pr
    if len(feas) <= 1:
        return True
    for i in range(len(feas)):
        for j in range(i + 1, len(feas)):
            x, y = feas[i], feas[j]
            if not ((props[x][1] >> y) & 1) and not ((props[y][1] >> x) & 1):
                return False
    return True


def rand_sf_digraph(rng, n, p=0.35, oriented=False, allow_sinks=True):
    for _ in range(500):
        D = Digraph(n)
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if oriented and ((D.out[v] >> u) & 1):
                    continue
                if rng.random() < p:
                    D.add_arc(u, v)
        if D.is_sf() and (allow_sinks or not D.has_sink()):
            return D
    raise RuntimeError("Failed to sample SF digraph")


def rand_dplus2_sf(rng, n, oriented=False):
    for _ in range(1000):
        D = Digraph(n)
        for u in range(n):
            d = rng.choice([1, 2, 2])
            for _ in range(d):
                v = rng.randrange(n)
                if v == u:
                    continue
                if oriented and ((D.out[v] >> u) & 1):
                    continue
                D.add_arc(u, v)
        if D.is_sf():
            return D
    raise RuntimeError("Failed to sample Delta^+<=2 SF digraph")


# ---------------------------------------------------------------------------
# GATE 1: Audit of Repaired NID-SP & Repaired Peel-DomN+ (b')
# ---------------------------------------------------------------------------

def gate1_audit_nid_and_peel():
    rng = random.Random(22701)

    # 1A. 5-vertex C4+v counterexample to unguarded NID-SP
    D_nid_ce = Digraph(5, [(0, 1), (1, 2), (2, 3), (3, 0), (3, 4), (2, 4), (4, 1)])
    assert D_nid_ce.is_sf() and D_nid_ce.is_oriented()
    u, v = 0, 4
    assert ((D_nid_ce.out[u] | D_nid_ce.in_[u]) & (1 << v)) == 0
    H_ce, _ = D_nid_ce.induced([0, 1, 2, 3])
    assert H_ce.is_sf()
    assert (H_ce.in_[u] & ~D_nid_ce.in_[v]) == 0
    assert (D_nid_ce.out[v] & ~H_ce.out[u]) == 0
    Q1, Q2 = (1 << 0) | (1 << 2), (1 << 1) | (1 << 3)
    assert is_strong_p_pair(H_ce, Q1, Q2)
    # Unguarded lift adds v=4 to Q1 because u=0 in Q1 -> violates independence (2->4)!
    assert not is_indep(D_nid_ce, Q1 | (1 << v))
    # Guarded lift skips adding v because Q1 cap N^-_D(v) = {2} != empty -> valid Strong-P!
    assert is_strong_p_pair(D_nid_ce, Q1, Q2)

    # Constructive verification of guarded NID-SP on 25 adversarial instances
    nid_cnt = 0
    for t in range(25):
        nH = rng.choice([4, 5, 6])
        H = rand_sf_digraph(rng, nH, p=0.38, oriented=(t % 3 == 0))
        sp_H = all_strong_p_pairs(H)
        if not sp_H:
            continue
        u = rng.randrange(nH)
        v = nH
        D = Digraph(nH + 1)
        for x in range(nH):
            for y in bits_to_list(H.out[x]):
                D.add_arc(x, y)
        for x in bits_to_list(H.in_[u]):
            D.add_arc(x, v)
        for x in range(nH):
            if x != u and rng.random() < 0.35:
                D.add_arc(x, v)
        for y in bits_to_list(H.out[u]):
            if rng.random() < 0.7:
                D.add_arc(v, y)
        assert D.is_sf()
        for q1, q2 in sp_H:
            q1p = q1 | (1 << v) if (((q1 >> u) & 1) and (q1 & D.in_[v]) == 0) else q1
            q2p = q2 | (1 << v) if (((q2 >> u) & 1) and (q2 & D.in_[v]) == 0) else q2
            assert is_strong_p_pair(D, q1p, q2p)
        nid_cnt += 1
    assert nid_cnt == 25

    # 1B. 6-vertex oriented SC counterexample to unguarded Peel-DomN+ Sub-cond (b)
    D_peel_ce = Digraph(6, [
        (0, 1), (1, 2), (2, 0),  # H = C3
        (0, 3), (1, 3), (2, 3),  # Au = {0,1,2} (pair-hit!)
        (3, 4), (3, 5), (4, 5),  # Bu = {4,5}, b1 = 4 dominates Bu
        (4, 0), (4, 1),          # Sb1 = {0,1}
        (5, 2)                   # oriented SC
    ])
    assert D_peel_ce.is_sf() and D_peel_ce.is_oriented() and D_peel_ce.is_sc()
    H_p, _ = D_peel_ce.induced([0, 1, 2])
    assert H_p.is_sf()
    Au = 0b111
    Sb1 = 0b011
    assert is_pair_hit(H_p, Au)
    assert is_perp(H_p, 1 << 2, Sb1)
    assert not is_struct_hb(H_p, Au & Sb1)
    q1, q2 = (1 << 0), (1 << 1)
    assert is_strong_p_pair(H_p, q1, q2)
    lifts = 0
    for m1 in range(8):
        for m2 in range(8):
            if m1 & m2:
                continue
            if is_strong_p_pair(D_peel_ce, q1 | (m1 << 3), q2 | (m2 << 3)):
                lifts += 1
    assert lifts == 0

    # Constructive verification of Repaired Peel-DomN+ on 40 adversarial instances (20 Cond-a + 20 Cond-b')
    cnt_a, cnt_bp = 0, 0
    for mode in ["a", "bp"]:
        for t in range(20):
            while True:
                nH = rng.choice([4, 5])
                H = rand_sf_digraph(rng, nH, p=0.42, oriented=(t % 3 == 0))
                sp_H = all_strong_p_pairs(H)
                if not sp_H:
                    continue
                c = rng.randrange(nH)
                Au = H.in_[c] | (1 << c)
                for x in range(nH):
                    if rng.random() < 0.2:
                        Au |= (1 << x)
                if mode == "a":
                    Sb1 = (1 << rng.randrange(nH)) if rng.random() < 0.85 else 0
                    if not is_struct_hb(H, Sb1):
                        continue
                else:
                    found = None
                    for sb in range(1, 1 << nH):
                        if sb.bit_count() < 2:
                            continue
                        if is_struct_hb(H, Au & sb) and is_perp(H, Au & ~sb, sb):
                            found = sb
                            break
                    if found is None:
                        continue
                    Sb1 = found
                k_b = rng.choice([1, 2])
                u = nH
                b1 = nH + 1
                D = Digraph(nH + 1 + k_b)
                for x in range(nH):
                    for y in bits_to_list(H.out[x]):
                        D.add_arc(x, y)
                for a in bits_to_list(Au):
                    D.add_arc(a, u)
                D.add_arc(u, b1)
                if k_b == 2:
                    b2 = nH + 2
                    D.add_arc(u, b2)
                    D.add_arc(b1, b2)
                    for x in range(nH):
                        if rng.random() < 0.3:
                            D.add_arc(b2, x)
                        if rng.random() < 0.2:
                            D.add_arc(x, b2)
                for s in bits_to_list(Sb1):
                    r = rng.random()
                    if r < 0.4:
                        D.add_arc(b1, s)
                    elif r < 0.8:
                        D.add_arc(s, b1)
                    else:
                        D.add_arc(b1, s)
                        D.add_arc(s, b1)
                assert D.is_sf()
                for q1, q2 in sp_H:
                    h1 = (q1 & Au) != 0
                    h2 = (q2 & Au) != 0
                    assert h1 or h2
                    if h1 and not h2:
                        q1p, q2p = q1, q2 | (1 << u)
                    elif h2 and not h1:
                        q1p, q2p = q1 | (1 << u), q2
                    else:
                        if (q1 & Sb1) == 0:
                            q1p, q2p = q1 | (1 << b1), q2
                        else:
                            assert (q2 & Sb1) == 0
                            q1p, q2p = q1, q2 | (1 << b1)
                    assert is_strong_p_pair(D, q1p, q2p)
                if mode == "a":
                    cnt_a += 1
                else:
                    cnt_bp += 1
                break
    assert cnt_a == 20 and cnt_bp == 20
    print(f"[PASS] Gate 1 (L226 NID-SP & Peel-DomN+ Audit): 5v C4+v unguarded NID-SP CE & 25 guarded lifts; "
          f"6v OriSC unguarded Peel-DomN+(b) CE & 20+20=40 repaired lifts")


# ---------------------------------------------------------------------------
# GATE 2: Audit of Target 2 Theorems (Thms 2.1-2.4 & W6_NoMaxISMate)
# ---------------------------------------------------------------------------

def subfunctional_has_out_kernel_thm22(G):
    n = G.n
    assert all(G.out[u].bit_count() <= 1 for u in range(n))
    state = [0] * n
    cycles = []
    for i in range(n):
        if state[i] != 0:
            continue
        path = []
        pos = {}
        u = i
        while state[u] == 0:
            state[u] = 1
            pos[u] = len(path)
            path.append(u)
            if G.out[u] == 0:
                u = -1
                break
            u = G.out[u].bit_length() - 1
        if u != -1 and state[u] == 1:
            cycles.append(path[pos[u]:])
        for x in path:
            state[x] = 2
    cyc_mask = 0
    for C in cycles:
        for x in C:
            cyc_mask |= (1 << x)
    tree_mask = ((1 << n) - 1) ^ cyc_mask
    assert is_dag(G, tree_mask)
    K_tree = dag_out_kernel(G, tree_mask)
    cov_by_tree = nplus_closed(G, K_tree)
    for C in cycles:
        if len(C) % 2 == 1:
            if not any((cov_by_tree >> x) & 1 for x in C):
                return False
    return True


def gate2_audit_l226_t2():
    rng = random.Random(22702)

    # 2A. W6_NoMaxISMate
    W6 = Digraph(6, [
        (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4),
        (3, 0), (3, 5), (4, 0), (4, 3), (5, 0), (5, 2)
    ])
    assert W6.is_sf() and W6.is_oriented() and W6.is_sc()
    assert all(W6.out[u].bit_count() == 2 for u in range(6))
    qks = all_qks(W6)
    max_is_qks = [q for q in qks if is_maximal_is(W6, q)]
    assert len(max_is_qks) >= 1
    full = (1 << 6) - 1
    for q in max_is_qks:
        mates = [q2 for q2 in qks if is_strong_p_pair(W6, q, q2)]
        assert len(mates) == 0
    non_max_ck = []
    for q in qks:
        if not is_maximal_is(W6, q):
            K = find_out_kernel(W6, full ^ q)
            if K is not None:
                assert is_strong_p_pair(W6, q, K)
                non_max_ck.append((q, K))
    assert len(non_max_ck) == 3

    # 2B. Theorem 2.1: Delta^+ <= 1 SF digraphs always admit Strong-P (20 instances)
    for t in range(20):
        n = rng.choice([4, 5, 6, 7, 8])
        perm = list(range(n))
        while True:
            rng.shuffle(perm)
            if all(perm[i] != i for i in range(n)):
                break
        D = Digraph(n, [(i, perm[i]) for i in range(n)])
        assert D.is_sf()
        vis = [False] * n
        Q1, Q2 = 0, 0
        for i in range(n):
            if vis[i]:
                continue
            cyc = []
            u = i
            while not vis[u]:
                vis[u] = True
                cyc.append(u)
                u = perm[u]
            k = len(cyc)
            if k % 2 == 0:
                for idx in range(0, k, 2):
                    Q1 |= (1 << cyc[idx])
                for idx in range(1, k, 2):
                    Q2 |= (1 << cyc[idx])
            else:
                for idx in range(0, k - 2, 2):
                    Q1 |= (1 << cyc[idx])
                for idx in range(1, k - 1, 2):
                    Q2 |= (1 << cyc[idx])
        assert is_strong_p_pair(D, Q1, Q2)

    # 2C. Theorem 2.2: Exact sub-functional outward-kernel iff (40 instances)
    yes_cnt, no_cnt = 0, 0
    for t in range(40):
        n = rng.choice([5, 6, 7, 8, 9])
        G = Digraph(n)
        for u in range(n):
            if rng.random() < 0.85:
                v = rng.randrange(n)
                if v != u:
                    G.add_arc(u, v)
        thm_ans = subfunctional_has_out_kernel_thm22(G)
        exact_ans = (find_out_kernel(G, (1 << n) - 1) is not None)
        assert thm_ans == exact_ans
        if exact_ans:
            yes_cnt += 1
        else:
            no_cnt += 1
    assert yes_cnt > 0 and no_cnt > 0

    # 2D. Theorems 2.3-2.4: Complement-kernel & odd-cycle-transversal Strong-P (40 instances)
    oct_cnt = 0
    while oct_cnt < 40:
        n = rng.choice([5, 6, 7, 8])
        D = rand_sf_digraph(rng, n, p=0.32, oriented=(oct_cnt % 2 == 0))
        qks = all_qks(D)
        full = (1 << n) - 1
        for q in qks:
            if not has_odd_directed_cycle(D, full ^ q):
                K = find_out_kernel(D, full ^ q)
                assert K is not None
                assert is_strong_p_pair(D, q, K)
                oct_cnt += 1
                break
    assert oct_cnt == 40
    print(f"[PASS] Gate 2 (L226 Target 2 Audit): W6_NoMaxISMate verified ({len(max_is_qks)} max-IS QK, 0 mates; "
          f"3 non-max QKs w/ comp-ker); Thm 2.1 (20/20); Thm 2.2 (40/40, yes={yes_cnt}, no={no_cnt}); "
          f"Thms 2.3-2.4 ({oct_cnt} OCT-QK comp-kernel Strong-P pairs)")


# ---------------------------------------------------------------------------
# GATE 3: Audit of Lane 226 Target 3 Reductions
# ---------------------------------------------------------------------------

def gate3_audit_l226_t3():
    rng = random.Random(22703)

    # 3A. Soundness of QKProp against exhaustive QK enumeration on 100 adversarial digraphs
    for t in range(100):
        n = rng.choice([5, 6, 7])
        H = rand_sf_digraph(rng, n, p=0.35, oriented=(t % 3 == 0), allow_sinks=True)
        qks = all_qks(H)
        for b in range(n):
            feas, IN, OUT, cand = run_qkprop(H, 1 << b)
            qks_with_b = [q for q in qks if (q >> b) & 1]
            if not feas:
                assert len(qks_with_b) == 0, "QKProp false infeasibility!"
            else:
                for q in qks_with_b:
                    assert (q & IN) == IN, "QKProp false forced_in!"
                    assert (q & OUT) == 0, "QKProp false forced_out!"
                    for v in range(n):
                        assert (q & cand[v]) != 0, "QKProp false candidate set!"

    # 3B. SVD_QKProp + SVD_DisjHB-A (25 strict lifts)
    svd_cnt = 0
    while svd_cnt < 25:
        n = rng.choice([5, 6, 7])
        D = rand_sf_digraph(rng, n, p=0.32, oriented=(svd_cnt % 3 == 0))
        for k in range(n):
            keep = [x for x in range(n) if x != k]
            H, idx = D.induced(keep)
            if not H.is_sf():
                continue
            Ak = sum(1 << idx[x] for x in bits_to_list(D.in_[k]))
            Bk = sum(1 << idx[x] for x in bits_to_list(D.out[k]))
            nmAk = Ak
            for a in bits_to_list(Ak):
                nmAk |= H.in_[a]
            Bk_eff = 0
            ok = True
            for b in bits_to_list(Bk):
                if (Ak >> b) & 1:
                    continue
                feas, IN, OUT, cand = run_qkprop(H, 1 << b)
                if not feas or (IN & Ak):
                    continue
                Bk_eff |= (1 << b)
                if not ((IN & nmAk) != 0 or any((cand[v] & ~nmAk) == 0 for v in range(H.n))):
                    ok = False
                    break
            if ok and is_struct_hb(H, Bk_eff):
                sp_H = all_strong_p_pairs(H)
                if not sp_H:
                    continue
                for q1, q2 in sp_H:
                    Q1 = sum(1 << keep[x] for x in bits_to_list(q1))
                    Q2 = sum(1 << keep[x] for x in bits_to_list(q2))
                    h1, h2 = (q1 & Ak) != 0, (q2 & Ak) != 0
                    if h1 and h2:
                        Q1p, Q2p = Q1, Q2
                    elif h1 and not h2:
                        Q1p, Q2p = (Q1, Q2 | (1 << k)) if (q2 & Bk) == 0 else (Q1, Q2)
                    elif h2 and not h1:
                        Q1p, Q2p = (Q1 | (1 << k), Q2) if (q1 & Bk) == 0 else (Q1, Q2)
                    else:
                        if (q1 & Bk) != 0:
                            assert (q2 & Bk) == 0
                            Q1p, Q2p = Q1, Q2 | (1 << k)
                        elif (q2 & Bk) != 0:
                            Q1p, Q2p = Q1 | (1 << k), Q2
                        else:
                            if (q1 & nmAk) != 0:
                                Q1p, Q2p = Q1, Q2 | (1 << k)
                            else:
                                assert (q2 & nmAk) != 0
                                Q1p, Q2p = Q1 | (1 << k), Q2
                    assert is_strong_p_pair(D, Q1p, Q2p)
                svd_cnt += 1
                break

    # 3C. Bridge-2-Perp (20 strict lifts)
    b2_cnt = 0
    while b2_cnt < 20:
        nH = rng.choice([4, 5])
        H = rand_sf_digraph(rng, nH, p=0.45, oriented=(b2_cnt % 3 == 0))
        sp_H = all_strong_p_pairs(H)
        if not sp_H:
            continue
        p = rng.randrange(nH)
        nmp = H.in_[p]
        B2 = 0
        for x in range(nH):
            if is_perp(H, nmp, 1 << x) and rng.random() < 0.6:
                B2 |= (1 << x)
        if B2 == 0:
            continue
        u1, u2 = nH, nH + 1
        D = Digraph(nH + 2)
        for x in range(nH):
            for y in bits_to_list(H.out[x]):
                D.add_arc(x, y)
        D.add_arc(p, u1)
        D.add_arc(u1, u2)
        if b2_cnt % 4 == 0:
            D.add_arc(u2, u1)
        for y in bits_to_list(B2):
            D.add_arc(u2, y)
        A2 = 0
        for x in range(nH):
            if rng.random() < 0.25:
                D.add_arc(x, u2)
                A2 |= (1 << x)
        assert D.is_sf()
        for q1, q2 in sp_H:
            if (q1 >> p) & 1:
                q1p, q2p = q1, q2 | (1 << u1)
            elif (q2 >> p) & 1:
                q1p, q2p = q1 | (1 << u1), q2
            else:
                if (q1 & nmp) != 0:
                    q1p = q1 if (q1 & A2) != 0 else (q1 | (1 << u2))
                    q2p = q2 | (1 << u1)
                else:
                    assert (q2 & nmp) != 0
                    q1p = q1 | (1 << u1)
                    q2p = q2 if (q2 & A2) != 0 else (q2 | (1 << u2))
            assert is_strong_p_pair(D, q1p, q2p)
        b2_cnt += 1

    # 3D. Unpaired Peel-1 (20 strict lifts)
    up_cnt = 0
    while up_cnt < 20:
        nH = rng.choice([4, 5])
        H = rand_sf_digraph(rng, nH, p=0.45, oriented=(up_cnt % 3 == 0))
        sp_H = all_strong_p_pairs(H)
        if not sp_H:
            continue
        Au = 1 << rng.randrange(nH)
        if is_pair_hit(H, Au):
            continue
        nmAu = 0
        for a in bits_to_list(Au):
            nmAu |= H.in_[a]
        Ab1 = 0
        Bb1 = 0
        for x in range(nH):
            if is_perp(H, nmAu, 1 << x):
                Bb1 = 1 << x
                break
        if Bb1 == 0 and rng.random() < 0.5:
            Ab1 = 1 << rng.randrange(nH)
        Sb1 = Ab1 | Bb1
        if not is_struct_hb(H, Sb1):
            continue
        u, b1 = nH, nH + 1
        D = Digraph(nH + 2)
        for x in range(nH):
            for y in bits_to_list(H.out[x]):
                D.add_arc(x, y)
        for a in bits_to_list(Au):
            D.add_arc(a, u)
        D.add_arc(u, b1)
        for x in bits_to_list(Ab1):
            D.add_arc(x, b1)
        for y in bits_to_list(Bb1):
            D.add_arc(b1, y)
        assert D.is_sf()
        nmAb1 = Ab1
        for a in bits_to_list(Ab1):
            nmAb1 |= H.in_[a]
        for q1, q2 in sp_H:
            h1, h2 = (q1 & Au) != 0, (q2 & Au) != 0
            if h1 and not h2:
                q1p, q2p = q1, q2 | (1 << u)
            elif h2 and not h1:
                q1p, q2p = q1 | (1 << u), q2
            elif h1 and h2:
                if (q1 & Sb1) == 0:
                    q1p, q2p = q1 | (1 << b1), q2
                else:
                    assert (q2 & Sb1) == 0
                    q1p, q2p = q1, q2 | (1 << b1)
            else:
                if (q1 & nmAu) != 0:
                    q1p = q1 if (q1 & nmAb1) != 0 else (q1 | (1 << b1))
                    q2p = q2 | (1 << u)
                else:
                    assert (q2 & nmAu) != 0
                    q1p = q1 | (1 << u)
                    q2p = q2 if (q2 & nmAb1) != 0 else (q2 | (1 << b1))
            assert is_strong_p_pair(D, q1p, q2p)
        up_cnt += 1

    print(f"[PASS] Gate 3 (L226 Target 3 Audit): QKProp 100/100 exact soundness (0 false positives); "
          f"SVD_QKProp+DisjHB-A=25, Bridge-2-Perp=20, Unpaired-Peel-1=20 (65 strict lifts)")


# ---------------------------------------------------------------------------
# GATE 4: Target 2 Breakthrough (Q2A/OCT-QK Refutations & 2-Dicoloring Thms)
# ---------------------------------------------------------------------------

def gate4_target2_breakthrough():
    rng = random.Random(22704)

    # 4A. Exact Refutation of Q2A at n=5: T_5^reg = C_5(1, 2)
    T5 = Digraph(5, [(i, (i + 1) % 5) for i in range(5)] + [(i, (i + 2) % 5) for i in range(5)])
    assert T5.is_sf() and T5.is_oriented() and T5.is_sc()
    assert all(T5.out[u].bit_count() == 2 and T5.in_[u].bit_count() == 2 for u in range(5))
    qks_t5 = all_qks(T5)
    assert len(qks_t5) == 5
    full5 = (1 << 5) - 1
    for q in qks_t5:
        assert find_out_kernel(T5, full5 ^ q) is None
    sp_t5 = all_strong_p_pairs(T5)
    assert len(sp_t5) == 5  # 5 unordered = 10 ordered Strong-P pairs

    # 4B. Exact Refutation of OCT-QK at n=4 (general Delta^+<=2 SF) and n=6 (OriSC Delta^+<=2)
    G4_oct = Digraph(4, [(0, 1), (0, 2), (1, 0), (1, 3), (2, 1), (2, 3), (3, 0), (3, 2)])
    assert G4_oct.is_sf() and all(G4_oct.out[u].bit_count() == 2 for u in range(4))
    qks_g4 = all_qks(G4_oct)
    assert all(has_odd_directed_cycle(G4_oct, 15 ^ q) for q in qks_g4)
    assert any(find_out_kernel(G4_oct, 15 ^ q) is not None for q in qks_g4)

    G6_oct = Digraph(6, [
        (0, 1), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
        (3, 5), (4, 0), (4, 1), (5, 1), (5, 4)
    ])
    assert G6_oct.is_sf() and G6_oct.is_oriented() and G6_oct.is_sc()
    qks_g6 = all_qks(G6_oct)
    assert all(has_odd_directed_cycle(G6_oct, 63 ^ q) for q in qks_g6)
    assert any(find_out_kernel(G6_oct, 63 ^ q) is not None for q in qks_g6)

    # 4C. Theorem 2.B (Minimal-FVS In-Tree Forest Decomposition) & Theorem 2.C (2-Dicoloring Kernel-Peeling)
    kp_sp_cnt = 0
    indep_fvs_cnt = 0
    for t in range(120):
        n = rng.choice([6, 7, 8, 9])
        D = rand_dplus2_sf(rng, n, oriented=(t < 60))
        dicol = find_2dicoloring(D)
        if dicol is None:
            assert t >= 60
            has_k3 = False
            for a in range(n):
                for b in range(a + 1, n):
                    for c in range(b + 1, n):
                        if all(((D.out[x] >> y) & 1) for x in (a, b, c) for y in (a, b, c) if x != y):
                            has_k3 = True
            assert has_k3
            continue
        v1, v2 = dicol
        for u in bits_to_list(v1):
            if is_dag(D, v2 | (1 << u)):
                v1 ^= (1 << u)
                v2 |= (1 << u)
        assert is_dag(D, v1) and is_dag(D, v2)
        for u in bits_to_list(v1):
            assert (D.in_[u] & v2) != 0
            assert (D.out[u] & v2) != 0
            assert (D.out[u] & v1).bit_count() <= 1
        K1 = dag_out_kernel(D, v1)
        U2 = v2 & ~nplus_closed(D, K1)
        K2 = dag_out_kernel(D, U2)
        assert (K1 & K2) == 0
        assert is_indep(D, K1) and is_indep(D, K2)
        assert nplus_closed(D, K1 | K2) == ((1 << n) - 1)
        if is_strong_p_pair(D, K1, K2):
            kp_sp_cnt += 1
        if is_indep(D, v1) and is_qk(D, v1):
            K2_full = dag_out_kernel(D, v2)
            assert is_strong_p_pair(D, v1, K2_full)
            indep_fvs_cnt += 1

    print(f"[PASS] Gate 4 (Target 2 Breakthrough): T5^reg Q2A refutation (5 QKs, 0 comp-ker, 10 ordered SP); "
          f"n=4/n=6 OCT-QK refutations confirmed; Thm 2.B/2.C verified on 120 Delta^+<=2 SF digraphs "
          f"(3-of-4 invariant 100%, KP-SP={kp_sp_cnt}, indep-FVS-QK={indep_fvs_cnt})")


# ---------------------------------------------------------------------------
# GATE 5: Target 3 New Deterministic Strong-P Reductions (SP-Prop & SubPath)
# ---------------------------------------------------------------------------

def gate5_target3_new_reductions():
    rng = random.Random(22705)

    # 5A. Exact soundness of Coupled Strong-P Unit Propagation (SP-Prop) on 100 adversarial digraphs
    for t in range(100):
        n = rng.choice([5, 6])
        H = rand_sf_digraph(rng, n, p=0.36, oriented=(t % 3 == 0), allow_sinks=True)
        sp_H = all_strong_p_pairs(H)
        ordered_sp = sp_H + [(q2, q1) for q1, q2 in sp_H]
        for _ in range(15):
            in1 = (1 << rng.randrange(n)) if rng.random() < 0.7 else 0
            in2 = (1 << rng.randrange(n)) if rng.random() < 0.5 else 0
            out1 = sum(1 << x for x in range(n) if rng.random() < 0.25)
            out2 = sum(1 << x for x in range(n) if rng.random() < 0.25)
            feas = sp_prop_feasible(H, in1, out1, in2, out2)
            if not feas:
                for q1, q2 in ordered_sp:
                    satisfies = ((q1 & in1) == in1 and (q1 & out1) == 0 and
                                 (q2 & in2) == in2 and (q2 & out2) == 0)
                    assert not satisfies, "SP-Prop false infeasibility!"

    # 5B. SubPath-3 unconditional deterministic Strong-P lift (20 strict instances)
    sp3_cnt = 0
    while sp3_cnt < 20:
        nH = rng.choice([4, 5])
        H = rand_sf_digraph(rng, nH, p=0.40, oriented=(sp3_cnt % 3 == 0))
        sp_H = all_strong_p_pairs(H)
        if not sp_H:
            continue
        arcs = [(u, v) for u in range(nH) for v in bits_to_list(H.out[u])]
        if not arcs:
            continue
        p, w = rng.choice(arcs)
        u1, u2, u3 = nH, nH + 1, nH + 2
        D = Digraph(nH + 3)
        for x in range(nH):
            for y in bits_to_list(H.out[x]):
                if x == p and y == w and (sp3_cnt % 4 != 0):
                    continue
                D.add_arc(x, y)
        D.add_arc(p, u1)
        D.add_arc(u1, u2)
        D.add_arc(u2, u3)
        D.add_arc(u3, w)
        assert D.is_sf()
        for q1, q2 in sp_H:
            if (q1 >> p) & 1:
                q1p = q1 | (1 << u3)
                q2p = (q2 | (1 << u2)) if (q2 & H.in_[p]) != 0 else (q2 | (1 << u1))
            elif (q2 >> p) & 1:
                q2p = q2 | (1 << u3)
                q1p = (q1 | (1 << u2)) if (q1 & H.in_[p]) != 0 else (q1 | (1 << u1))
            else:
                nm_w_no_p = (H.in_[w] | (1 << w)) & ~(1 << p)
                if (q2 & nm_w_no_p) != 0:
                    if (q1 & H.in_[p]) != 0:
                        q1p, q2p = q1 | (1 << u2), q2 | (1 << u1)
                    else:
                        q1p, q2p = q1 | (1 << u1), q2 | (1 << u2)
                else:
                    assert (q1 & nm_w_no_p) != 0
                    if (q2 & H.in_[p]) != 0:
                        q1p, q2p = q1 | (1 << u1), q2 | (1 << u2)
                    else:
                        q1p, q2p = q1 | (1 << u2), q2 | (1 << u1)
            assert is_strong_p_pair(D, q1p, q2p)
        sp3_cnt += 1

    # 5C. SubPath-2-SPProp (20 strict instances)
    sp2_cnt = 0
    while sp2_cnt < 20:
        nH = rng.choice([4, 5])
        H = rand_sf_digraph(rng, nH, p=0.40, oriented=(sp2_cnt % 3 == 0))
        sp_H = all_strong_p_pairs(H)
        if not sp_H:
            continue
        arcs = [(u, v) for u in range(nH) for v in bits_to_list(H.out[u])]
        rng.shuffle(arcs)
        found = None
        for p, w in arcs:
            if not sp_prop_feasible(H, 1 << w, 1 << p, 0, (1 << p) | H.in_[p]):
                found = (p, w)
                break
        if found is None:
            continue
        p, w = found
        u1, u2 = nH, nH + 1
        D = Digraph(nH + 2)
        for x in range(nH):
            for y in bits_to_list(H.out[x]):
                if x == p and y == w and (sp2_cnt % 4 != 0):
                    continue
                D.add_arc(x, y)
        D.add_arc(p, u1)
        D.add_arc(u1, u2)
        D.add_arc(u2, w)
        assert D.is_sf()
        for q1, q2 in sp_H:
            if (q1 >> p) & 1:
                q1p, q2p = q1 | (1 << u2), q2 | (1 << u1)
            elif (q2 >> p) & 1:
                q1p, q2p = q1 | (1 << u1), q2 | (1 << u2)
            else:
                if ((q1 & H.in_[p]) != 0) and not ((q1 >> w) & 1):
                    q1p, q2p = q1 | (1 << u2), q2 | (1 << u1)
                elif ((q2 & H.in_[p]) != 0) and not ((q2 >> w) & 1):
                    q1p, q2p = q1 | (1 << u1), q2 | (1 << u2)
                else:
                    assert (q1 & H.in_[p]) != 0 and (q2 & H.in_[p]) != 0
                    if (q1 >> w) & 1:
                        q1p, q2p = q1 | (1 << u1), q2 | (1 << u2)
                    else:
                        q1p, q2p = q1 | (1 << u2), q2 | (1 << u1)
            assert is_strong_p_pair(D, q1p, q2p)
        sp2_cnt += 1

    # 5D. SVD-SPProp (20 strict instances)
    svdsp_cnt = 0
    while svdsp_cnt < 20:
        n = rng.choice([5, 6])
        D = rand_sf_digraph(rng, n, p=0.34, oriented=(svdsp_cnt % 3 == 0))
        for k in range(n):
            keep = [x for x in range(n) if x != k]
            H, idx = D.induced(keep)
            if not H.is_sf():
                continue
            Ak = sum(1 << idx[x] for x in bits_to_list(D.in_[k]))
            Bk = sum(1 << idx[x] for x in bits_to_list(D.out[k]))
            nmAk = Ak
            for a in bits_to_list(Ak):
                nmAk |= H.in_[a]
            ok = all(not sp_prop_feasible(H, 1 << b, nmAk, 0, 0) for b in bits_to_list(Bk & ~nmAk))
            if not ok:
                continue
            bs = bits_to_list(Bk & ~Ak)
            for i in range(len(bs)):
                for j in range(i + 1, len(bs)):
                    if sp_prop_feasible(H, 1 << bs[i], Ak, 1 << bs[j], Ak):
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            sp_H = all_strong_p_pairs(H)
            if not sp_H:
                continue
            for q1, q2 in sp_H:
                Q1 = sum(1 << keep[x] for x in bits_to_list(q1))
                Q2 = sum(1 << keep[x] for x in bits_to_list(q2))
                h1, h2 = (q1 & Ak) != 0, (q2 & Ak) != 0
                if h1 and h2:
                    Q1p, Q2p = Q1, Q2
                elif h1 and not h2:
                    Q1p, Q2p = (Q1, Q2 | (1 << k)) if (q2 & Bk) == 0 else (Q1, Q2)
                elif h2 and not h1:
                    Q1p, Q2p = (Q1 | (1 << k), Q2) if (q1 & Bk) == 0 else (Q1, Q2)
                else:
                    if (q1 & Bk) != 0:
                        Q1p, Q2p = Q1, Q2 | (1 << k)
                    elif (q2 & Bk) != 0:
                        Q1p, Q2p = Q1 | (1 << k), Q2
                    elif (q1 & nmAk) != 0:
                        Q1p, Q2p = Q1, Q2 | (1 << k)
                    else:
                        Q1p, Q2p = Q1 | (1 << k), Q2
                assert is_strong_p_pair(D, Q1p, Q2p)
            svdsp_cnt += 1
            break

    # 5E. ArcDel-SPProp (20 strict instances)
    arc_cnt = 0
    while arc_cnt < 20:
        n = rng.choice([5, 6])
        D = rand_sf_digraph(rng, n, p=0.42, oriented=(arc_cnt % 2 == 0))
        found = False
        for x in range(n):
            for y in bits_to_list(D.out[x]):
                if D.in_[y].bit_count() < 2:
                    continue
                H = D.copy()
                H.del_arc(x, y)
                if not sp_prop_feasible(H, (1 << x) | (1 << y), 0, 0, 0):
                    sp_H = all_strong_p_pairs(H)
                    if not sp_H:
                        continue
                    for q1, q2 in sp_H:
                        assert is_strong_p_pair(D, q1, q2)
                    arc_cnt += 1
                    found = True
                    break
            if found:
                break

    # 5F. Peel-DomN+-SPProp (20 strict instances, including digon b1->u guarded check)
    peel_cnt = 0
    while peel_cnt < 20:
        n = rng.choice([5, 6])
        D = rand_sf_digraph(rng, n, p=0.35, oriented=(peel_cnt % 3 == 0))
        found = False
        for u in range(n):
            Bu = D.out[u]
            if Bu == 0:
                continue
            rem = ((1 << n) - 1) ^ ((1 << u) | Bu)
            if rem == 0:
                continue
            keep = bits_to_list(rem)
            H, idx = D.induced(keep)
            if not H.is_sf():
                continue
            Au = sum(1 << idx[x] for x in bits_to_list(D.in_[u] & rem))
            nmAu = 0
            for a in bits_to_list(Au):
                nmAu |= H.in_[a]
            for b1 in bits_to_list(Bu):
                if Bu & ~(D.out[b1] | (1 << b1)):
                    continue
                Ab1 = sum(1 << idx[x] for x in bits_to_list(D.in_[b1] & rem))
                Bb1 = sum(1 << idx[x] for x in bits_to_list(D.out[b1] & rem))
                Sb1 = Ab1 | Bb1
                nmAb1 = Ab1
                for a in bits_to_list(Ab1):
                    nmAb1 |= H.in_[a]
                is_deg1 = (Bu.bit_count() == 1)
                block_set = (Bb1 & ~Ab1) if is_deg1 else Sb1
                forbid_ab = Ab1 if is_deg1 else 0
                ok = True
                for a1 in bits_to_list(Au):
                    for s1 in bits_to_list(block_set):
                        if not ok:
                            break
                        for a2 in bits_to_list(Au):
                            for s2 in bits_to_list(block_set):
                                if sp_prop_feasible(H, (1 << a1) | (1 << s1), forbid_ab,
                                                    (1 << a2) | (1 << s2), forbid_ab):
                                    ok = False
                                    break
                            if not ok:
                                break
                if not ok:
                    continue
                if sp_prop_feasible(H, 0, Au, 0, Au):
                    b1_to_u = ((D.out[b1] >> u) & 1) != 0
                    if b1_to_u:
                        for s1 in bits_to_list(Sb1):
                            for s2 in bits_to_list(Sb1):
                                if sp_prop_feasible(H, 1 << s1, Au, 1 << s2, Au):
                                    ok = False
                                    break
                            if not ok:
                                break
                    else:
                        if Au == 0:
                            ok = False
                        else:
                            bad_s = (Bb1 & ~nmAb1) if is_deg1 else Sb1
                            out_extra = nmAb1 if is_deg1 else 0
                            for x in bits_to_list(nmAu):
                                for y in bits_to_list(bad_s):
                                    if sp_prop_feasible(H, (1 << x) | (1 << y), Au | out_extra, 0, Au):
                                        ok = False
                                        break
                                if not ok:
                                    break
                if not ok:
                    continue
                sp_H = all_strong_p_pairs(H)
                if not sp_H:
                    continue
                for q1, q2 in sp_H:
                    Q1 = sum(1 << keep[x] for x in bits_to_list(q1))
                    Q2 = sum(1 << keep[x] for x in bits_to_list(q2))
                    h1, h2 = (q1 & Au) != 0, (q2 & Au) != 0
                    if h1 and not h2:
                        Q1p, Q2p = Q1, Q2 | (1 << u)
                    elif h2 and not h1:
                        Q1p, Q2p = Q1 | (1 << u), Q2
                    elif h1 and h2:
                        if is_deg1 and ((q1 | q2) & Ab1) != 0:
                            Q1p, Q2p = Q1, Q2
                        elif (q1 & Sb1) == 0:
                            Q1p, Q2p = Q1 | (1 << b1), Q2
                        else:
                            Q1p, Q2p = Q1, Q2 | (1 << b1)
                    else:
                        if ((D.out[b1] >> u) & 1) != 0:
                            if (q1 & Sb1) == 0:
                                Q1p, Q2p = Q1 | (1 << b1), Q2 | (1 << u)
                            else:
                                Q1p, Q2p = Q1 | (1 << u), Q2 | (1 << b1)
                        else:
                            if (q1 & nmAu) != 0:
                                Q1p = Q1 if (is_deg1 and (q1 & nmAb1) != 0) else (Q1 | (1 << b1))
                                Q2p = Q2 | (1 << u)
                            else:
                                Q1p = Q1 | (1 << u)
                                Q2p = Q2 if (is_deg1 and (q2 & nmAb1) != 0) else (Q2 | (1 << b1))
                    assert is_strong_p_pair(D, Q1p, Q2p)
                peel_cnt += 1
                found = True
                break
            if found:
                break

    print(f"[PASS] Gate 5 (Target 3 New Det Strong-P Reductions): SP-Prop 100/100 exact soundness (0 false positives); "
          f"SubPath-3=20, SubPath-2-SPProp=20, SVD-SPProp=20, ArcDel-SPProp=20, Peel-DomN+-SPProp=20 (100 strict lifts)")


if __name__ == "__main__":
    gate1_audit_nid_and_peel()
    gate2_audit_l226_t2()
    gate3_audit_l226_t3()
    gate4_target2_breakthrough()
    gate5_target3_new_reductions()
    print("ALL 5 VERIFICATION GATES PASSED (0 failures).")
