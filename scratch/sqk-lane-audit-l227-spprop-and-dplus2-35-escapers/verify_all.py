#!/usr/bin/env python3
"""
Exact integer / bitmask verification suite for SQK Lane 229:
  Gate 1: Independent Audit of Lane 227 SP-Prop (Rules 1-4) & 5 reductions (120 soundness + 125 strict lifts)
  Gate 2: Independent Audit of Lane 227 Target 2 (T5^reg Q2A refutation, n=4/n=6 OCT-QK refutations, Thms 2.B-2.C on 80 digraphs)
  Gate 3: NEW SP-MaxProp & SP-MaxProp2 soundness (120 adversarial digraphs, 0 FP) + SVD-SPMaxProp & ArcDel-Repair-SPMaxProp (80 strict lifts)
  Gate 4: NEW Minimal-FVS Strong-P Theorems 3.1, 3.2, 3.3 (100 + 40 + 100 exact instances)
"""

import random
import sys
from collections import deque

# ==============================================================================
# Core Exact Digraph Utilities (pure integer bitmasks)
# ==============================================================================

class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        for u, v in arcs:
            self.add_arc(u, v)

    def add_arc(self, u, v):
        if u != v:
            self.out[u] |= (1 << v)
            self.inn[v] |= (1 << u)

    def del_arc(self, u, v):
        self.out[u] &= ~(1 << v)
        self.inn[v] &= ~(1 << u)

    def has_arc(self, u, v):
        return bool((self.out[u] >> v) & 1)

    def copy(self):
        H = Digraph(self.n)
        H.out = self.out[:]
        H.inn = self.inn[:]
        return H

    def is_sf(self):
        return all(self.inn[i] != 0 for i in range(self.n))

    def induced_remove(self, rem_mask):
        map_v = [-1] * self.n
        k = 0
        for i in range(self.n):
            if not ((rem_mask >> i) & 1):
                map_v[i] = k
                k += 1
        H = Digraph(k)
        for i in range(self.n):
            if map_v[i] < 0:
                continue
            m = self.out[i] & ~rem_mask
            while m:
                lsb = m & -m
                j = lsb.bit_length() - 1
                m ^= lsb
                H.add_arc(map_v[i], map_v[j])
        return H, map_v

    def is_independent(self, mask):
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if self.out[u] & mask:
                return False
        return True

    def nplus_closed(self, mask):
        res = mask
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            res |= self.out[u]
        return res

    def nplus2_closed(self, mask):
        n1 = self.nplus_closed(mask)
        return self.nplus_closed(n1)

    def is_qk(self, mask):
        allv = (1 << self.n) - 1
        return self.is_independent(mask) and self.nplus2_closed(mask) == allv

    def is_kernel(self, mask):
        allv = (1 << self.n) - 1
        return self.is_independent(mask) and self.nplus_closed(mask) == allv

    def is_strong_p(self, q1, q2):
        allv = (1 << self.n) - 1
        if q1 & q2:
            return False
        if not (self.is_independent(q1) and self.is_independent(q2)):
            return False
        n1 = self.nplus_closed(q1)
        n2 = self.nplus_closed(q2)
        if (n1 | n2) != allv:
            return False
        return self.nplus_closed(n1) == allv and self.nplus_closed(n2) == allv

    def is_mutually_maximal_sp(self, q1, q2):
        if not self.is_strong_p(q1, q2):
            return False
        for v in range(self.n):
            if ((q1 | q2) >> v) & 1:
                continue
            adj = self.out[v] | self.inn[v]
            if (adj & q1) == 0 or (adj & q2) == 0:
                return False
        return True

    def augment_mutually_maximal(self, q1, q2):
        assert self.is_strong_p(q1, q2)
        changed = True
        while changed:
            changed = False
            for v in range(self.n):
                if ((q1 | q2) >> v) & 1:
                    continue
                adj = self.out[v] | self.inn[v]
                if (adj & q1) == 0:
                    q1 |= (1 << v)
                    changed = True
                elif (adj & q2) == 0:
                    q2 |= (1 << v)
                    changed = True
        assert self.is_mutually_maximal_sp(q1, q2)
        return q1, q2


def all_qks(D):
    return [m for m in range(1 << D.n) if D.is_qk(m)]


def all_strong_p_pairs(D):
    qks = all_qks(D)
    allv = (1 << D.n) - 1
    n1 = {q: D.nplus_closed(q) for q in qks}
    pairs = []
    for q1 in qks:
        for q2 in qks:
            if (q1 & q2) == 0 and (n1[q1] | n1[q2]) == allv:
                pairs.append((q1, q2))
    return pairs


def is_acyclic(D, mask):
    rem = mask
    while rem:
        progressed = False
        t = rem
        while t:
            lsb = t & -t
            u = lsb.bit_length() - 1
            t ^= lsb
            if (D.out[u] & rem) == 0:
                rem ^= lsb
                progressed = True
        if not progressed:
            return False
    return True


def has_odd_cycle(D, mask):
    # Check if D[mask] contains any directed odd cycle via BFS/Bellman-Ford parity reachability
    verts = [i for i in range(D.n) if (mask >> i) & 1]
    for s in verts:
        # vis[v] = bitmask of parities reachable from s (bit0=even>0, bit1=odd)
        vis = [0] * D.n
        q = deque()
        m = D.out[s] & mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            vis[v] |= 2
            q.append((v, 1))
        while q:
            u, p = q.popleft()
            np = p ^ 1
            m = D.out[u] & mask
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                if not (vis[v] & (1 << np)):
                    vis[v] |= (1 << np)
                    q.append((v, np))
        if vis[s] & 2:
            return True
    return False


def dag_outward_kernel(D, mask):
    rem = mask
    K = 0
    while rem:
        srcs = 0
        t = rem
        while t:
            lsb = t & -t
            u = lsb.bit_length() - 1
            t ^= lsb
            if (D.inn[u] & rem) == 0:
                srcs |= lsb
        assert srcs != 0, "Subgraph is not acyclic!"
        K |= srcs
        cov = srcs
        t = srcs
        while t:
            lsb = t & -t
            u = lsb.bit_length() - 1
            t ^= lsb
            cov |= (D.out[u] & rem)
        rem &= ~cov
    return K


# ==============================================================================
# Exact SP-Prop (Rules 1-4), SP-MaxProp (Rules 1-5), and SP-Prop2 / SP-MaxProp2
# ==============================================================================

class SPContext:
    def __init__(self, D):
        self.D = D
        self.n = D.n
        self.out = D.out[:]
        self.inn = D.inn[:]
        self.adj = [D.out[i] | D.inn[i] for i in range(D.n)]
        self.in1 = [D.inn[i] | (1 << i) for i in range(D.n)]
        self.in2 = [0] * D.n
        for i in range(D.n):
            m = self.in1[i]
            t = D.inn[i]
            while t:
                lsb = t & -t
                u = lsb.bit_length() - 1
                t ^= lsb
                m |= D.inn[u]
            self.in2[i] = m

    def sp_prop(self, st, use_max=False):
        st = st[:]
        n = self.n
        adj, in1, in2 = self.adj, self.in1, self.in2
        while True:
            changed = False
            can1 = can2 = can12 = in12 = 0
            for i in range(n):
                s = st[i]
                if s == 0:
                    return None
                if s & 2:
                    can1 |= (1 << i)
                if s & 4:
                    can2 |= (1 << i)
                if s & 6:
                    can12 |= (1 << i)
                if (s & 1) == 0:
                    in12 |= (1 << i)
            # Rule 1: Independence
            for i in range(n):
                if st[i] == 2:
                    m = adj[i] & can1
                    while m:
                        lsb = m & -m
                        j = lsb.bit_length() - 1
                        m ^= lsb
                        st[j] &= ~2
                        if st[j] == 0:
                            return None
                        changed = True
                elif st[i] == 4:
                    m = adj[i] & can2
                    while m:
                        lsb = m & -m
                        j = lsb.bit_length() - 1
                        m ^= lsb
                        st[j] &= ~4
                        if st[j] == 0:
                            return None
                        changed = True
            if changed:
                continue
            # Rule 2: 1-coverage
            for i in range(n):
                c = in1[i] & can12
                if c == 0:
                    return None
                if (c & (c - 1)) == 0:
                    w = c.bit_length() - 1
                    if st[w] & 1:
                        st[w] &= ~1
                        if st[w] == 0:
                            return None
                        changed = True
            if changed:
                continue
            # Rule 3: 2-reachability
            for i in range(n):
                r1 = in2[i] & can1
                if r1 == 0:
                    return None
                if (r1 & (r1 - 1)) == 0:
                    w = r1.bit_length() - 1
                    if st[w] != 2:
                        st[w] = 2
                        changed = True
                r2 = in2[i] & can2
                if r2 == 0:
                    return None
                if (r2 & (r2 - 1)) == 0:
                    w = r2.bit_length() - 1
                    if st[w] != 4:
                        st[w] = 4
                        changed = True
            if changed:
                continue
            # Rule 4: Adjacent forced-in-(Q1 U Q2) pair kills common neighbors
            m1 = in12
            while m1:
                lsb1 = m1 & -m1
                u = lsb1.bit_length() - 1
                m1 ^= lsb1
                m2 = adj[u] & in12 & ~((1 << (u + 1)) - 1)
                while m2:
                    lsb2 = m2 & -m2
                    v = lsb2.bit_length() - 1
                    m2 ^= lsb2
                    common = adj[u] & adj[v] & can12
                    while common:
                        lsbc = common & -common
                        z = lsbc.bit_length() - 1
                        common ^= lsbc
                        if st[z] & 6:
                            st[z] &= ~6
                            if st[z] == 0:
                                return None
                            changed = True
            if changed:
                continue
            # Rule 5 (NEW): Mutual Maximality
            if use_max:
                for i in range(n):
                    nb1 = adj[i] & can1
                    nb2 = adj[i] & can2
                    if nb1 == 0 or nb2 == 0:
                        if st[i] & 1:
                            st[i] &= ~1
                            if st[i] == 0:
                                return None
                            changed = True
                    if st[i] == 1:
                        if nb1 == 0 or nb2 == 0:
                            return None
                        if (nb1 & (nb1 - 1)) == 0:
                            w = nb1.bit_length() - 1
                            if st[w] != 2:
                                st[w] = 2
                                changed = True
                        if (nb2 & (nb2 - 1)) == 0:
                            w = nb2.bit_length() - 1
                            if st[w] != 4:
                                st[w] = 4
                                changed = True
            if not changed:
                break
        return st

    def sp_prop2(self, st, use_max=False):
        st = self.sp_prop(st, use_max=use_max)
        if st is None:
            return None
        n = self.n
        while True:
            changed = False
            for x in range(n):
                if st[x].bit_count() <= 1:
                    continue
                uni = [0] * n
                sat = 0
                for b in range(3):
                    if not ((st[x] >> b) & 1):
                        continue
                    br = st[:]
                    br[x] = (1 << b)
                    res = self.sp_prop(br, use_max=use_max)
                    if res is not None:
                        sat += 1
                        for i in range(n):
                            uni[i] |= res[i]
                if sat == 0:
                    return None
                for i in range(n):
                    ns = st[i] & uni[i]
                    if ns != st[i]:
                        st[i] = ns
                        if ns == 0:
                            return None
                        changed = True
                if changed:
                    st = self.sp_prop(st, use_max=use_max)
                    if st is None:
                        return None
                    break
            if not changed:
                break
        return st


def pair_satisfies_state(q1, q2, st, n):
    for i in range(n):
        c = 2 if ((q1 >> i) & 1) else (4 if ((q2 >> i) & 1) else 1)
        if not (st[i] & c):
            return False
    return True


def gen_adversarial_digraph(rng, n, mode):
    # mode 0: general SF with digons and possible sinks/disconnected
    # mode 1: oriented SF Delta^+ <= 2
    # mode 2: general SF Delta^+ <= 2 (with digons)
    # mode 3: disconnected / non-SC with sinks
    while True:
        D = Digraph(n)
        if mode == 0:
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < 0.32:
                        D.add_arc(u, v)
            # occasionally make vertex 0 a sink
            if rng.random() < 0.35:
                for v in range(n):
                    D.del_arc(0, v)
        elif mode == 1:
            for u in range(n):
                deg = 1 if rng.random() < 0.35 else 2
                cands = [v for v in range(n) if v != u and not D.has_arc(v, u)]
                if len(cands) < deg:
                    break
                for v in rng.sample(cands, deg):
                    D.add_arc(u, v)
        elif mode == 2:
            for u in range(n):
                deg = rng.choice([0, 1, 2, 2])
                cands = [v for v in range(n) if v != u]
                for v in rng.sample(cands, deg):
                    D.add_arc(u, v)
        else:
            # 2 components (possibly with one-way arcs between them + digons + sink)
            mid = n // 2
            for u in range(mid):
                D.add_arc(u, (u + 1) % mid)
                if rng.random() < 0.4:
                    D.add_arc(u, (u + mid - 1) % mid)
            for u in range(mid, n):
                D.add_arc(u, mid + (u - mid + 1) % (n - mid))
                if rng.random() < 0.4:
                    D.add_arc(u, mid + (u - mid - 1) % (n - mid))
            if rng.random() < 0.5:
                D.add_arc(0, mid)
        if D.is_sf():
            return D


# ==============================================================================
# Constructive Reduction Checkers & Lifters
# ==============================================================================

def lift_subpath3(D, a, x, y, z, b, H, map_v, q1, q2):
    # Lift Strong-P pair (q1, q2) of H = (D - {x,y,z}) + (a->b) to D
    inv = {v: k for k, v in enumerate(map_v) if v >= 0}
    Q1 = sum(1 << inv[i] for i in range(H.n) if (q1 >> i) & 1)
    Q2 = sum(1 << inv[i] for i in range(H.n) if (q2 >> i) & 1)
    ma, mb = map_v[a], map_v[b]
    if (q1 >> ma) & 1:
        Q1 |= (1 << z)
        if q2 & H.inn[ma]:
            Q2 |= (1 << y)
        else:
            Q2 |= (1 << x)
    elif (q2 >> ma) & 1:
        Q2 |= (1 << z)
        if q1 & H.inn[ma]:
            Q1 |= (1 << y)
        else:
            Q1 |= (1 << x)
    else:
        # a not in Q1 U Q2; at least one of Q1, Q2 1-reaches a
        r1a = bool(q1 & H.inn[ma])
        r2a = bool(q2 & H.inn[ma])
        assert r1a or r2a
        if (q1 >> mb) & 1:
            if r2a:
                Q1 |= (1 << x)
                Q2 |= (1 << y)
            else:
                Q1 |= (1 << y)
                Q2 |= (1 << x)
        elif (q2 >> mb) & 1:
            if r1a:
                Q2 |= (1 << x)
                Q1 |= (1 << y)
            else:
                Q2 |= (1 << y)
                Q1 |= (1 << x)
        else:
            if r1a:
                Q1 |= (1 << y)
                Q2 |= (1 << x) | (1 << z)
            else:
                Q2 |= (1 << y)
                Q1 |= (1 << x) | (1 << z)
    return Q1, Q2


def lift_subpath2(D, a, x, y, b, H, map_v, q1, q2):
    inv = {v: k for k, v in enumerate(map_v) if v >= 0}
    Q1 = sum(1 << inv[i] for i in range(H.n) if (q1 >> i) & 1)
    Q2 = sum(1 << inv[i] for i in range(H.n) if (q2 >> i) & 1)
    ma, mb = map_v[a], map_v[b]
    if (q1 >> ma) & 1:
        return Q1 | (1 << y), Q2 | (1 << x)
    if (q2 >> ma) & 1:
        return Q1 | (1 << x), Q2 | (1 << y)
    r1a = bool(q1 & H.inn[ma])
    r2a = bool(q2 & H.inn[ma])
    if r1a and not ((q1 >> mb) & 1):
        return Q1 | (1 << y), Q2 | (1 << x)
    if r2a and not ((q2 >> mb) & 1):
        return Q1 | (1 << x), Q2 | (1 << y)
    return None


def check_svd(D, u, use_max=False):
    H, map_v = D.induced_remove(1 << u)
    if not H.is_sf():
        return False, None, None
    Au = sum(1 << map_v[i] for i in range(D.n) if i != u and D.has_arc(i, u))
    Bu = sum(1 << map_v[i] for i in range(D.n) if i != u and D.has_arc(u, i))
    Ru = Au
    t = Au
    while t:
        lsb = t & -t
        a = lsb.bit_length() - 1
        t ^= lsb
        Ru |= H.inn[a]
    ctx = SPContext(H)
    # Bad A2
    st = [7] * H.n
    for v in range(H.n):
        if (Ru >> v) & 1:
            st[v] &= ~6
    if ctx.sp_prop(st, use_max) is not None:
        return False, None, None
    # Bad A1
    for b in range(H.n):
        if ((Bu & ~Ru) >> b) & 1:
            st = [7] * H.n
            for v in range(H.n):
                if (Ru >> v) & 1:
                    st[v] &= ~2
            st[b] &= 2
            if ctx.sp_prop(st, use_max) is not None:
                return False, None, None
    # Bad B
    base = [7] * H.n
    for v in range(H.n):
        if (Au >> v) & 1:
            base[v] &= ~6
    res = ctx.sp_prop(base, use_max)
    if res is not None:
        bs = [b for b in range(H.n) if ((Bu & ~Au) >> b) & 1]
        for i in range(len(bs)):
            for j in range(i + 1, len(bs)):
                st = res[:]
                st[bs[i]] &= 2
                st[bs[j]] &= 4
                if ctx.sp_prop(st, use_max) is not None:
                    return False, None, None
    return True, H, map_v


def lift_svd(D, u, H, map_v, q1, q2):
    inv = {v: k for k, v in enumerate(map_v) if v >= 0}
    Q1 = sum(1 << inv[i] for i in range(H.n) if (q1 >> i) & 1)
    Q2 = sum(1 << inv[i] for i in range(H.n) if (q2 >> i) & 1)
    for c in (0, 1, 2):
        n1 = Q1 | ((1 << u) if c == 1 else 0)
        n2 = Q2 | ((1 << u) if c == 2 else 0)
        if D.is_strong_p(n1, n2):
            return n1, n2
    return None


def check_arcdel_repair(D, a, b, use_max=False, allow_repair=False):
    if not D.has_arc(a, b) or D.inn[b].bit_count() <= 1:
        return False, None
    H = D.copy()
    H.del_arc(a, b)
    ctx = SPContext(H)
    base = [7] * H.n
    base[a] = 2
    base[b] = 2
    res = ctx.sp_prop(base, use_max)
    if res is None:
        return True, H
    if not allow_repair:
        return False, None
    ctxD = SPContext(D)
    npp_b = 0
    for c in range(D.n):
        if (D.out[b] >> c) & 1:
            npp_b |= D.out[c]
    r_a = (1 << a) | D.out[a]
    for c in range(D.n):
        if (D.out[a] >> c) & 1:
            r_a |= D.out[c]
    npp_b &= ~r_a
    for d in range(D.n):
        if (npp_b >> d) & 1:
            reachers = ctxD.in2[d] & ~(1 << b)
            st = res[:]
            for w in range(D.n):
                if (reachers >> w) & 1:
                    st[w] &= ~2
            if ctx.sp_prop(st, use_max) is not None:
                return False, None
    nb_D = (D.out[b] | D.inn[b]) & ~(1 << a)
    for c in range(D.n):
        if (D.out[b] >> c) & 1:
            covs = ctxD.in1[c] & ~(1 << b)
            st_c = res[:]
            for w in range(D.n):
                if (covs >> w) & 1:
                    st_c[w] &= ~6
            rc = ctx.sp_prop(st_c, use_max)
            if rc is None:
                continue
            for z in range(D.n):
                if (nb_D >> z) & 1:
                    st_cz = rc[:]
                    st_cz[z] &= 4
                    if ctx.sp_prop(st_cz, use_max) is not None:
                        return False, None
    return True, H


def lift_arcdel_repair(D, a, b, q1, q2):
    if D.is_strong_p(q1, q2):
        return q1, q2
    # If {a, b} subset q1: try Drop-b or Move-b-to-q2
    if ((q1 >> a) & 1) and ((q1 >> b) & 1):
        cand1 = (q1 & ~(1 << b), q2)
        if D.is_strong_p(*cand1):
            return cand1
        cand2 = (q1 & ~(1 << b), q2 | (1 << b))
        if D.is_strong_p(*cand2):
            return cand2
    # Symmetric if {a, b} subset q2
    if ((q2 >> a) & 1) and ((q2 >> b) & 1):
        cand1 = (q1, q2 & ~(1 << b))
        if D.is_strong_p(*cand1):
            return cand1
        cand2 = (q1 | (1 << b), q2 & ~(1 << b))
        if D.is_strong_p(*cand2):
            return cand2
    return None


def check_peel_dom_spprop(D, u, v, use_max=False):
    # u -> v, N+(u) subset N+[v], H = D - {u, v} SF
    if not D.has_arc(u, v):
        return False, None, None
    if (D.out[u] & ~(D.out[v] | (1 << v))) != 0:
        return False, None, None
    rem = (1 << u) | (1 << v)
    H, map_v = D.induced_remove(rem)
    if not H.is_sf():
        return False, None, None
    Au = sum(1 << map_v[i] for i in range(D.n) if not ((rem >> i) & 1) and D.has_arc(i, u))
    Bu = sum(1 << map_v[i] for i in range(D.n) if not ((rem >> i) & 1) and D.has_arc(u, i))
    Av = sum(1 << map_v[i] for i in range(D.n) if not ((rem >> i) & 1) and D.has_arc(i, v))
    Bv = sum(1 << map_v[i] for i in range(D.n) if not ((rem >> i) & 1) and D.has_arc(v, i))
    Su, Sv = Au | Bu, Av | Bv
    uv, vu = True, D.has_arc(v, u)
    def two_in(A):
        R = A
        for a in range(H.n):
            if (A >> a) & 1:
                R |= H.inn[a]
        return R
    Ru = two_in(Au) | (Av if vu else 0)
    Rv = two_in(Av) | Au
    ctx = SPContext(H)
    budget = [60]

    def refute(st):
        res = ctx.sp_prop(st, use_max)
        if res is None:
            return True
        if budget[0] <= 0:
            return False
        st = res
        can1 = sum(1 << i for i in range(H.n) if st[i] & 2)
        can2 = sum(1 << i for i in range(H.n) if st[i] & 4)
        can12 = sum(1 << i for i in range(H.n) if st[i] & 6)
        def mh(bit, M):
            if (M & (can1 if bit == 2 else (can2 if bit == 4 else can12))) == 0:
                return False
            t = st[:]
            for w in range(H.n):
                if (M >> w) & 1:
                    t[w] &= ~bit
            return ctx.sp_prop(t, use_max) is None
        mh1_Ru, mh2_Ru = mh(2, Ru), mh(4, Ru)
        mh1_Rv, mh2_Rv = mh(2, Rv), mh(4, Rv)
        mh12_Au, mh12_Av = mh(6, Au), mh(6, Av)
        best_cost = 999
        best_reqs = None
        for cu in range(3):
            for cv in range(3):
                if cu > 0 and cu == cv:
                    continue
                reqs = []
                cost = 0
                if cu == 1 and (can1 & Su):
                    reqs.append((0, can1 & Su)); cost += (can1 & Su).bit_count()
                if cu == 2 and (can2 & Su):
                    reqs.append((1, can2 & Su)); cost += (can2 & Su).bit_count()
                if cv == 1 and (can1 & Sv):
                    reqs.append((0, can1 & Sv)); cost += (can1 & Sv).bit_count()
                if cv == 2 and (can2 & Sv):
                    reqs.append((1, can2 & Sv)); cost += (can2 & Sv).bit_count()
                if cu == 0 and not (vu and cv > 0) and not mh12_Au:
                    reqs.append((4, Au)); cost += 1
                if cv == 0 and not (uv and cu > 0) and not mh12_Av:
                    reqs.append((4, Av)); cost += 1
                if cu != 1 and not (vu and cv == 1) and not mh1_Ru:
                    reqs.append((2, Ru)); cost += 1
                if cu != 2 and not (vu and cv == 2) and not mh2_Ru:
                    reqs.append((3, Ru)); cost += 1
                if cv != 1 and not (uv and cu == 1) and not mh1_Rv:
                    reqs.append((2, Rv)); cost += 1
                if cv != 2 and not (uv and cu == 2) and not mh2_Rv:
                    reqs.append((3, Rv)); cost += 1
                if not reqs:
                    return True
                if cost < best_cost:
                    best_cost = cost
                    best_reqs = reqs
        if best_reqs is None:
            return False
        for tp, M in best_reqs:
            if tp in (0, 1):
                bit = 2 if tp == 0 else 4
                for w in range(H.n):
                    if (M >> w) & 1:
                        nt = st[:]
                        nt[w] &= bit
                        budget[0] -= 1
                        if not refute(nt):
                            return False
            else:
                bit = 2 if tp == 2 else (4 if tp == 3 else 6)
                nt = st[:]
                for w in range(H.n):
                    if (M >> w) & 1:
                        nt[w] &= ~bit
                budget[0] -= 1
                if not refute(nt):
                    return False
        return True

    return refute([7] * H.n), H, map_v


def lift_2vd(D, u, v, H, map_v, q1, q2):
    inv = {val: k for k, val in enumerate(map_v) if val >= 0}
    Q1 = sum(1 << inv[i] for i in range(H.n) if (q1 >> i) & 1)
    Q2 = sum(1 << inv[i] for i in range(H.n) if (q2 >> i) & 1)
    for cu in range(3):
        for cv in range(3):
            n1 = Q1 | ((1 << u) if cu == 1 else 0) | ((1 << v) if cv == 1 else 0)
            n2 = Q2 | ((1 << u) if cu == 2 else 0) | ((1 << v) if cv == 2 else 0)
            if D.is_strong_p(n1, n2):
                return n1, n2
    return None


# ==============================================================================
# GATE 1: Independent Audit of Lane 227 SP-Prop & Five Reductions
# ==============================================================================

def run_gate1():
    rng = random.Random(22901)
    # 1a. Exhaustive SP-Prop soundness on 120 adversarial digraphs
    tested_graphs = 0
    tested_queries = 0
    for idx in range(120):
        n = rng.choice([4, 5, 6, 7])
        mode = idx % 4
        D = gen_adversarial_digraph(rng, n, mode)
        sp_pairs = all_strong_p_pairs(D)
        ctx = SPContext(D)
        # Test 5 random partial assumptions per graph
        for _ in range(5):
            st = [7] * n
            k = rng.choice([0, 1, 2])
            for v in rng.sample(range(n), k):
                st[v] = rng.choice([1, 2, 4, 3, 5, 6])
            res = ctx.sp_prop(st, use_max=False)
            tested_queries += 1
            for q1, q2 in sp_pairs:
                if pair_satisfies_state(q1, q2, st, n):
                    assert res is not None, f"SP-Prop false UNSAT on graph {idx}!"
                    assert pair_satisfies_state(q1, q2, res, n), f"SP-Prop unsound pruning on graph {idx}!"
        tested_graphs += 1

    # 1b. Constructive strict lifts for all 5 Lane 227 reductions (25 each = 125)
    # SubPath-3 (25)
    sp3_lifts = 0
    while sp3_lifts < 25:
        H0 = gen_adversarial_digraph(rng, rng.choice([4, 5]), rng.choice([0, 1, 2]))
        pairs = all_strong_p_pairs(H0)
        if not pairs:
            continue
        # Pick an arc a -> b in H0 (or non-arc a != b) and subdivide it by x -> y -> z
        arcs = [(u, v) for u in range(H0.n) for v in range(H0.n) if H0.has_arc(u, v)]
        a, b = rng.choice(arcs)
        nH = H0.n
        D = Digraph(nH + 3)
        for u in range(nH):
            for v in range(nH):
                if H0.has_arc(u, v) and not (u == a and v == b and rng.random() < 0.8):
                    D.add_arc(u, v)
        x, y, z = nH, nH + 1, nH + 2
        D.add_arc(a, x); D.add_arc(x, y); D.add_arc(y, z); D.add_arc(z, b)
        H, map_v = D.induced_remove((1 << x) | (1 << y) | (1 << z))
        H.add_arc(map_v[a], map_v[b])
        for q1, q2 in all_strong_p_pairs(H):
            lifted = lift_subpath3(D, a, x, y, z, b, H, map_v, q1, q2)
            assert D.is_strong_p(*lifted)
        sp3_lifts += 1

    # SubPath-2-SPProp (25)
    sp2_lifts = 0
    while sp2_lifts < 25:
        H0 = gen_adversarial_digraph(rng, rng.choice([4, 5]), rng.choice([0, 1, 2]))
        arcs = [(u, v) for u in range(H0.n) for v in range(H0.n) if H0.has_arc(u, v)]
        a, b = rng.choice(arcs)
        ctx = SPContext(H0)
        st = [7] * H0.n
        st[a] = 1
        st[b] = 2
        for w in range(H0.n):
            if (H0.inn[a] >> w) & 1:
                st[w] &= ~4
        if ctx.sp_prop(st, use_max=False) is not None:
            continue
        nH = H0.n
        D = Digraph(nH + 2)
        for u in range(nH):
            for v in range(nH):
                if H0.has_arc(u, v) and not (u == a and v == b):
                    D.add_arc(u, v)
        x, y = nH, nH + 1
        D.add_arc(a, x); D.add_arc(x, y); D.add_arc(y, b)
        H, map_v = D.induced_remove((1 << x) | (1 << y))
        H.add_arc(map_v[a], map_v[b])
        pairs = all_strong_p_pairs(H)
        if not pairs:
            continue
        for q1, q2 in pairs:
            lifted = lift_subpath2(D, a, x, y, b, H, map_v, q1, q2)
            assert lifted is not None and D.is_strong_p(*lifted)
        sp2_lifts += 1

    # SVD-SPProp (25)
    svd_lifts = 0
    while svd_lifts < 25:
        D = gen_adversarial_digraph(rng, rng.choice([5, 6]), rng.choice([0, 1, 2]))
        for u in range(D.n):
            ok, H, map_v = check_svd(D, u, use_max=False)
            if ok:
                pairs = all_strong_p_pairs(H)
                if not pairs:
                    continue
                for q1, q2 in pairs:
                    lifted = lift_svd(D, u, H, map_v, q1, q2)
                    assert lifted is not None and D.is_strong_p(*lifted)
                svd_lifts += 1
                break

    # Peel-DomN+-SPProp (25, including >= 12 with digon b1 -> u!)
    peel_lifts = 0
    peel_digon_lifts = 0
    while peel_lifts < 25:
        mode = 0 if peel_digon_lifts < 12 else rng.choice([0, 1, 2])
        D = gen_adversarial_digraph(rng, rng.choice([5, 6]), mode)
        found = False
        for u in range(D.n):
            for v in range(D.n):
                if u == v:
                    continue
                if peel_digon_lifts < 12 and not (D.has_arc(u, v) and D.has_arc(v, u)):
                    continue
                ok, H, map_v = check_peel_dom_spprop(D, u, v, use_max=False)
                if ok:
                    pairs = all_strong_p_pairs(H)
                    if not pairs:
                        continue
                    for q1, q2 in pairs:
                        lifted = lift_2vd(D, u, v, H, map_v, q1, q2)
                        assert lifted is not None and D.is_strong_p(*lifted)
                    peel_lifts += 1
                    if D.has_arc(v, u):
                        peel_digon_lifts += 1
                    found = True
                    break
            if found:
                break

    # ArcDel-SPProp (25)
    arcdel_lifts = 0
    while arcdel_lifts < 25:
        D = gen_adversarial_digraph(rng, rng.choice([5, 6]), rng.choice([0, 1, 2]))
        found = False
        for a in range(D.n):
            for b in range(D.n):
                ok, H = check_arcdel_repair(D, a, b, use_max=False, allow_repair=False)
                if ok:
                    pairs = all_strong_p_pairs(H)
                    if not pairs:
                        continue
                    for q1, q2 in pairs:
                        assert D.is_strong_p(q1, q2)
                    arcdel_lifts += 1
                    found = True
                    break
            if found:
                break

    print(f"[PASS] Gate 1 (L227 SP-Prop & 5 Reductions Audit): SP-Prop soundness {tested_graphs}/{tested_graphs} graphs ({tested_queries} queries, 0 FP); "
          f"SubPath-3={sp3_lifts}, SubPath-2={sp2_lifts}, SVD={svd_lifts}, Peel-DomN+={peel_lifts} ({peel_digon_lifts} w/ digon b1->u), ArcDel={arcdel_lifts} (125 strict lifts)")


# ==============================================================================
# GATE 2: Independent Audit of Lane 227 Target 2 (Q2A, OCT-QK, Thms 2.B & 2.C)
# ==============================================================================

def run_gate2():
    # 2a. T5^reg = C5(1, 2) Q2A refutation
    T5 = Digraph(5, [(i, (i + 1) % 5) for i in range(5)] + [(i, (i + 2) % 5) for i in range(5)])
    assert T5.is_sf()
    qks = all_qks(T5)
    assert len(qks) == 5
    comp_ker_cnt = 0
    for q in qks:
        H, _ = T5.induced_remove(q)
        if any(H.is_kernel(m) for m in range(1 << H.n)):
            comp_ker_cnt += 1
    assert comp_ker_cnt == 0
    sp_pairs = all_strong_p_pairs(T5)
    assert len(sp_pairs) == 10

    # 2b. n=4 general SF Delta^+<=2 OCT-QK refutation
    # Witness: 0<->1, 2<->3? Wait: digons are even cycles! Need odd cycles!
    # Witness: two 3-cycles sharing edge or K3 + vertex: 0->1,2; 1->2,3; 2->0,3; 3->0,1 (4v, every vertex deletion leaves a 3-cycle!)
    G4 = Digraph(4, [(0,1),(0,2),(1,2),(1,3),(2,0),(2,3),(3,0),(3,1)])
    assert G4.is_sf() and all(G4.out[i].bit_count() <= 2 for i in range(4))
    g4_qks = all_qks(G4)
    all4 = (1 << 4) - 1
    assert all(has_odd_cycle(G4, all4 ^ q) for q in g4_qks), "G4 should have 0 OCT-QKs!"
    # Check it still admits a complement-kernel QK!
    g4_ck = sum(1 for q in g4_qks if any(G4.induced_remove(q)[0].is_kernel(m) for m in range(1 << (4 - q.bit_count()))))
    assert g4_ck >= 1

    # 2c. n=6 OriSC OCT-QK refutation (W6_NoMaxISMate)
    W6 = Digraph(6, [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,0),(3,5),(4,0),(4,3),(5,0),(5,2)])
    assert W6.is_sf() and all(W6.out[i].bit_count() <= 2 for i in range(6))
    w6_qks = all_qks(W6)
    all6 = (1 << 6) - 1
    assert all(has_odd_cycle(W6, all6 ^ q) for q in w6_qks), "W6 should have 0 OCT-QKs!"
    w6_ck = sum(1 for q in w6_qks if any(W6.induced_remove(q)[0].is_kernel(m) for m in range(1 << (6 - q.bit_count()))))
    assert w6_ck == 3

    # 2d. Theorems 2.B & 2.C on 80 oriented Delta^+<=2 SF digraphs (n=5..10)
    rng = random.Random(22902)
    checked = 0
    indep_fvs_qk = 0
    kp_sp = 0
    for idx in range(80):
        n = rng.choice([5, 6, 7, 8, 9, 10])
        D = gen_adversarial_digraph(rng, n, 1)
        allv = (1 << n) - 1
        # Find a 2-dicoloring and minimize V1
        ordv = list(range(n))
        V1 = None
        for _ in range(200):
            rng.shuffle(ordv)
            v1 = v2 = 0
            ok = True
            for u in ordv:
                if is_acyclic(D, v2 | (1 << u)):
                    v2 |= (1 << u)
                elif is_acyclic(D, v1 | (1 << u)):
                    v1 |= (1 << u)
                else:
                    ok = False
                    break
            if ok:
                moved = True
                while moved:
                    moved = False
                    for u in ordv:
                        if ((v1 >> u) & 1) and is_acyclic(D, v2 | (1 << u)):
                            v1 ^= (1 << u)
                            v2 |= (1 << u)
                            moved = True
                V1 = v1
                break
        assert V1 is not None
        V2 = allv ^ V1
        # Verify Thm 2.B: D[V2] acyclic, D[V1] acyclic with Delta^+(D[V1]) <= 1 (forest of rooted in-trees, bipartite!)
        assert is_acyclic(D, V2) and is_acyclic(D, V1)
        for u in range(n):
            if (V1 >> u) & 1:
                assert (D.out[u] & V1).bit_count() <= 1, "Thm 2.B violation: out-deg > 1 in D[V1]!"
        # Verify bipartite decomposition V1 = I1 U I2
        I1 = dag_outward_kernel(D, V1)
        I2 = V1 ^ I1
        # Note: in a rooted in-tree forest, alternating depth gives 2-coloring; verify 2-colorability of undirected D[V1]
        color = {}
        for u in range(n):
            if ((V1 >> u) & 1) and u not in color:
                color[u] = 0
                dq = deque([u])
                while dq:
                    cur = dq.popleft()
                    adj = (D.out[cur] | D.inn[cur]) & V1
                    for w in range(n):
                        if (adj >> w) & 1:
                            if w not in color:
                                color[w] = 1 - color[cur]
                                dq.append(w)
                            else:
                                assert color[w] != color[cur], "D[V1] not bipartite!"
        # Verify Thm 2.C: 2-dicoloring kernel-peeling 3-of-4 invariant
        K1 = dag_outward_kernel(D, V1)
        N1 = D.nplus_closed(K1)
        K2 = dag_outward_kernel(D, V2 & ~N1)
        assert (K1 & K2) == 0
        assert D.is_independent(K1) and D.is_independent(K2)
        assert (D.nplus_closed(K1) | D.nplus_closed(K2)) == allv
        if D.is_strong_p(K1, K2):
            kp_sp += 1
        # If V1 is independent and a QK of D, then (V1, ker(D[V2])) (complement kernel of D - V1) MUST be Strong-P!
        if D.is_independent(V1) and D.is_qk(V1):
            assert K1 == V1
            K2_comp = dag_outward_kernel(D, V2)
            assert D.is_strong_p(V1, K2_comp), "Thm 2.C Independent-FVS QK complement kernel failed Strong-P!"
            indep_fvs_qk += 1
        checked += 1

    print(f"[PASS] Gate 2 (L227 Target 2 Audit): T5^reg Q2A CE (5 QKs, 0 comp-ker, 10 SP); n=4 & W6 OCT-QK CEs confirmed (0 OCT-QKs, ck={g4_ck},{w6_ck}); "
          f"Thms 2.B-2.C verified on {checked}/{checked} Delta^+<=2 SF digraphs (KP-SP={kp_sp}, indep-FVS-QK={indep_fvs_qk})")


# ==============================================================================
# GATE 3: NEW SP-MaxProp / SP-MaxProp2 Soundness & Constructive Strict Lifts
# ==============================================================================

def run_gate3():
    rng = random.Random(22903)
    # 3a. Soundness of SP-MaxProp AND SP-MaxProp2 on 120 adversarial digraphs (0 FP!)
    tested_graphs = 0
    tested_queries = 0
    for idx in range(120):
        n = rng.choice([4, 5, 6, 7])
        mode = idx % 4
        D = gen_adversarial_digraph(rng, n, mode)
        all_sp = all_strong_p_pairs(D)
        # Verify Mutual Maximality Augmentation Lemma on every SP pair (sample up to 20)
        for q1, q2 in all_sp[:20]:
            D.augment_mutually_maximal(q1, q2)
        mm_sp = [(q1, q2) for (q1, q2) in all_sp if D.is_mutually_maximal_sp(q1, q2)]
        ctx = SPContext(D)
        for _ in range(4):
            st = [7] * n
            k = rng.choice([0, 1, 2])
            for v in rng.sample(range(n), k):
                st[v] = rng.choice([1, 2, 4, 3, 5, 6])
            res1 = ctx.sp_prop(st, use_max=True)
            res2 = ctx.sp_prop2(st, use_max=True)
            tested_queries += 1
            for q1, q2 in mm_sp:
                if pair_satisfies_state(q1, q2, st, n):
                    assert res1 is not None and pair_satisfies_state(q1, q2, res1, n), f"SP-MaxProp unsound on {idx}!"
                    assert res2 is not None and pair_satisfies_state(q1, q2, res2, n), f"SP-MaxProp2 unsound on {idx}!"
        tested_graphs += 1

    # 3b. Constructive strict lifts for SVD-SPMaxProp (35, prioritizing strict improvements over SP-Prop!)
    svd_max_lifts = 0
    svd_strict_over_l227 = 0
    while svd_max_lifts < 35:
        D = gen_adversarial_digraph(rng, rng.choice([5, 6]), rng.choice([0, 1, 2]))
        for u in range(D.n):
            ok_max, H, map_v = check_svd(D, u, use_max=True)
            if ok_max:
                ok_old, _, _ = check_svd(D, u, use_max=False)
                if svd_strict_over_l227 < 15 and ok_old:
                    continue
                mm_pairs = [(q1, q2) for (q1, q2) in all_strong_p_pairs(H) if H.is_mutually_maximal_sp(q1, q2)]
                if not mm_pairs:
                    continue
                for q1, q2 in mm_pairs:
                    lifted = lift_svd(D, u, H, map_v, q1, q2)
                    assert lifted is not None and D.is_strong_p(*lifted)
                svd_max_lifts += 1
                if not ok_old:
                    svd_strict_over_l227 += 1
                break

    # 3c. Constructive strict lifts for ArcDel-Repair-SPMaxProp (45, >=25 strictly using Drop-b / Move-b repair!)
    arcdel_rep_lifts = 0
    arcdel_strict_repair = 0
    while arcdel_rep_lifts < 45:
        D = gen_adversarial_digraph(rng, rng.choice([5, 6]), rng.choice([0, 1, 2]))
        found = False
        for a in range(D.n):
            for b in range(D.n):
                ok_rep, H = check_arcdel_repair(D, a, b, use_max=True, allow_repair=True)
                if ok_rep:
                    ok_direct, _ = check_arcdel_repair(D, a, b, use_max=True, allow_repair=False)
                    if arcdel_strict_repair < 25 and ok_direct:
                        continue
                    mm_pairs = [(q1, q2) for (q1, q2) in all_strong_p_pairs(H) if H.is_mutually_maximal_sp(q1, q2)]
                    if not mm_pairs:
                        continue
                    for q1, q2 in mm_pairs:
                        lifted = lift_arcdel_repair(D, a, b, q1, q2)
                        assert lifted is not None and D.is_strong_p(*lifted)
                    arcdel_rep_lifts += 1
                    if not ok_direct:
                        arcdel_strict_repair += 1
                    found = True
                    break
            if found:
                break

    # 3d. Verify the 2 remaining n=6 OriSC escapers (#223 and #363) have explicit linear-time Indep-FVS SP pairs
    E223 = Digraph(6, [(0,1),(1,2),(2,3),(2,4),(3,4),(4,5),(5,0),(5,1)])
    E363 = Digraph(6, [(0,1),(1,2),(1,3),(2,3),(3,4),(3,5),(4,5),(5,0),(5,1)])
    for E in (E223, E363):
        V1 = (1 << 1) | (1 << 4)
        V2 = ((1 << 6) - 1) ^ V1
        assert E.is_independent(V1) and is_acyclic(E, V2) and E.is_qk(V1)
        K2 = dag_outward_kernel(E, V2)
        assert E.is_strong_p(V1, K2)

    print(f"[PASS] Gate 3 (NEW SP-MaxProp & ArcDel-Repair): SP-MaxProp/SP-MaxProp2 soundness {tested_graphs}/{tested_graphs} graphs ({tested_queries} queries, 0 FP); "
          f"SVD-SPMaxProp={svd_max_lifts} ({svd_strict_over_l227} strict over L227), "
          f"ArcDel-Repair={arcdel_rep_lifts} ({arcdel_strict_repair} strict Drop/Move repairs); #223 & #363 Indep-FVS SP verified")


# ==============================================================================
# GATE 4: NEW Minimal-FVS Strong-P Theorems 3.1, 3.2, 3.3
# ==============================================================================

def find_min_fvs(D, rng):
    ordv = list(range(D.n))
    for _ in range(250):
        rng.shuffle(ordv)
        v1 = v2 = 0
        ok = True
        for u in ordv:
            if is_acyclic(D, v2 | (1 << u)):
                v2 |= (1 << u)
            elif is_acyclic(D, v1 | (1 << u)):
                v1 |= (1 << u)
            else:
                ok = False
                break
        if ok:
            moved = True
            while moved:
                moved = False
                for u in ordv:
                    if ((v1 >> u) & 1) and is_acyclic(D, v2 | (1 << u)):
                        v1 ^= (1 << u)
                        v2 |= (1 << u)
                        moved = True
            return v1
    return None


def run_gate4():
    rng = random.Random(22904)
    # 4a. Theorem 3.1 (Universal K2 = ker(D[V2]) QK + 3.5-of-4 invariant) on 100 adversarial 2-dicolorable digraphs
    t31_cnt = 0
    while t31_cnt < 100:
        n = rng.choice([5, 6, 7, 8, 9, 10])
        mode = t31_cnt % 4
        D = gen_adversarial_digraph(rng, n, mode)
        V1 = find_min_fvs(D, rng)
        if V1 is None:
            continue
        allv = (1 << n) - 1
        V2 = allv ^ V1
        K1 = dag_outward_kernel(D, V1)
        K2 = dag_outward_kernel(D, V2)
        assert (K1 & K2) == 0
        assert D.is_independent(K1) and D.is_independent(K2)
        assert (D.nplus_closed(K1) | D.nplus_closed(K2)) == allv
        assert D.is_qk(K2), "Thm 3.1 violation: K2 = ker(D[V2]) is not a QK of D!"
        t31_cnt += 1

    # 4b. Theorem 3.2 (Cross-In-Covered 2-Dicoloring => Unconditional Strong-P) on 40 exact instances
    t32_cnt = 0
    while t32_cnt < 40:
        n = rng.choice([5, 6, 7, 8])
        D = gen_adversarial_digraph(rng, n, t32_cnt % 3)
        allv = (1 << n) - 1
        # Search for a cross-in-covered 2-dicoloring
        found = False
        for _ in range(60):
            V1 = rng.randrange(1, allv)
            V2 = allv ^ V1
            if not (is_acyclic(D, V1) and is_acyclic(D, V2)):
                continue
            ok = True
            for i in range(n):
                if (V1 >> i) & 1:
                    if (D.inn[i] & V2) == 0:
                        ok = False; break
                else:
                    if (D.inn[i] & V1) == 0:
                        ok = False; break
            if ok:
                K1 = dag_outward_kernel(D, V1)
                K2 = dag_outward_kernel(D, V2)
                assert D.is_strong_p(K1, K2), "Thm 3.2 violation!"
                t32_cnt += 1
                found = True
                break

    # 4c. Theorem 3.3 (Fixed-K2 Residual-Kernel Augmentation K1* = K1 U ker(D[W])) on 100 exact instances
    # Verify BOTH universal 3.5-of-4 preservation AND the sufficient condition (every w in V2 \ (N+2[K1] U W) has in-neighbor in W)
    t33_cnt = 0
    t33_oneway_cnt = 0
    while t33_cnt < 100:
        n = rng.choice([6, 7, 8, 9, 10])
        D = gen_adversarial_digraph(rng, n, 1 if t33_cnt < 60 else rng.choice([0, 2, 3]))
        V1 = find_min_fvs(D, rng)
        if V1 is None:
            continue
        allv = (1 << n) - 1
        V2 = allv ^ V1
        K1 = dag_outward_kernel(D, V1)
        K2 = dag_outward_kernel(D, V2)
        adjK1 = K1
        for i in range(n):
            if (K1 >> i) & 1:
                adjK1 |= D.out[i] | D.inn[i]
        W = V2 & ~K2 & ~adjK1
        KW = dag_outward_kernel(D, W)
        K1_star = K1 | KW
        # Universal 3.5-of-4 invariant
        assert (K1_star & K2) == 0
        assert D.is_independent(K1_star) and D.is_independent(K2)
        assert (D.nplus_closed(K1_star) | D.nplus_closed(K2)) == allv
        assert D.is_qk(K2)
        # Check Theorem 3.3 exact sufficient condition:
        # every w in V2 \ (N+2[K1] U W) has an in-neighbor in W
        r2_K1 = D.nplus2_closed(K1)
        rem = V2 & ~(r2_K1 | W)
        suff = True
        for w in range(n):
            if (rem >> w) & 1:
                if (D.inn[w] & W) == 0:
                    suff = False
                    break
        if suff:
            assert D.is_strong_p(K1_star, K2), "Thm 3.3 sufficient condition failed!"
            t33_cnt += 1
            # Also check stronger One-Way-Free corollary: N-(K1) cap V2 subset N+(K1)
            nminus_K1 = 0
            for i in range(n):
                if (K1 >> i) & 1:
                    nminus_K1 |= D.inn[i]
            if ((nminus_K1 & V2) & ~D.nplus_closed(K1)) == 0:
                t33_oneway_cnt += 1

    print(f"[PASS] Gate 4 (NEW Minimal-FVS Thms 3.1-3.3): Thm 3.1 universal K2 QK ({t31_cnt}/100); "
          f"Thm 3.2 Cross-In-Covered 2-Dicol SP ({t32_cnt}/40); Thm 3.3 Residual-Kernel Aug SP ({t33_cnt}/100, {t33_oneway_cnt} One-Way-Free)")


if __name__ == "__main__":
    run_gate1()
    run_gate2()
    run_gate3()
    run_gate4()
    print("ALL 4 VERIFICATION GATES PASSED (0 failures).")
