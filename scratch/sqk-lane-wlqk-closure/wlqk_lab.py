#!/usr/bin/env python3
"""
Exact Weighted LQK (WLQK) experimental laboratory.
"""

from __future__ import annotations
import random
from typing import List, Optional, Sequence, Tuple


class Digraph:
    """Bitmask-backed loopless digraph on vertices 0..n-1."""

    def __init__(self, n: int, arcs: Sequence[Tuple[int, int]] = ()):
        self.n = n
        self.out_mask = [0] * n
        self.in_mask = [0] * n
        for u, v in arcs:
            if u == v:
                raise ValueError("Loopless digraph cannot have self-loop")
            self.out_mask[u] |= (1 << v)
            self.in_mask[v] |= (1 << u)
        self.all_mask = (1 << n) - 1

    def arcs(self) -> List[Tuple[int, int]]:
        res = []
        for u in range(self.n):
            m = self.out_mask[u]
            for v in range(self.n):
                if (m >> v) & 1:
                    res.append((u, v))
        return res

    def has_arc(self, u: int, v: int) -> bool:
        return bool((self.out_mask[u] >> v) & 1)

    def add_arc(self, u: int, v: int) -> "Digraph":
        assert u != v
        g = Digraph(self.n)
        g.out_mask = self.out_mask[:]
        g.in_mask = self.in_mask[:]
        g.out_mask[u] |= (1 << v)
        g.in_mask[v] |= (1 << u)
        return g

    def induced(self, mask: int) -> Tuple["Digraph", List[int]]:
        verts = [v for v in range(self.n) if (mask >> v) & 1]
        idx = {v: i for i, v in enumerate(verts)}
        arcs = []
        for u in verts:
            for v in verts:
                if (self.out_mask[u] >> v) & 1:
                    arcs.append((idx[u], idx[v]))
        return Digraph(len(verts), arcs), verts

    def closed_out(self, s_mask: int) -> int:
        res = s_mask
        m = s_mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            res |= self.out_mask[u]
            m ^= lsb
        return res

    def reach2(self, s_mask: int) -> int:
        n1 = self.closed_out(s_mask)
        return self.closed_out(n1)

    def is_independent(self, s_mask: int) -> bool:
        m = s_mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if self.out_mask[u] & s_mask:
                return False
            m ^= lsb
        return True

    def is_qk(self, s_mask: int) -> bool:
        return self.is_independent(s_mask) and self.reach2(s_mask) == self.all_mask

    def is_kernel(self, s_mask: int) -> bool:
        return self.is_independent(s_mask) and self.closed_out(s_mask) == self.all_mask

    def all_qks(self) -> List[int]:
        """Enumerate all quasi-kernels via branch-and-bound on independent sets."""
        adj = [self.out_mask[u] | self.in_mask[u] for u in range(self.n)]
        cover2_by = [0] * self.n
        for u in range(self.n):
            r2 = self.reach2(1 << u)
            for v in range(self.n):
                if (r2 >> v) & 1:
                    cover2_by[v] |= (1 << u)

        qks: List[int] = []

        def dfs(cur: int, avail: int, r2: int) -> None:
            if r2 == self.all_mask:
                qks.append(cur)
            uncov = self.all_mask ^ r2
            if uncov:
                best_v = -1
                best_cnt = self.n + 1
                m = uncov
                while m:
                    lsb = m & -m
                    v = lsb.bit_length() - 1
                    cands = avail & cover2_by[v]
                    if cands == 0:
                        return
                    cnt = cands.bit_count()
                    if cnt < best_cnt:
                        best_cnt = cnt
                        best_v = v
                    m ^= lsb
                cands = avail & cover2_by[best_v]
                rem_avail = avail
                while cands:
                    lsb = cands & -cands
                    u = lsb.bit_length() - 1
                    cands ^= lsb
                    rem_avail ^= lsb
                    new_avail = rem_avail & ~adj[u]
                    new_r2 = r2 | self.reach2(1 << u)
                    dfs(cur | lsb, new_avail, new_r2)
            else:
                rem_avail = avail
                while rem_avail:
                    lsb = rem_avail & -rem_avail
                    u = lsb.bit_length() - 1
                    rem_avail ^= lsb
                    dfs(cur | lsb, rem_avail & ~adj[u], r2)

        dfs(0, self.all_mask, 0)
        return qks

    def in_domination_pairs(self) -> List[Tuple[int, int]]:
        """Return all pairs (w, v) with w -> v and N^-(w) subseteq N^-(v)."""
        res = []
        for w in range(self.n):
            for v in range(self.n):
                if w != v and self.has_arc(w, v):
                    if (self.in_mask[w] & ~self.in_mask[v]) == 0:
                        res.append((w, v))
        return res

    def non_neighbors(self, s_mask: int) -> int:
        """Vertices outside s_mask with no arc to or from s_mask."""
        adj_s = s_mask
        m = s_mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            adj_s |= self.out_mask[u] | self.in_mask[u]
            m ^= lsb
        return self.all_mask & ~adj_s

    def is_acyclic(self, mask: Optional[int] = None) -> bool:
        if mask is None:
            mask = self.all_mask
        rem = mask
        while rem:
            found = False
            m = rem
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                if (self.out_mask[u] & rem) == 0:
                    rem ^= lsb
                    found = True
                m ^= lsb
            if not found:
                return False
        return True

    def unique_kernel_acyclic(self, mask: int) -> int:
        """Compute the unique 1-kernel of an acyclic induced subdigraph."""
        rem = mask
        ker = 0
        while rem:
            found = False
            m = rem
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                if (self.in_mask[u] & rem) == 0:
                    ker |= lsb
                    rem &= ~(lsb | self.out_mask[u])
                    found = True
                    break
                m ^= lsb
            if not found:
                raise ValueError("Induced subdigraph is not acyclic")
        return ker


def solve_wlqk_lp(n: int, cover_masks: Sequence[int]) -> Tuple[float, List[float], List[float]]:
    """
    Solve the minimax LP:
        max t
        s.t. sum_j mu_j = 1, mu_j >= 0,
             sum_{j : i in cover_masks[j]} mu_j >= t  for i = 0..n-1.
    """
    uniq = sorted(set(cover_masks), key=lambda m: -m.bit_count())
    maximal: List[int] = []
    for m in uniq:
        if not any((m & M) == m for M in maximal):
            maximal.append(m)

    union_all = 0
    for m in maximal:
        union_all |= m
    for i in range(n):
        if not ((union_all >> i) & 1):
            w = [0.0] * n
            w[i] = 1.0
            return 0.0, [], w

    m = len(maximal)
    cols = n + m + 1
    tab = [[0.0] * cols for _ in range(m + 1)]
    for r, mask in enumerate(maximal):
        for i in range(n):
            if (mask >> i) & 1:
                tab[r][i] = 1.0
        tab[r][n + r] = 1.0
        tab[r][-1] = 1.0
    for i in range(n):
        tab[m][i] = -1.0

    basis = [n + r for r in range(m)]
    EPS = 1e-11

    for _ in range(10000):
        enter = -1
        for c in range(n + m):
            if tab[m][c] < -EPS:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = float("inf")
        for r in range(m):
            a = tab[r][enter]
            if a > EPS:
                ratio = tab[r][-1] / a
                if ratio < best_ratio - EPS or (
                    abs(ratio - best_ratio) <= EPS and (leave == -1 or basis[r] < basis[leave])
                ):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            raise RuntimeError("Unbounded LP")
        piv = tab[leave][enter]
        row_l = tab[leave]
        for c in range(cols):
            row_l[c] /= piv
        for r in range(m + 1):
            if r == leave:
                continue
            factor = tab[r][enter]
            if abs(factor) > EPS:
                row_r = tab[r]
                for c in range(cols):
                    row_r[c] -= factor * row_l[c]
        basis[leave] = enter

    opt = tab[m][-1]
    t_star = 1.0 / opt if opt > 0 else 0.0
    y = [0.0] * n
    for r, b in enumerate(basis):
        if b < n:
            y[b] = max(0.0, tab[r][-1])
    s_y = sum(y)
    if s_y > 0:
        y = [v / s_y for v in y]
    x = [max(0.0, tab[m][n + r]) for r in range(m)]
    s_x = sum(x)
    mu = [v / s_x for v in x] if s_x > 0 else []
    return t_star, mu, y


def directed_cycle(k: int) -> Digraph:
    return Digraph(k, [(i, (i + 1) % k) for i in range(k)])


def circulant(n: int, steps: Sequence[int]) -> Digraph:
    arcs = [(i, (i + s) % n) for i in range(n) for s in steps]
    return Digraph(n, arcs)


def add_private_sinks(g: Digraph, k_per_v: int) -> Digraph:
    arcs = g.arcs()
    nxt = g.n
    for v in range(g.n):
        for _ in range(k_per_v):
            arcs.append((v, nxt))
            nxt += 1
    return Digraph(nxt, arcs)


def random_oriented(n: int, p: float, rng: random.Random) -> Digraph:
    arcs = []
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < p:
                if rng.random() < 0.5:
                    arcs.append((u, v))
                else:
                    arcs.append((v, u))
    return Digraph(n, arcs)


def verify_family_wlqk(g: Digraph, qks: Sequence[int]) -> Tuple[float, List[float]]:
    covers = [g.closed_out(q) for q in qks]
    t, _, w = solve_wlqk_lp(g.n, covers)
    return t, w


def main() -> None:
    print("=== Sanity check on LP solver ===")
    for name, g in [
        ("C3", directed_cycle(3)),
        ("C5", directed_cycle(5)),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C3+1sink", add_private_sinks(directed_cycle(3), 1)),
    ]:
        qks = g.all_qks()
        t, _ = verify_family_wlqk(g, qks)
        print(f"  {name}: n={g.n}, |QKs|={len(qks)}, WLQK val={t:.6f}")

    print("\n=== Test C1b: Restricted family F1(D) = { {v} U Q' : Q' is a QK of D[M(v)] } ===")
    rng = random.Random(42)
    c1b_fails = 0
    for trial in range(400):
        n = rng.randint(5, 9)
        p = rng.uniform(0.25, 0.75)
        g = random_oriented(n, p, rng)
        f1 = set()
        for v in range(g.n):
            mv = g.non_neighbors(1 << v)
            sub, verts = g.induced(mv)
            for q_sub in sub.all_qks():
                q_orig = 1 << v
                for i, orig_u in enumerate(verts):
                    if (q_sub >> i) & 1:
                        q_orig |= (1 << orig_u)
                if g.is_qk(q_orig):
                    f1.add(q_orig)
        t_f1, w = verify_family_wlqk(g, list(f1))
        if t_f1 < 0.5 - 1e-7:
            c1b_fails += 1
            if c1b_fails <= 3:
                t_all, _ = verify_family_wlqk(g, g.all_qks())
                print(
                    f"  C1b FAIL (trial {trial}): n={g.n}, arcs={g.arcs()}, "
                    f"val(F1)={t_f1:.6f}, val(all)={t_all:.6f}, w={[round(x,3) for x in w]}"
                )
    print(f"  Total C1b failures out of 400 random oriented graphs: {c1b_fails}")

    print("\n=== Test B1: Strong safe arc additions on in-domination-free, sink-free digraphs ===")
    no_strong_safe = 0
    tested_reduced = 0
    for trial in range(600):
        n = rng.randint(5, 8)
        p = rng.uniform(0.3, 0.75)
        g = random_oriented(n, p, rng)
        if any(g.out_mask[v] == 0 for v in range(g.n)):
            continue
        if g.in_domination_pairs():
            continue
        missing = [
            (u, v)
            for u in range(g.n)
            for v in range(g.n)
            if u != v and not g.has_arc(u, v) and not g.has_arc(v, u)
        ]
        if not missing:
            continue
        tested_reduced += 1
        qks_d = g.all_qks()
        covers_d = [g.closed_out(q) for q in qks_d]
        found_strong_safe = False
        for u, v in missing:
            g2 = g.add_arc(u, v)
            qks_d2 = g2.all_qks()
            ok = True
            for q2 in qks_d2:
                cov2 = g2.closed_out(q2)
                if not any((cov & cov2) == cov2 for cov in covers_d):
                    ok = False
                    break
            if ok:
                found_strong_safe = True
                break
        if not found_strong_safe:
            no_strong_safe += 1
            if no_strong_safe <= 3:
                print(
                    f"  NO strongly-safe non-edge arc! n={g.n}, |E|={len(g.arcs())}, "
                    f"arcs={g.arcs()}"
                )
    print(f"  Reduced non-semicomplete tested: {tested_reduced}, with NO strongly-safe non-edge arc: {no_strong_safe}")


if __name__ == "__main__":
    main()
