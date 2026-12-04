#!/usr/bin/env python3
"""
Exact rational (Fraction) Simplex LP solver for Fractional Handshaking (FH1)+(FH2)
with independent primal and dual Strong Duality verification.
Zero external dependencies.
"""
from fractions import Fraction
import random
import time


class Digraph:
    def __init__(self, n, edges=()):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        for u, v in edges:
            if u != v:
                self.out[u] |= 1 << v
                self.inn[v] |= 1 << u

    def closed_out_mask(self, mask):
        res = mask
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            res |= self.out[u]
            m ^= lsb
        return res

    def maximal_qk_neighborhoods(self):
        """Return list of (N1_mask, Q_mask) for all inclusion-maximal QK closed out-neighborhoods."""
        all_mask = (1 << self.n) - 1
        adj = [self.out[i] | self.inn[i] for i in range(self.n)]
        raw = []

        def dfs(start, q_mask, forbid, n1_mask):
            if q_mask and self.closed_out_mask(n1_mask) == all_mask:
                raw.append((n1_mask, q_mask))
            for v in range(start, self.n):
                if not ((forbid >> v) & 1):
                    dfs(v + 1, q_mask | (1 << v), forbid | adj[v] | (1 << v), n1_mask | (1 << v) | self.out[v])

        dfs(0, 0, 0, 0)
        raw.sort(key=lambda p: -p[0].bit_count())
        maximal = []
        seen = set()
        for n1, q in raw:
            if n1 in seen:
                continue
            if any((n1 & m_n1) == n1 for m_n1, _ in maximal):
                continue
            seen.add(n1)
            maximal.append((n1, q))
        return maximal


def solve_dh_exact(D, maximal=None):
    """Exact backtracking solver for Deterministic Handshaking (H1)+(H2)."""
    if maximal is None:
        maximal = D.maximal_qk_neighborhoods()
    n = D.n
    cand = [[i for i, (n1, _) in enumerate(maximal) if (n1 >> x) & 1] for x in range(n)]
    if any(not c for c in cand):
        return None
    order = sorted(range(n), key=lambda x: len(cand[x]))
    assign = [-1] * n

    def bt(pos):
        if pos == n:
            return True
        x = order[pos]
        for qi in cand[x]:
            n1x = maximal[qi][0]
            ok = True
            for p2 in range(pos):
                y = order[p2]
                if not (((n1x >> y) & 1) or ((maximal[assign[y]][0] >> x) & 1)):
                    ok = False
                    break
            if ok:
                assign[x] = qi
                if bt(pos + 1):
                    return True
        assign[x] = -1
        return False

    if bt(0):
        return [maximal[assign[x]][1] for x in range(n)]
    return None


def solve_fh_exact_lp(D, maximal=None):
    """
    Exact rational (Fraction) single-phase Simplex solver for Fractional Handshaking:
      maximize t
      s.t.  sum_{M in M_x} mu_{x, M} = 1                       (x = 0..n-1)
            sum_{M in M_x: y in M} mu_{x,M}
          + sum_{M in M_y: x in M} mu_{y,M} - t - s_{xy} = 0   (0 <= x < y < n)
            mu_{x,M} >= 0, t >= 0, s_{xy} >= 0.

    Independently verifies primal feasibility, dual feasibility, and strong duality!
    """
    if maximal is None:
        maximal = D.maximal_qk_neighborhoods()
    n = D.n
    Mx = [[i for i, (n1, _) in enumerate(maximal) if (n1 >> x) & 1] for x in range(n)]
    for x in range(n):
        assert Mx[x], f"No QK covers vertex {x} (violates CL 1-domination!)"

    pairs = [(x, y) for x in range(n) for y in range(x + 1, n)]
    E = len(pairs)

    var_col = {}
    col_info = [("t", None, None)]
    for x in range(n):
        for k, qi in enumerate(Mx[x]):
            var_col[(x, k)] = len(col_info)
            col_info.append(("mu", x, qi))
    slack_start = len(col_info)
    for e, (x, y) in enumerate(pairs):
        col_info.append(("s", x, y))
    num_vars = len(col_info)
    rhs_col = num_vars

    num_rows = n + E
    tab = [[Fraction(0) for _ in range(num_vars + 1)] for _ in range(num_rows + 1)]
    basis = [-1] * num_rows

    for x in range(n):
        for k in range(len(Mx[x])):
            tab[x][var_col[(x, k)]] = Fraction(1)
        tab[x][rhs_col] = Fraction(1)
        basis[x] = var_col[(x, 0)]

    for e, (x, y) in enumerate(pairs):
        r = n + e
        tab[r][0] = Fraction(1)
        tab[r][slack_start + e] = Fraction(1)
        basis[r] = slack_start + e

        a_x0 = 1 if ((maximal[Mx[x][0]][0] >> y) & 1) else 0
        a_y0 = 1 if ((maximal[Mx[y][0]][0] >> x) & 1) else 0

        for k, qi in enumerate(Mx[x]):
            a = 1 if ((maximal[qi][0] >> y) & 1) else 0
            if k > 0:
                tab[r][var_col[(x, k)]] = Fraction(a_x0 - a)
        for k, qi in enumerate(Mx[y]):
            a = 1 if ((maximal[qi][0] >> x) & 1) else 0
            if k > 0:
                tab[r][var_col[(y, k)]] = Fraction(a_y0 - a)
        tab[r][rhs_col] = Fraction(a_x0 + a_y0)

    tab[num_rows][0] = Fraction(-1)

    pivots = 0
    while True:
        piv_c = -1
        obj_row = tab[num_rows]
        for c in range(num_vars):
            if obj_row[c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break

        piv_r = -1
        best_ratio = None
        for r in range(num_rows):
            a = tab[r][piv_c]
            if a > 0:
                ratio = tab[r][rhs_col] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[piv_r]):
                    best_ratio = ratio
                    piv_r = r
        assert piv_r != -1, "Unbounded LP (impossible since t <= 2)"

        pv = tab[piv_r][piv_c]
        prow = tab[piv_r]
        if pv != 1:
            for c in range(num_vars + 1):
                if prow[c] != 0:
                    prow[c] /= pv
        for r in range(num_rows + 1):
            if r == piv_r:
                continue
            f = tab[r][piv_c]
            if f != 0:
                rrow = tab[r]
                for c in range(num_vars + 1):
                    if prow[c] != 0:
                        rrow[c] -= f * prow[c]
        basis[piv_r] = piv_c
        pivots += 1

    vals = [Fraction(0)] * num_vars
    for r in range(num_rows):
        vals[basis[r]] = tab[r][rhs_col]

    t_star = vals[0]
    dists = [[] for _ in range(n)]
    for x in range(n):
        for k, qi in enumerate(Mx[x]):
            p = vals[var_col[(x, k)]]
            if p > 0:
                dists[x].append((p, maximal[qi][1], maximal[qi][0]))

    dual_W = {}
    for e, (x, y) in enumerate(pairs):
        dual_W[(x, y)] = tab[num_rows][slack_start + e]

    # --- INDEPENDENT PRIMAL & DUAL VERIFICATION ---
    cov = [[Fraction(0)] * n for _ in range(n)]
    for x in range(n):
        total = Fraction(0)
        for p, q_mask, n1_mask in dists[x]:
            assert p > 0
            assert (n1_mask >> x) & 1, f"(FH1) violated at x={x}"
            assert D.closed_out_mask(q_mask) == n1_mask
            assert D.closed_out_mask(n1_mask) == (1 << n) - 1
            total += p
            for y in range(n):
                if (n1_mask >> y) & 1:
                    cov[x][y] += p
        assert total == Fraction(1), f"Distribution at x={x} sums to {total}"

    primal_min = min(cov[x][y] + cov[y][x] for x, y in pairs) if pairs else Fraction(1)
    assert primal_min == t_star, f"Primal min {primal_min} != t* {t_star}"

    for (x, y), w in dual_W.items():
        assert w >= 0, f"Negative dual weight W[{x},{y}] = {w}"
    w_sum = sum(dual_W.values(), Fraction(0))
    assert w_sum == Fraction(1), f"Dual weights sum to {w_sum} != 1"

    dual_lambda = []
    for x in range(n):
        best_x = Fraction(0)
        for qi in Mx[x]:
            n1 = maximal[qi][0]
            s = Fraction(0)
            for y in range(n):
                if y != x and ((n1 >> y) & 1):
                    s += dual_W[(x, y) if x < y else (y, x)]
            if s > best_x:
                best_x = s
        dual_lambda.append(best_x)
    dual_obj = sum(dual_lambda, Fraction(0))
    assert dual_obj == t_star, f"Strong duality mismatch: primal={t_star}, dual={dual_obj}"

    return {
        "val": t_star,
        "dists": [[(p, q) for p, q, _ in dists[x]] for x in range(n)],
        "dual_W": dual_W,
        "dual_lambda": dual_lambda,
        "pivots": pivots,
    }


def make_circulant(n, jumps):
    edges = [(i, (i + d) % n) for i in range(n) for d in jumps]
    return Digraph(n, edges)


def build_H10():
    edges = []
    for b in [1, 2, 3]: edges.append((0, b))
    edges += [(1, 2), (2, 3), (3, 1)]
    for a in [4, 5, 6]: edges.append((a, 0))
    edges += [(4, 5), (5, 6), (6, 4)]
    edges += [(7, 8), (8, 9), (9, 7)]
    for b in [1, 2, 3]:
        for c in [7, 8, 9]:
            edges.append((b, c))
    edges += [(7, 4), (8, 5), (9, 6)]
    return Digraph(10, edges)


def make_petersen_edges():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((i, i + 5))
        edges.append((i + 5, ((i + 2) % 5) + 5))
    return edges


def make_k_multipartite_edges(parts):
    edges = []
    offsets = [0]
    for p in parts:
        offsets.append(offsets[-1] + p)
    for i in range(len(parts)):
        for j in range(i + 1, len(parts)):
            for u in range(offsets[i], offsets[i + 1]):
                for v in range(offsets[j], offsets[j + 1]):
                    edges.append((u, v))
    return offsets[-1], edges


def main():
    named = [
        ("C7(1,2)", make_circulant(7, [1, 2])),
        ("Paley_7", make_circulant(7, [1, 2, 4])),
        ("C9(1,4)", make_circulant(9, [1, 4])),
        ("H10 (alpha=2, blocked)", build_H10()),
        ("C11(1,3,4,5)", make_circulant(11, [1, 3, 4, 5])),
    ]

    print("=== Exact Rational LP (Primal + Dual Strong Duality) on Named Digraphs ===")
    for name, D in named:
        t0 = time.time()
        mx = D.maximal_qk_neighborhoods()
        dh = solve_dh_exact(D, mx)
        res = solve_fh_exact_lp(D, mx)
        dt = time.time() - t0
        supp_W = sum(1 for w in res["dual_W"].values() if w > 0)
        print(f"{name:24s} | n={D.n:2d} | |M|={len(mx):3d} | DH={'PASS' if dh else 'FAIL'} "
              f"| val_FH={str(res['val']):>8s} ({float(res['val']):.6f}) "
              f"| |supp(W*)|={supp_W:2d} | pivots={res['pivots']:3d} | {dt:.2f}s [PRIMAL=DUAL VERIFIED]")

    rng = random.Random(20261204)
    print("\n=== Exact Rational LP on Sampled Orientations of K_{2,2,2,2}, K_{2,2,2,2,1}, Petersen ===")
    families = [
        ("K_{2,2,2,2}", *make_k_multipartite_edges([2, 2, 2, 2]), 5),
        ("K_{2,2,2,2,1}", *make_k_multipartite_edges([2, 2, 2, 2, 1]), 5),
        ("Petersen", 10, make_petersen_edges(), 5),
    ]
    for label, n, base_edges, count in families:
        min_val = None
        all_dh = True
        for _ in range(count):
            edges = [(u, v) if rng.random() < 0.5 else (v, u) for u, v in base_edges]
            D = Digraph(n, edges)
            mx = D.maximal_qk_neighborhoods()
            dh = solve_dh_exact(D, mx)
            if dh is None:
                all_dh = False
            res = solve_fh_exact_lp(D, mx)
            if min_val is None or res["val"] < min_val:
                min_val = res["val"]
        print(f"{label:16s} ({count} random orientations): all_DH={all_dh}, min exact val_FH = {min_val} ({float(min_val):.6f}) [PRIMAL=DUAL VERIFIED]")

    C18 = make_circulant(18, [1, 3, 4, 7])
    mx18 = C18.maximal_qk_neighborhoods()
    dh18 = solve_dh_exact(C18, mx18)
    assert dh18 is not None
    print(f"\nC18(1,3,4,7) (n=18, |M|={len(mx18)}): exact DH = PASS (implies exact FH >= 1)")


if __name__ == "__main__":
    main()
