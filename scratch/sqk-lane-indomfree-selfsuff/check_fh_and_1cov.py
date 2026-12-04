from fractions import Fraction
from analyze_ce import exact_simplex_max, cases

def solve_fh_exact(n, arcs, restrict_1cov=False):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v)
        inn[v].add(u)
    sym = [out[i] | inn[i] | {i} for i in range(n)]
    qks = []
    def dfs(idx, cur):
        p1 = set(cur)
        for u in cur: p1 |= out[u]
        p2 = set(p1)
        for u in p1: p2 |= out[u]
        if len(p2) == n:
            qks.append(frozenset(cur))
        for v in range(idx, n):
            if all(v not in sym[u] for u in cur):
                cur.append(v)
                dfs(v + 1, cur)
                cur.pop()
    dfs(0, [])
    qk_np1 = [set(Q) | set().union(*(out[u] for u in Q)) for Q in qks]

    # Build family F_x for each x
    Fx = []
    for x in range(n):
        npx = out[x] | {x}
        if restrict_1cov:
            cand = [i for i in range(len(qks)) if npx.issubset(qk_np1[i])]
        else:
            cand = [i for i in range(len(qks)) if x in qk_np1[i]]
        # Deduplicate by N+[Q]
        seen = set()
        dedup = []
        for i in cand:
            key = frozenset(qk_np1[i])
            if key not in seen:
                seen.add(key)
                dedup.append(qk_np1[i])
        if not dedup:
            return Fraction(0)
        Fx.append(dedup)

    # Dual LP for val_FH:
    # Primal: max v s.t. sum_{Q in F_x} mu_{x,Q} = 1, and for each unordered {x,y}:
    #   sum_{Q in F_x: y in N+[Q]} mu_{x,Q} + sum_{Q in F_y: x in N+[Q]} mu_{y,Q} >= v.
    # Equivalently, Dual: min sum_{x} s_x s.t. for each x, Q in F_x: s_x >= sum_{y in N+[Q]\{x}} W_{xy},
    # with W_{xy} >= 0, sum_{x<y} W_{xy} = 1.
    # Actually to use exact_simplex_max (A x <= b, x >= 0), let's solve:
    # Primal in scaled form: min sum_{x,Q} z_{x,Q} ? No, each x has sum_Q mu_{x,Q} = 1!
    # Instead, Dual in max form:
    # max sum_{x<y} W_{xy} s.t. for each x, Q in F_x: sum_{y in N+[Q]\{x}} W_{xy} <= s_x,
    # and sum_x s_x <= 1, W_{xy} >= 0, s_x >= 0!
    # Then val_FH = 1 / (max sum W_{xy})!!
    # Wait: let's verify that!
    # If W, s satisfy sum_{y in N+[Q]\{x}} W_{xy} <= s_x and sum_x s_x <= 1, then
    # sum_x max_{Q in F_x} W(x, N+[Q]\{x}) <= sum_x s_x <= 1, so
    # (sum_x max_{Q in F_x} W(x, N+[Q]\{x})) / (sum_{x<y} W_{xy}) <= 1 / (sum_{x<y} W_{xy}).
    # Minimizing that ratio is EXACTLY maximizing sum_{x<y} W_{xy} subject to sum_x s_x <= 1!
    pairs = [(x, y) for x in range(n) for y in range(x + 1, n)]
    p_idx = {p: i for i, p in enumerate(pairs)}
    num_p = len(pairs)
    num_vars = num_p + n  # W_{xy} (0..num_p-1), s_x (num_p..num_p+n-1)
    c = [Fraction(1)] * num_p + [Fraction(0)] * n
    A = []
    b = []
    # sum_x s_x <= 1
    row = [Fraction(0)] * num_vars
    for x in range(n):
        row[num_p + x] = Fraction(1)
    A.append(row)
    b.append(Fraction(1))
    # For each x, each Q in F_x: sum_{y in N+[Q]\{x}} W_{xy} - s_x <= 0
    for x in range(n):
        for npq in Fx[x]:
            row = [Fraction(0)] * num_vars
            for y in npq:
                if y != x:
                    pair = (x, y) if x < y else (y, x)
                    row[p_idx[pair]] = Fraction(1)
            row[num_p + x] = Fraction(-1)
            A.append(row)
            b.append(Fraction(0))
    opt, _ = exact_simplex_max(c, A, b)
    return Fraction(1) / opt

for name, n, arcs in cases:
    v_full = solve_fh_exact(n, arcs, restrict_1cov=False)
    v_1cov = solve_fh_exact(n, arcs, restrict_1cov=True)
    print(f"{name:28s}: val_FH(Q_1) = {v_full} ({float(v_full):.4f}),  val_FH(Q_1cov) = {v_1cov} ({float(v_1cov):.4f})")
