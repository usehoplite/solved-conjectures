from fractions import Fraction

# Verify that on MIS(D_15) = MIS_QK(D_15), p* = (1/9) on Q_0..Q_8 is the UNIQUE Nash equilibrium
# for a wide class of natural skew-symmetric games, all giving coverage 4/9 < 1/2 at v!

names = ['v'] + [f'u{i}' for i in range(4)] + [f'a{i}' for i in range(5)] + [f'b{i}' for i in range(5)]
idx = {nm: i for i, nm in enumerate(names)}
n = 15
arcs = set()
def add(x, y): arcs.add((idx[x], idx[y]))

for i in range(5): add('v', f'a{i}')
for i in range(4):
    add(f'u{i}', 'v')
    for k in range(5): add(f'u{i}', f'b{k}')
for x, y in [('u0','u1'), ('u0','u2'), ('u1','u2'), ('u1','u3'), ('u2','u3'), ('u3','u0')]:
    add(x, y)
u_beats = {0: {0, 1}, 1: {2, 3}, 2: {4, 0, 1}, 3: {2, 3, 4}}
for i in range(4):
    for k in range(5):
        if k in u_beats[i]: add(f'u{i}', f'a{k}')
        else: add(f'a{k}', f'u{i}')
for k in range(5):
    for step in (1, 2):
        l = (k + step) % 5
        add(f'a{k}', f'a{l}'); add(f'b{k}', f'b{l}')
        add(f'a{k}', f'b{l}'); add(f'b{k}', f'a{l}')

out = [set() for _ in range(n)]
inn = [set() for _ in range(n)]
adj = [0] * n
for u, v in arcs:
    out[u].add(v); inn[v].add(u)
    adj[u] |= (1 << v); adj[v] |= (1 << u)

def closed_out(S):
    r = set(S)
    for u in S: r |= out[u]
    return r

def two_out(S): return closed_out(closed_out(S))

indep = []
def dfs(i, cur, forb):
    if cur: indep.append(frozenset(cur))
    for v in range(i, n):
        if not ((forb >> v) & 1):
            dfs(v + 1, cur + [v], forb | adj[v] | (1 << v))
dfs(0, [], 0)
mis = [S for S in indep if all(not (S < T) for T in indep)]
qks = [S for S in indep if len(two_out(S)) == n]
assert all(S in qks for S in mis), "All MIS of D_15 are QKs!"

Q_supp = [frozenset({idx[f'u{i}']}) for i in range(4)] + [frozenset({idx[f'a{k}'], idx[f'b{k}']}) for k in range(5)]
p = {Q: Fraction(1, 9) for Q in Q_supp}

def sgn(x): return 1 if x > 0 else (-1 if x < 0 else 0)

def eval_game(gname, I, J):
    NpI, NpJ = closed_out(I), closed_out(J)
    outI, outJ = NpI - I, NpJ - J
    if gname == "subset_cov":
        return Fraction((1 if J <= NpI else 0) - (1 if I <= NpJ else 0))
    if gname == "hit_any":
        return Fraction((1 if (NpI & J) else 0) - (1 if (NpJ & I) else 0))
    if gname == "hit_strict":
        return Fraction((1 if (outI & J) else 0) - (1 if (outJ & I) else 0))
    if gname == "excl_hit":
        return Fraction((1 if (outI & (J - I)) else 0) - (1 if (outJ & (I - J)) else 0))
    if gname == "hit_frac":
        return Fraction(len(NpI & J), len(J)) - Fraction(len(NpJ & I), len(I))
    if gname == "hit_frac_sign":
        return Fraction(sgn(Fraction(len(NpI & J), len(J)) - Fraction(len(NpJ & I), len(I))))
    if gname == "hit_sign":
        return Fraction(sgn(len(NpI & J) - len(NpJ & I)))
    if gname == "arc_balance_sign":
        s = sum(len(out[u] & J) - len(inn[u] & J) for u in I)
        return Fraction(sgn(s))
    if gname == "arc_balance_norm":
        s = sum(len(out[u] & J) - len(inn[u] & J) for u in I)
        return Fraction(s, len(I) * len(J))
    if gname == "subset_or_hit":
        ic, jc = (J <= NpI), (I <= NpJ)
        if ic and not jc: return Fraction(1)
        if jc and not ic: return Fraction(-1)
        ih, jh = bool(NpI & J), bool(NpJ & I)
        if ih and not jh: return Fraction(1)
        if jh and not ih: return Fraction(-1)
        return Fraction(0)
    if gname == "strong_hit":
        a = bool(NpI & J) and not bool(outJ & I)
        b = bool(NpJ & I) and not bool(outI & J)
        return Fraction((1 if a else 0) - (1 if b else 0))
    if gname == "2cov_lex_subset":
        N2I, N2J = two_out(I), two_out(J)
        return Fraction(10 * ((1 if J <= N2I else 0) - (1 if I <= N2J else 0)) + ((1 if J <= NpI else 0) - (1 if I <= NpJ else 0)))
    raise ValueError(gname)

games = [
    "subset_cov", "hit_any", "hit_strict", "excl_hit", "hit_frac",
    "hit_frac_sign", "hit_sign", "arc_balance_sign", "arc_balance_norm",
    "subset_or_hit", "strong_hit", "2cov_lex_subset"
]
print(f"Checking {len(games)} skew-symmetric games on MIS(D_15) = MIS_QK(D_15) (|MIS|={len(mis)}):")
for g in games:
    # Check payoff of p against every J in MIS(D_15)
    on_supp = [sum(w * eval_game(g, I, J) for I, w in p.items()) for J in Q_supp]
    off_supp = [sum(w * eval_game(g, I, J) for I, w in p.items()) for J in mis if J not in p]
    is_ne = all(x == 0 for x in on_supp) and all(x >= 0 for x in off_supp)
    strict_off = all(x > 0 for x in off_supp)
    print(f"  {g:18s}: NE={str(is_ne):5s}  strict_off={str(strict_off):5s}  min_off={min(off_supp)}")
