import random
from fractions import Fraction

def build_out2(n, out):
    out2 = [0]*n
    for v in range(n):
        c = (1 << v) | out[v]
        for u in range(n):
            if (out[v] >> u) & 1:
                c |= out[u]
        out2[v] = c
    return out2

def enum_qks_induced(n, out, inn, sub):
    verts = [v for v in range(n) if (sub >> v) & 1]
    k = len(verts)
    if k == 0: return [0]
    adj = [0]*k; sub_out2 = [0]*k
    for i, u in enumerate(verts):
        o = out[u] & sub
        o2 = (1 << u) | o
        for w in verts:
            if (o >> w) & 1: o2 |= (out[w] & sub)
        sub_out2[i] = o2
        nb = (out[u] | inn[u]) & sub
        for j, v in enumerate(verts):
            if (nb >> v) & 1: adj[i] |= (1 << j)
    suf = [0]*(k+1)
    for i in range(k-1, -1, -1): suf[i] = suf[i+1] | sub_out2[i]
    res = []
    def dfs(idx, cur, cov, forb):
        if (cov | suf[idx]) != sub: return
        if idx == k:
            if cov == sub: res.append(cur)
            return
        if not ((forb >> idx) & 1):
            dfs(idx+1, cur | (1 << verts[idx]), cov | sub_out2[idx], forb | adj[idx])
        dfs(idx+1, cur, cov, forb)
    dfs(0, 0, 0, 0)
    return res

def compute_F1M(n, out, inn):
    out2 = build_out2(n, out)
    all_m = (1 << n) - 1
    f1m = set()
    for v in range(n):
        M = all_m & ~((1 << v) | out[v] | inn[v])
        for qv in enum_qks_induced(n, out, inn, M):
            cov = out2[v]
            for u in range(n):
                if (qv >> u) & 1: cov |= out2[u]
            if cov == all_m:
                f1m.add((1 << v) | qv)
    return sorted(f1m)

def eval_f_exact(n, out, fam, f):
    rhs = Fraction(1, 2) + Fraction(1, 2) * sum(x*x for x in f)
    best = Fraction(0)
    for Q in fam:
        c = Q
        for u in range(n):
            if (Q >> u) & 1: c |= out[u]
        val = sum(f[u] for u in range(n) if (c >> u) & 1)
        if val > best: best = val
    return best, rhs, best - rhs

# 1. Find a small tournament T_n (n=5..8) where removing 1 king v=0 breaks Quadratic LQK!
def find_fragile_tournament():
    rng = random.Random(123)
    for n in [5, 6, 7, 8]:
        for trial in range(400):
            out = [0]*n; inn = [0]*n
            for u in range(n):
                for v in range(u+1, n):
                    if rng.random() < 0.5:
                        out[u] |= (1 << v); inn[v] |= (1 << u)
                    else:
                        out[v] |= (1 << u); inn[u] |= (1 << v)
            out2 = build_out2(n, out)
            all_m = (1 << n) - 1
            kings = [v for v in range(n) if out2[v] == all_m]
            if 0 not in kings or len(kings) < 3: continue
            fam_no0 = [1 << v for v in kings if v != 0]
            # Try random integer weights summing to 10
            for _ in range(30):
                ws = [rng.randint(0, 3) for _ in range(n)]
                if sum(ws) == 0: continue
                tot = sum(ws)
                f = [Fraction(w, tot) for w in ws]
                best, rhs, diff = eval_f_exact(n, out, fam_no0, f)
                if diff < 0:
                    print(f"Found fragile T_{n}! kings={kings}, f={[str(x) for x in f]}, max_no0={best} < rhs={rhs} (diff={diff})")
                    return n, out, inn, f
    return None

res = find_fragile_tournament()
if res:
    nT, outT, innT, fT = res
    # Now try to attach a C_3-blocking gadget (A={nT,nT+1,nT+2}, W={nT+3,nT+4,nT+5}) to block vertex 0 from F_1^M(D)!
    # Check multiple wiring options between T\{0} and (A, W)!
    n = nT + 6
    f_ext = fT + [Fraction(0)]*6
    # Wiring A: A = C_3, A -> W matching, W -> 0, no arcs between 0 and A.
    # For u in {1..nT-1}: u -> A always.
    # For u in N^-_T(0): u -> W.
    # For u in N^+_T(0): try (a) no arcs between u and W, (b) W -> u, (c) mixed!
    for mode in ["no_arc_plus_W", "W_to_plus", "W_C3_no_arc"]:
        out = [0]*n; inn = [0]*n
        def add(u, v):
            out[u] |= (1 << v); inn[v] |= (1 << u)
        for u in range(nT):
            for v in range(nT):
                if (outT[u] >> v) & 1: add(u, v)
        A = [nT, nT+1, nT+2]
        W = [nT+3, nT+4, nT+5]
        for r in range(3):
            add(A[r], A[(r+1)%3])
            add(A[r], W[r])
            add(W[r], 0)
        if mode == "W_C3_no_arc":
            for r in range(3): add(W[r], W[(r+1)%3])
        for u in range(1, nT):
            for a in A: add(u, a)
            if (innT[0] >> u) & 1:
                for w in W: add(u, w)
            else:
                if mode == "W_to_plus":
                    for w in W: add(w, u)
        f1m = compute_F1M(n, out, inn)
        best, rhs, diff = eval_f_exact(n, out, f1m, f_ext)
        has0 = any((Q & 1) for Q in f1m)
        print(f"  T_{nT}+gadget mode={mode}: |F1M|={len(f1m)}, has0={has0}, max_F1M={best} vs rhs={rhs} (diff={diff})")
        if diff < 0:
            print("  !!! F_1^M(D) QUADRATIC LQK VIOLATION FOUND !!!")
