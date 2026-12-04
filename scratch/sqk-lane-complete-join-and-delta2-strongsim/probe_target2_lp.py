import random
from fractions import Fraction
from scipy.optimize import linprog
import numpy as np

def get_qks(n, out_mask, in_mask):
    full = (1 << n) - 1
    adj = [out_mask[i] | in_mask[i] for i in range(n)]
    qks = []
    def dfs(idx, mask, forbid):
        if idx == n:
            if mask == 0: return
            d1 = mask
            for i in range(n):
                if (mask >> i) & 1: d1 |= out_mask[i]
            d2 = d1
            for i in range(n):
                if (d1 >> i) & 1: d2 |= out_mask[i]
            if d2 == full: qks.append(mask)
            return
        dfs(idx + 1, mask, forbid)
        if not ((forbid >> idx) & 1):
            dfs(idx + 1, mask | (1 << idx), forbid | adj[idx] | (1 << idx))
    dfs(0, 0, 0)
    return qks

# Test for d^-(v) = 1:
# Suppose we have StrongSim on C' = C - {v} AND StrongSim on C'' = C - N^+[v] (or Forced-Seed StrongSim on C - N^+[v]).
# Can we ALWAYS combine mu' (on C - {v}) and mu'' (on C - N^+[v]) to get StrongSim(C)?
# WAIT: let's check what happens if we take:
#   Branch 1 (from C - N^+[v]): Q'' u {v} (valid QK of C iff Q'' avoids u? Wait: u in C - N^+[v]!)
#   If u in Q'', then Q'' u {v} is NOT independent!
#   So we need Forced-Seed / Avoid-u StrongSim on C - N^+[v]?!
# Let's test on small oriented graphs (n=6..9) whether for d^-(v)=1 (and d^+(v)=1),
# StrongSim(C) can be built from QKs of C that are of the form:
#   - For d^-(v)=1: (a) Q' in Q(C-{v}) that 2-reaches v, (b) Q' u {v}, (c) {v} u Q'' where Q'' in Q(C - N^+[v] - {u})!
#   - For d^+(v)=1: (a) Q' in Q(C-{v}) that 2-reaches v, (b) Q' u {v}, (c) {v} u Q'' where Q'' in Q(C - {v, w} - N^-(v))!

def check_strongsim(n, out_mask, qks):
    m = len(qks)
    if m == 0: return False, 0.0
    # Maximize beta s.t. sum p = 1, p >= 0,
    #   forall i: sum_{Q: i in Q} p_Q <= 1 - beta  => sum + beta <= 1
    #   forall i: sum_{Q: i in N+[Q]} p_Q >= beta  => -sum + beta <= 0
    c = np.zeros(m + 1)
    c[-1] = -1.0
    A_ub = np.zeros((2 * n, m + 1))
    b_ub = np.zeros(2 * n)
    for j, q in enumerate(qks):
        d1 = q
        for i in range(n):
            if (q >> i) & 1: d1 |= out_mask[i]
        for i in range(n):
            if (q >> i) & 1: A_ub[i, j] = 1.0
            if (d1 >> i) & 1: A_ub[n + i, j] = -1.0
    for i in range(n):
        A_ub[i, -1] = 1.0
        b_ub[i] = 1.0
        A_ub[n + i, -1] = 1.0
        b_ub[n + i] = 0.0
    A_eq = np.ones((1, m + 1))
    A_eq[0, -1] = 0.0
    b_eq = np.array([1.0])
    bounds = [(0, None)] * m + [(0, 1)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    if not res.success: return False, 0.0
    return (-res.fun >= 0.5 - 1e-9), -res.fun

rng = random.Random(42)
din1_ok = din1_fail = 0
dout1_ok = dout1_fail = 0

for trial in range(400):
    n = rng.randint(6, 8)
    out_m = [0] * n
    in_m = [0] * n
    for i in range(n - 1):
        for j in range(i + 1, n - 1):
            r = rng.randint(0, 2)
            if r == 0: out_m[i] |= (1 << j); in_m[j] |= (1 << i)
            elif r == 1: out_m[j] |= (1 << i); in_m[i] |= (1 << j)
    v = n - 1
    # d^-(v) = 1: 0 -> v
    out_m[0] |= (1 << v); in_m[v] |= (1 << 0)
    for j in range(1, n - 1):
        if rng.randint(0, 1) == 0:
            out_m[v] |= (1 << j); in_m[j] |= (1 << v)
    if bin(out_m[v]).count('1') < 2: continue
    # Check C - {v} source-free
    if any((in_m[i] & ~(1 << v)) == 0 for i in range(n - 1)): continue
    # Restricted QKs: only those where Q is a QK of C-{v}, or Q\{v} is a QK of C-{v}
    all_qks = get_qks(n, out_m, in_m)
    qks_cp = set(get_qks(n - 1, [out_m[i] & ~(1 << v) for i in range(n - 1)],
                         [in_m[i] & ~(1 << v) for i in range(n - 1)]))
    restr = [q for q in all_qks if (q & ~(1 << v)) in qks_cp]
    ok, beta = check_strongsim(n, out_m, restr)
    if ok: din1_ok += 1
    else:
        din1_fail += 1
        if din1_fail <= 3:
            print(f"d^-(v)=1 restricted (Q' or Q'u{{v}}) FAIL: n={n} beta={beta:.4f}")

for trial in range(400):
    n = rng.randint(6, 8)
    out_m = [0] * n
    in_m = [0] * n
    for i in range(n - 1):
        for j in range(i + 1, n - 1):
            r = rng.randint(0, 2)
            if r == 0: out_m[i] |= (1 << j); in_m[j] |= (1 << i)
            elif r == 1: out_m[j] |= (1 << i); in_m[i] |= (1 << j)
    v = n - 1; w = 0
    out_m[v] |= (1 << w); in_m[w] |= (1 << v)
    Nw = out_m[w] | (1 << w)
    for j in range(1, n - 1):
        if not ((Nw >> j) & 1) and rng.randint(0, 1) == 0:
            out_m[j] |= (1 << v); in_m[v] |= (1 << j)
    if bin(in_m[v]).count('1') < 2: continue
    if any((in_m[i] & ~(1 << v)) == 0 for i in range(n - 1)): continue
    all_qks = get_qks(n, out_m, in_m)
    qks_cp = set(get_qks(n - 1, [out_m[i] & ~(1 << v) for i in range(n - 1)],
                         [in_m[i] & ~(1 << v) for i in range(n - 1)]))
    restr = [q for q in all_qks if (q & ~(1 << v)) in qks_cp]
    ok, beta = check_strongsim(n, out_m, restr)
    if ok: dout1_ok += 1
    else:
        dout1_fail += 1
        if dout1_fail <= 3:
            print(f"d^+(v)=1 restricted (Q' or Q'u{{v}}) FAIL: n={n} beta={beta:.4f}")

print(f"d^-(v)=1 restricted: ok={din1_ok} fail={din1_fail}")
print(f"d^+(v)=1 restricted: ok={dout1_ok} fail={dout1_fail}")
