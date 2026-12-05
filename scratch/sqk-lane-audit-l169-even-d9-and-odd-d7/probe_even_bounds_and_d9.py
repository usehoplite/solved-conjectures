from itertools import combinations
from fractions import Fraction

def powerset(s, nonempty=True):
    s = list(s)
    start = 1 if nonempty else 0
    return [frozenset(c) for k in range(start, len(s)+1) for c in combinations(s, k)]

def max_antichain_dilworth(elems):
    n = len(elems)
    adj = [[] for _ in range(n)]
    for i in range(n):
        A1, B1 = elems[i]
        for j in range(n):
            if i == j: continue
            A2, B2 = elems[j]
            if A1 >= A2 and B1 <= B2:
                adj[i].append(j)
    match_r = [-1]*n
    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False
    m = 0
    for i in range(n):
        if dfs(i, [False]*n):
            m += 1
    return n - m

print("=== EXACT SPERNER / DILWORTH TABLE FOR EVEN-n ORIENTED MIN-CEs ===")
print("For vertex u with d^+(u) = d and |R_1| = r (where |S_u| >= d + 3 + r):")
print("Forbid B = {u} whenever d <= 7 (by sharpened Cor B3: d^+(s)=1 => d^+(w) >= 8).")
for d in [1, 2, 3, 4]:
    W = [f"w{i}" for i in range(1, d+1)]
    for r in [0, 1, 2, 3, 4]:
        if d == 3 and r >= 2: continue
        if d == 4 and r >= 1: continue
        R = [f"r{i}" for i in range(1, r+1)]
        elems = []
        for A in powerset(W, True):
            avail = set(W + ["u"] + R) - set(A)
            for B in powerset(avail, True):
                if d <= 7 and B == frozenset(["u"]): continue
                elems.append((A, B))
        mac = max_antichain_dilworth(elems)
        req = d + 3 + r
        status = "IMPOSSIBLE" if mac < req else "possible"
        print(f"  d={d}, r={r}: |P|={len(elems):4d}, max_AC={mac:3d}, req=|S_u|>={req} -> {status}")

# Check d=2, r=2 with max_u <= 1 (for W_1 cap V_1, d^+=2)!
print("\n=== Check d=2, r=2 with max_u <= 1 (W_1 cap V_1, d^+=2) ===")
W2 = ["w1", "w2"]
R2 = ["r1", "r2"]
elems_22 = []
for A in powerset(W2, True):
    avail = set(W2 + ["u"] + R2) - set(A)
    for B in powerset(avail, True):
        if B == frozenset(["u"]): continue
        elems_22.append((A, B))
elems_22_nou = [(A, B) for (A, B) in elems_22 if "u" not in B]
mac_nou = max_antichain_dilworth(elems_22_nou)
print(f"  d=2, r=2, max_u==0: |P|={len(elems_22_nou)}, max_AC={mac_nou} (req >= 7)")

# Check d=3, r=1 with max_u == 0 (for W_1 cap V_1, d^+=3)
W3 = ["w1", "w2", "w3"]
R1 = ["r1"]
elems_31_nou = []
for A in powerset(W3, True):
    avail = set(W3 + R1) - set(A)
    for B in powerset(avail, True):
        elems_31_nou.append((A, B))
print(f"  d=3, r=1, max_u==0: |P|={len(elems_31_nou)}, max_AC={max_antichain_dilworth(elems_31_nou)} (req >= 7)")

# Check exact residual states for Even Delta^- <= 9 with r_1 = 11/9, r_2 = 10/9, r_3 = 1, r_4 = 2/3, r_5 = 1/3
# AND with r_1 = 1, r_2 = 1, r_3 = 1, r_4 = 2/3, r_5 = 1/3!
print("\n=== EVEN Delta^- <= 9 RESIDUAL STATES (ZERO POSITIVE RECEIVERS!) ===")
for label, r_map in [
    ("r=(1, 1, 1, 2/3, 1/3)", {1: Fraction(1), 2: Fraction(1), 3: Fraction(1), 4: Fraction(2,3), 5: Fraction(1,3)}),
    ("r=(11/9, 10/9, 1, 2/3, 1/3)", {1: Fraction(11,9), 2: Fraction(10,9), 3: Fraction(1), 4: Fraction(2,3), 5: Fraction(1,3)}),
]:
    pos_s = []
    pos_r = []
    for d_in in range(1, 10):
        a_min = 1 if d_in == 1 else 0
        for alpha in range(a_min, 10):
            for vtype in ['V0', 'V1']:
                d_out_min = 3 if vtype == 'V0' else 1
                for d_out in range(d_out_min, 10):
                    c0 = Fraction(alpha - d_in - (3 if vtype == 'V0' else 4))
                    db = 3 if d_out == 1 else (1 if (d_out == 2 and d_in <= 4) else 0)
                    c0s = c0 - db
                    if c0s <= 0: continue
                    c1s = c0s - d_out * r_map.get(d_in, Fraction(0))
                    if c1s > 0:
                        pos_s.append((d_in, alpha, vtype, d_out, c0s, c1s))
    for k_min, rk in r_map.items():
        r_max_ge = max(r_map.get(j, Fraction(0)) for j in range(k_min, 10))
        for d_in in range(1, 10):
            for alpha in range(0, k_min + 1):
                if d_in == 1 and alpha == 0: continue
                for vtype in ['V0', 'V1']:
                    d_out_min = 3 if vtype == 'V0' else 1
                    c0 = Fraction(alpha - d_in - (3 if vtype == 'V0' else 4))
                    db = 3 if d_out_min == 1 else (1 if (d_out_min == 2 and d_in <= 4) else 0)
                    c0s = c0 - db
                    out_ch = d_out_min * r_map.get(d_in, Fraction(0)) if c0s > 0 else Fraction(0)
                    c1s = c0s + d_in * r_max_ge - out_ch
                    if c1s > 0:
                        pos_r.append((k_min, d_in, alpha, vtype, d_out_min, c1s))
    print(f"Config {label}: {len(pos_s)} pos senders, {len(pos_r)} pos recvs")
    for x in pos_s:
        print("  POS SENDER:", x)
    for x in pos_r[:5]:
        print("  POS RECV:", x)
