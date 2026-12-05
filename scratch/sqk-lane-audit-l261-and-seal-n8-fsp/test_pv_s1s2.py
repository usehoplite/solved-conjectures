from fractions import Fraction
import random

def precompute(n, adj):
    np = [(1 << v) | adj[v] for v in range(n)]
    r2 = [0] * n
    for v in range(n):
        m = np[v]
        x = m
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            x |= adj[u]
            m ^= lsb
        r2[v] = x
    G = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                G[u] |= (1 << v)
    return np, r2, G

def w_mask(w, mask):
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        s += w[u]
        m ^= lsb
    return s

def test_pv_family(n, adj, w):
    full = (1 << n) - 1
    np, r2, G = precompute(n, adj)
    # 1. Local king P_v: y_v maximizes (w(N^+[y] cap N_G(v)), |N^+[y] cap N_G(v)|) in N_G(v)
    best_qk_local = Fraction(0)
    best_qk_full = Fraction(0)
    for v in range(n):
        ng = G[v]
        if ng == 0:
            if r2[v] == full:
                val = w_mask(w, np[v])
                if val > best_qk_local: best_qk_local = val
                if val > best_qk_full: best_qk_full = val
        else:
            # local king in N_G(v)
            best_y = None
            best_key = None
            best_y_full = None
            best_key_full = None
            m = ng
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                cov_ng = np[y] & ng
                key = (w_mask(w, cov_ng), bin(cov_ng).count('1'))
                if best_key is None or key > best_key:
                    best_key = key
                    best_y = y
                cov_all = np[v] | np[y]
                key_f = (w_mask(w, cov_all), bin(cov_all).count('1'))
                if best_key_full is None or key_f > best_key_full:
                    best_key_full = key_f
                    best_y_full = y
                m ^= lsb
            if (r2[v] | r2[best_y]) == full:
                val = w_mask(w, np[v] | np[best_y])
                if val > best_qk_local: best_qk_local = val
            if (r2[v] | r2[best_y_full]) == full:
                val = w_mask(w, np[v] | np[best_y_full])
                if val > best_qk_full: best_qk_full = val
    return best_qk_local, best_qk_full

# Test on G_9^KR with its worst-case weights from Lane 259!
g9 = [384,260,264,258,161,193,145,270,112]
w_g9_bad = [Fraction(0), Fraction(5,31), Fraction(5,31), Fraction(5,31), Fraction(2,31), Fraction(2,31), Fraction(2,31), Fraction(5,31), Fraction(5,31)]
# Wait: check if sum == 1
w_g9_bad = [x / sum(w_g9_bad) for x in w_g9_bad]
loc, ful = test_pv_family(9, g9, w_g9_bad)
print(f"G_9^KR w_bad: best QK in P_v(local) = {loc}, P_v(full) = {ful}")

# Test on 500 random S1 u S2 with random & extreme weights!
rng = random.Random(777)
fail_local = 0
fail_full = 0
min_loc = Fraction(1)
min_ful = Fraction(1)
for t in range(500):
    n1 = rng.randint(2, 5)
    n2 = rng.randint(2, 5)
    n = n1 + n2
    adj = [0] * n
    for u in range(n1):
        for v in range(u + 1, n1):
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    for u in range(n1, n):
        for v in range(u + 1, n):
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    p_miss = rng.choice([0.2, 0.4, 0.6, 0.8])
    for u in range(n1):
        for v in range(n1, n):
            r = rng.random()
            if r < p_miss: continue
            elif r < p_miss + (1 - p_miss)/2: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    # extreme weights (many zeros!)
    raw = [rng.choice([0, 0, 1, 2, 5]) for _ in range(n)]
    if sum(raw) == 0: raw[0] = 1
    s = sum(raw)
    w = [Fraction(x, s) for x in raw]
    loc, ful = test_pv_family(n, adj, w)
    if loc < Fraction(1, 2): fail_local += 1
    if ful < Fraction(1, 2): fail_full += 1
    if loc < min_loc: min_loc = loc
    if ful < min_ful: min_ful = ful

print(f"500 random S1 u S2 w/ sparse weights:")
print(f"  P_v(local): fail(<1/2) = {fail_local}/500, min = {min_loc}")
print(f"  P_v(full):  fail(<1/2) = {fail_full}/500, min = {min_ful}")
