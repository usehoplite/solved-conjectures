from fractions import Fraction
import random

def make_digraph(n, arcs):
    out = [0]*n
    inn = [0]*n
    for u, v in arcs:
        if u != v:
            out[u] |= 1 << v
            inn[v] |= 1 << u
    return out, inn

def np_closed(out, S):
    r = S
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        r |= out[u]
        m &= m - 1
    return r

def npp_closed(out, S):
    return np_closed(out, np_closed(out, S))

def all_indep_a2(n, out, inn):
    res = []
    for i in range(n):
        res.append(1 << i)
        for j in range(i+1, n):
            if not ((out[i] >> j) & 1) and not ((out[j] >> i) & 1):
                res.append((1 << i) | (1 << j))
    return res

def is_alpha_le_2(n, out, inn):
    for i in range(n):
        for j in range(i+1, n):
            if ((out[i] >> j) & 1) or ((out[j] >> i) & 1): continue
            for k in range(j+1, n):
                if not (((out[i] >> k) & 1) or ((out[k] >> i) & 1) or ((out[j] >> k) & 1) or ((out[k] >> j) & 1)):
                    return False
    return True

def weight_mask(w, mask):
    s = 0
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        s += w[u]
        m &= m - 1
    return s

def analyze_instance(n, out, inn, w):
    all_mask = (1 << n) - 1
    W = sum(w)
    iss = all_indep_a2(n, out, inn)
    qks = [S for S in iss if npp_closed(out, S) == all_mask]
    v_qk = 0
    for q in qks: v_qk |= q
    # lex-max IS
    I_star = max(iss, key=lambda S: (weight_mask(w, np_closed(out, S)), np_closed(out, S).bit_count()))
    B_star = all_mask ^ npp_closed(out, I_star)
    # Phi_QK
    best_phi_qk = Fraction(0)
    for v in range(n):
        if not ((v_qk >> v) & 1): continue
        npv = np_closed(out, 1 << v)
        mqk = 0
        for u in range(n):
            if u != v and not ((out[v] >> u) & 1) and not ((out[u] >> v) & 1):
                if npp_closed(out, (1 << v) | (1 << u)) == all_mask:
                    mqk |= 1 << u
        val = Fraction(weight_mask(w, npv), W) + Fraction(weight_mask(w, mqk), 2*W)
        if val > best_phi_qk: best_phi_qk = val
    # B(I*)-QK: QKs contained in B_star, or intersecting B_star
    best_in_B = Fraction(0)
    best_hit_B = Fraction(0)
    best_qk = Fraction(0)
    for q in qks:
        val = Fraction(weight_mask(w, np_closed(out, q)), W)
        if val > best_qk: best_qk = val
        if (q & B_star) == q and val > best_in_B: best_in_B = val
        if (q & B_star) != 0 and val > best_hit_B: best_hit_B = val
    return {
        'I_star': I_star, 'B_star': B_star, 'best_phi_qk': best_phi_qk,
        'best_in_B': best_in_B, 'best_hit_B': best_hit_B, 'best_qk': best_qk,
        'n_qks': len(qks)
    }

rng = random.Random(2026)
found_nonqk = 0
hit_B_fail = 0
phi_or_hitB_fail = 0
in_B_fail = 0
phi_or_inB_fail = 0

for trial in range(4000):
    n = rng.choice([6, 7, 8])
    arcs = []
    for i in range(n):
        for j in range(i+1, n):
            r = rng.random()
            if r < 0.43: arcs.append((i, j))
            elif r < 0.86: arcs.append((j, i))
            elif r < 0.90: arcs.append((i, j)); arcs.append((j, i))
    out, inn = make_digraph(n, arcs)
    if any(inn[i] == 0 for i in range(n)): continue
    if not is_alpha_le_2(n, out, inn): continue
    w = [rng.randint(1, 20) for _ in range(n)]
    res = analyze_instance(n, out, inn, w)
    if res['B_star'] != 0:
        found_nonqk += 1
        if res['best_in_B'] < Fraction(1, 2): in_B_fail += 1
        if max(res['best_phi_qk'], res['best_in_B']) < Fraction(1, 2): phi_or_inB_fail += 1
        if res['best_hit_B'] < Fraction(1, 2): hit_B_fail += 1
        if max(res['best_phi_qk'], res['best_hit_B']) < Fraction(1, 2): phi_or_hitB_fail += 1

print(f"Non-QK I* instances: {found_nonqk}")
print(f"  in_B < 1/2: {in_B_fail}, max(Phi_QK, in_B) < 1/2: {phi_or_inB_fail}")
print(f"  hit_B < 1/2: {hit_B_fail}, max(Phi_QK, hit_B) < 1/2: {phi_or_hitB_fail}")
