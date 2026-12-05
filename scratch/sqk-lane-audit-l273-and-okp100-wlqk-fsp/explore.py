import random
from fractions import Fraction

# 1. Inspect G16^{4-cyc}
adj16 = [57576, 53457, 45234, 28788, 4448, 8896, 17536, 34832, 52460, 39385, 12979, 25718, 27104, 50128, 34480, 7280]
n16 = 16
comp16 = []
for i in range(n16):
    nn = [j for j in range(n16) if i != j and not ((adj16[i] >> j) & 1) and not ((adj16[j] >> i) & 1)]
    comp16.append(nn)
print("G16 complement degrees:", [len(x) for x in comp16])
for i in range(4):
    print(f"  N_bar({i}) = {comp16[i]}")
digons16 = sum(1 for i in range(n16) for j in range(i+1, n16) if ((adj16[i]>>j)&1) and ((adj16[j]>>i)&1))
print("G16 digons:", digons16)

# 2. QR7 semicomplete-support WLQK search
qr7 = [0]*7
for i in range(7):
    for d in (1, 2, 4):
        qr7[i] |= 1 << ((i + d) % 7)

def all_qks(adj, n):
    sym = [0]*n
    for u in range(n):
        sym[u] |= (1 << u) | adj[u]
        for v in range(n):
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    full = (1 << n) - 1
    qks = []
    def bt(v, qmask, forbid, cov1):
        if v == n:
            if qmask == 0:
                return
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                idx = lsb.bit_length() - 1
                cov2 |= adj[idx]
                m ^= lsb
            if cov2 == full:
                qks.append((qmask, cov1))
            return
        if not ((forbid >> v) & 1):
            bt(v+1, qmask | (1<<v), forbid | sym[v], cov1 | (1<<v) | adj[v])
        bt(v+1, qmask, forbid, cov1)
    bt(0, 0, 0, 0)
    return qks

def check_minimax_half(cov_masks, t_size):
    # Quick check: does uniform weight give >= 1/2?
    # Also check via multiplicative weights whether there exists w on [0..t_size-1] with max_Q w(Q) < 1/2
    if not cov_masks:
        return 0.0, None
    unique_covs = list(set(cov_masks))
    # Uniform check
    max_unif = max(c.bit_count() for c in unique_covs) / t_size
    # Multiplicative weights for adversary choosing w to minimize max_Q w(Q)
    # Actually dual: player chooses Q to maximize w(Q). Use Hedge / MWU on w
    w = [1.0 / t_size] * t_size
    best_val = max_unif
    best_w = list(w)
    eta = 0.2
    for it in range(80):
        # Find Q maximizing w(Q)
        best_q_val = -1.0
        best_c = 0
        for c in unique_covs:
            val = sum(w[i] for i in range(t_size) if (c >> i) & 1)
            if val > best_q_val:
                best_q_val = val
                best_c = c
        if best_q_val < best_val:
            best_val = best_q_val
            best_w = list(w)
        if best_val < 0.499:
            break
        # Decrease weight on vertices covered by best_c
        tot = 0.0
        for i in range(t_size):
            if (best_c >> i) & 1:
                w[i] *= (1.0 - eta)
            tot += w[i]
        w = [x / tot for x in w]
    return best_val, best_w

rng = random.Random(276)
Tmask = (1 << 7) - 1
min_unif = 7
min_adv = 1.0
best_adv_ex = None

for trial in range(3000):
    n = rng.choice([8, 9, 10, 11])
    adj = list(qr7) + [0]*(n - 7)
    mode = rng.choice(["rand_ori", "rand_digon", "dense_in", "bi_adv"])
    if mode == "rand_ori":
        p = rng.choice([0.3, 0.5, 0.8, 1.0])
        for u in range(n):
            for v in range(u+1, n):
                if u < 7 and v < 7: continue
                if rng.random() < p:
                    if rng.random() < 0.5: adj[u] |= 1 << v
                    else: adj[v] |= 1 << u
    elif mode == "rand_digon":
        p = rng.choice([0.2, 0.4, 0.6])
        for u in range(n):
            for v in range(u+1, n):
                if u < 7 and v < 7: continue
                if rng.random() < p: adj[u] |= 1 << v
                if rng.random() < p: adj[v] |= 1 << u
    elif mode == "dense_in":
        # External vertices with lots of arcs into QR7 and between each other
        for u in range(7, n):
            for v in range(7):
                r = rng.random()
                if r < 0.45: adj[u] |= 1 << v
                elif r < 0.9: adj[v] |= 1 << u
            for v in range(u+1, n):
                if rng.random() < 0.5: adj[u] |= 1 << v
                else: adj[v] |= 1 << u
    else:
        # Structured adversarial: external vertices kill subsets of QR7
        for u in range(7, n):
            for v in range(7):
                if rng.random() < 0.35: adj[u] |= 1 << v
                elif rng.random() < 0.7: adj[v] |= 1 << u
        for u in range(7, n):
            for v in range(u+1, n):
                if rng.random() < 0.6:
                    if rng.random() < 0.5: adj[u] |= 1 << v
                    else: adj[v] |= 1 << u

    qks = all_qks(adj, n)
    covs = [cov1 & Tmask for _, cov1 in qks]
    mc = max(c.bit_count() for c in covs)
    if mc < min_unif:
        min_unif = mc
    val, w = check_minimax_half(covs, 7)
    if val < min_adv:
        min_adv = val
        best_adv_ex = (n, list(adj), val, w, len(qks))

print(f"QR7 random+adversarial search (3000 trials, n=8..11):")
print(f"  min uniform max-cov = {min_unif}/7")
print(f"  min adversarial WLQK value = {min_adv:.6f}")
if best_adv_ex:
    print(f"  worst example: n={best_adv_ex[0]}, val={best_adv_ex[2]:.6f}, num_qks={best_adv_ex[4]}, adj={best_adv_ex[1]}")
EOF
