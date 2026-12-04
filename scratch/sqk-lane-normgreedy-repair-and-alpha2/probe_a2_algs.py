import random
from fractions import Fraction

def reach2(out, S):
    r = S
    n1 = 0
    m = S
    while m:
        lsb = m & -m
        n1 |= out[lsb.bit_length() - 1]
        m ^= lsb
    r |= n1
    m = n1
    while m:
        lsb = m & -m
        r |= out[lsb.bit_length() - 1]
        m ^= lsb
    return r

def nplus_closed(out, S):
    r = S
    m = S
    while m:
        lsb = m & -m
        r |= out[lsb.bit_length() - 1]
        m ^= lsb
    return r

def is_sc(n, out):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = out[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                nxt ^= lsb
        if vis != full:
            return False
    return True

def wt(mask, w):
    s = 0
    while mask:
        lsb = mask & -mask
        s += w[lsb.bit_length() - 1]
        mask ^= lsb
    return s

def weighted_king(out, mask, w):
    # lexicographic maximizer of (w(N^+_mask[v]), |N^+_mask[v]|)
    best_v = -1
    best_key = (-1, -1)
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        cov = ((1 << v) | out[v]) & mask
        key = (wt(cov, w), cov.bit_count())
        if key > best_key:
            best_key = key
            best_v = v
        m ^= lsb
    return best_v

# Test: for a given alpha<=2 digraph and weights w, find cases where I* is NOT a QK
# and test simple candidate algorithms!
rng = random.Random(123)
found_not_qk = 0
total_sc_h1fail = 0

# Candidate A: Start with I = I* (lex-max indep set). If B(I) != 0, pick Q_B = best QK of D[B(I)],
# wait - what if we just check ALL QKs Q that are subsets of B(I) U I?
cand_A_fail_half = 0
cand_A_fail_F = 0

# Candidate B: Recursive Chvatal-Lovasz picking z = argmin_v w(N^+(v))
def cl_min_out(n, out, inc, mask, w):
    if mask == 0:
        return 0
    # pick z in mask minimizing (w(N^+_mask(z)), |N^+_mask(z)|)
    best_z = -1
    best_key = (10**18, 10**9)
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        o = out[v] & mask
        key = (wt(o, w), o.bit_count())
        if key < best_key:
            best_key = key
            best_z = v
        m ^= lsb
    rem = mask & ~((1 << best_z) | out[best_z])
    Qp = cl_min_out(n, out, inc, rem, w)
    if Qp & inc[best_z]:
        return Qp
    else:
        return Qp | (1 << best_z)

cand_B_fail_half = 0
cand_B_fail_F = 0

# Candidate C: Recursive Chvatal-Lovasz picking z = argmax_v w(N^+[v])
def cl_max_out(n, out, inc, mask, w):
    if mask == 0:
        return 0
    best_z = -1
    best_key = (-1, -1)
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        o = ((1 << v) | out[v]) & mask
        key = (wt(o, w), o.bit_count())
        if key > best_key:
            best_key = key
            best_z = v
        m ^= lsb
    rem = mask & ~((1 << best_z) | out[best_z])
    Qp = cl_max_out(n, out, inc, rem, w)
    if Qp & inc[best_z]:
        return Qp
    else:
        return Qp | (1 << best_z)

cand_C_fail_half = 0
cand_C_fail_F = 0

# Candidate D: Take v* = argmax_v (w(N^+[v]) + w(N^+_{M(v)}[k(v)])), if {v*, k(v*)} is QK done;
# else take Q = cl_max_out on D[B({v*, k(v*)})]? Wait, Q might not be QK of D.
# Candidate E: Recursive CL picking z = argmax_v w(v) (heaviest vertex!)
def cl_max_w(n, out, inc, mask, w):
    if mask == 0:
        return 0
    best_z = -1
    best_key = (-1, -1)
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        key = (w[v], (out[v] & mask).bit_count())
        if key > best_key:
            best_key = key
            best_z = v
        m ^= lsb
    rem = mask & ~((1 << best_z) | out[best_z])
    Qp = cl_max_w(n, out, inc, rem, w)
    if Qp & inc[best_z]:
        return Qp
    else:
        return Qp | (1 << best_z)

cand_E_fail_half = 0
cand_E_fail_F = 0

# Candidate F: Recursive CL picking z = argmax_v (w(N^+[v]) + w(M(v))/2)
def cl_max_phi(n, out, inc, mask, w):
    if mask == 0:
        return 0
    best_z = -1
    best_key = (-1, -1)
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        np = ((1 << v) | out[v]) & mask
        mv = mask & ~((1 << v) | out[v] | inc[v])
        key = (2 * wt(np, w) + wt(mv, w), np.bit_count())
        if key > best_key:
            best_key = key
            best_z = v
        m ^= lsb
    rem = mask & ~((1 << best_z) | out[best_z])
    Qp = cl_max_phi(n, out, inc, rem, w)
    if Qp & inc[best_z]:
        return Qp
    else:
        return Qp | (1 << best_z)

cand_F_fail_half = 0
cand_F_fail_F = 0

for trial in range(40000):
    n = 7
    out = [0]*n
    inc = [0]*n
    for i in range(n):
        for j in range(i+1, n):
            if rng.random() < 0.78:
                if rng.random() < 0.5:
                    out[i] |= 1 << j; inc[j] |= 1 << i
                else:
                    out[j] |= 1 << i; inc[i] |= 1 << j
    full = (1 << n) - 1
    M = [full ^ (1 << i) ^ out[i] ^ inc[i] for i in range(n)]
    a3 = False
    for i in range(n):
        mi = M[i] & ~((1 << (i+1)) - 1)
        m = mi
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            if (mi & M[j]) & ~((1 << (j+1)) - 1):
                a3 = True; break
            m ^= lsb
        if a3: break
    if a3 or not is_sc(n, out):
        continue
    B = [full & ~reach2(out, 1 << i) for i in range(n)]
    indeps = []
    qks = []
    h1_fail = False
    for i in range(n):
        indeps.append(1 << i)
        if B[i] == 0: qks.append(1 << i)
        mi = M[i] & ~((1 << (i+1)) - 1)
        m = mi
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            s = (1 << i) | (1 << j)
            indeps.append(s)
            if (B[i] & B[j]) == 0: qks.append(s)
            else: h1_fail = True
            m ^= lsb
    if not h1_fail:
        continue
    total_sc_h1fail += 1
    w = [rng.randint(0, 10) for _ in range(n)]
    W = sum(w)
    if W == 0: continue
    F = Fraction(W, 2) + Fraction(sum(x*x for x in w), 2*W)
    best_i = max(indeps, key=lambda s: (wt(nplus_closed(out, s), w), nplus_closed(out, s).bit_count()))
    best_q = max(qks, key=lambda s: (wt(nplus_closed(out, s), w), nplus_closed(out, s).bit_count()))
    if wt(nplus_closed(out, best_q), w) < wt(nplus_closed(out, best_i), w):
        found_not_qk += 1
        if found_not_qk <= 3:
            print(f"I* not QK #{found_not_qk}: w={w}, W={W}, F={float(F):.3f}")
            print("  arcs:", [(i,j) for i in range(n) for j in range(n) if (out[i]>>j)&1])
            print("  I* =", [i for i in range(n) if (best_i>>i)&1], "cov=", wt(nplus_closed(out, best_i), w),
                  "B(I*)=", [i for i in range(n) if ((full & ~reach2(out, best_i))>>i)&1])
            print("  Q* =", [i for i in range(n) if (best_q>>i)&1], "cov=", wt(nplus_closed(out, best_q), w))

    for name, fn in [('B', cl_min_out), ('C', cl_max_out), ('E', cl_max_w), ('F', cl_max_phi)]:
        Q = fn(n, out, inc, full, w)
        assert reach2(out, Q) == full
        val = wt(nplus_closed(out, Q), w)
        if val * 2 < W:
            if name == 'B': cand_B_fail_half += 1
            elif name == 'C': cand_C_fail_half += 1
            elif name == 'E': cand_E_fail_half += 1
            elif name == 'F': cand_F_fail_half += 1
        if val < F:
            if name == 'B': cand_B_fail_F += 1
            elif name == 'C': cand_C_fail_F += 1
            elif name == 'E': cand_E_fail_F += 1
            elif name == 'F': cand_F_fail_F += 1

print(f"Total H1-fail SC alpha<=2 (n=7): {total_sc_h1fail}, I*_not_QK={found_not_qk}")
print(f"CL_min_out: fail<W/2={cand_B_fail_half}, fail<F={cand_B_fail_F}")
print(f"CL_max_out: fail<W/2={cand_C_fail_half}, fail<F={cand_C_fail_F}")
print(f"CL_max_w:   fail<W/2={cand_E_fail_half}, fail<F={cand_E_fail_F}")
print(f"CL_max_phi: fail<W/2={cand_F_fail_half}, fail<F={cand_F_fail_F}")
