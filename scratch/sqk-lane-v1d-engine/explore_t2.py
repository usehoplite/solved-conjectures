import random
from fractions import Fraction

def all_qks(n, out):
    """Return list of all QKs (as bitmasks) of digraph (n, out)."""
    # out[v] is bitmask of N^+(v)
    in_m = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_m[v] |= (1 << u)
            m ^= lsb
    adj = [out[v] | in_m[v] for v in range(n)]
    full = (1 << n) - 1
    qks = []
    # backtrack independent sets
    def bt(idx, mask, forbidden, dom1, dom2):
        if idx == n:
            if (mask | dom1 | dom2) == full:
                qks.append(mask)
            return
        # branch without idx
        bt(idx + 1, mask, forbidden, dom1, dom2)
        # branch with idx
        if not (forbidden & (1 << idx)):
            n1 = out[idx]
            # compute N^+(n1)
            n2 = 0
            mm = n1
            while mm:
                lsb = mm & -mm
                v = lsb.bit_length() - 1
                n2 |= out[v]
                mm ^= lsb
            bt(idx + 1, mask | (1 << idx), forbidden | adj[idx] | (1 << idx), dom1 | n1, dom2 | n2)
    bt(0, 0, 0, 0, 0)
    return qks

def is_source_free(n, out):
    in_m = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_m[v] |= (1 << u)
            m ^= lsb
    return all(in_m[v] != 0 for v in range(n))

def is_unblocked(n, out):
    in_m = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_m[v] |= (1 << u)
            m ^= lsb
    for u in range(n):
        n1 = out[u]
        n2 = 0
        mm = n1
        while mm:
            lsb = mm & -mm
            v = lsb.bit_length() - 1
            n2 |= out[v]
            mm ^= lsb
        reach2 = (1 << u) | n1 | n2
        if (in_m[u] & ~reach2) != 0:
            return False
    return True

# 1. Test 2-KP / 4-colorable: can we ALWAYS find a QK Q of size <= floor(n/2) 1-dominating t?
# Even better: does EVERY 2-KP source-free digraph have TWO DISJOINT QKs where ONE of them 1-dominates t?
#Wait: if Q1 and Q2 are disjoint QKs, then min(|Q1|, |Q2|) <= floor(n/2), NOT necessarily the one 1-dominating t!
# What about TWO DISJOINT QKs BOTH 1-dominating t? No, D_4 = (K_2* u K_1) v K_1 is 3-colorable (hence 2-KP!) and has val_V1D_FSQK = 1!
# So for 2-KP, we MUST use integral size <= floor(n/2), NOT 2 disjoint V1D-QKs!

def test_4col_v1d(trials=500, n=8):
    random.seed(42)
    fails = 0
    tested = 0
    for _ in range(trials):
        # partition n into 4 color classes
        cols = [random.randint(0, 3) for _ in range(n)]
        out = [0] * n
        for u in range(n):
            for v in range(n):
                if cols[u] != cols[v] and random.random() < 0.35:
                    out[u] |= (1 << v)
        if not is_source_free(n, out):
            continue
        tested += 1
        qks = all_qks(n, out)
        for t in range(n):
            ok = False
            for q in qks:
                if q.bit_count() <= n // 2:
                    # check t in N^+[q]
                    if (q & (1 << t)) or any((q & (1 << u)) and (out[u] & (1 << t)) for u in range(n)):
                        ok = True
                        break
            if not ok:
                fails += 1
                print("FAIL 4-col:", n, out, t)
    print(f"4-col n={n}: tested={tested}, fails={fails}")

# 2. Test Cograph join D1 v D2:
# Check the U_unc construction for t in V2!
def random_cograph(n, p_join=0.5, p_digon=0.3):
    if n == 1:
        return [0]
    k = random.randint(1, n - 1)
    g1 = random_cograph(k, p_join, p_digon)
    g2 = random_cograph(n - k, p_join, p_digon)
    out = [0] * n
    for u in range(k):
        out[u] = g1[u]
    for u in range(n - k):
        out[k + u] = g2[u] << k
    if random.random() < p_join:
        for u in range(k):
            for v in range(k, n):
                r = random.random()
                if r < p_digon:
                    out[u] |= (1 << v)
                    out[v] |= (1 << u)
                elif r < p_digon + (1 - p_digon) / 2:
                    out[u] |= (1 << v)
                else:
                    out[v] |= (1 << u)
    return out

def test_cograph_v1d(trials=500, n=8):
    random.seed(123)
    tested = 0
    fails = 0
    for _ in range(trials):
        out = random_cograph(n)
        if not is_source_free(n, out):
            continue
        tested += 1
        qks = all_qks(n, out)
        for t in range(n):
            ok = False
            for q in qks:
                if q.bit_count() <= n // 2:
                    if (q & (1 << t)) or any((q & (1 << u)) and (out[u] & (1 << t)) for u in range(n)):
                        ok = True
                        break
            if not ok:
                fails += 1
    print(f"Cograph n={n}: tested={tested}, fails={fails}")

test_4col_v1d(500, 8)
test_cograph_v1d(500, 8)
