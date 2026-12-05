import random
from fractions import Fraction

def get_out12(n, adj):
    out1 = [adj[u] | (1 << u) for u in range(n)]
    out2 = [0]*n
    for u in range(n):
        m = out1[u]
        x = adj[u]
        while x:
            v = (x & -x).bit_length() - 1
            m |= adj[v]
            x &= x - 1
        out2[u] = m
    return out1, out2

def is_sc(n, adj):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                v = (nxt & -nxt).bit_length() - 1
                vis |= (1 << v)
                q.append(v)
                nxt &= nxt - 1
        if vis != full:
            return False
    return True

# Check: for a fixed digraph D with alpha(D)<=2 and random weights w,
# compare:
# (1) Psi-maximizer u* -> Q(u*) = {u*, k(u*)}
# (2) IS-maximizer S* = argmax_{|S|<=2 ind} (w(N^+[S]), |N^+[S]|)
# (3) "Strongest QK" among {u, k} vs ALL QKs
# (4) If Q(u) is not a QK, pick z not in N^{+2}[Q(u)]: compare w(N^+[Q(z)]) vs 1/2!

rng = random.Random(12345)
fails_psi = 0
fails_is = 0
fails_psi_chain = 0
fails_is_chain = 0
fails_any_valid_psi = 0
total = 0

for trial in range(5000):
    n = rng.choice([7, 8, 9, 10])
    non = [0]*n
    pairs = [(u,v) for u in range(n) for v in range(u+1, n)]
    rng.shuffle(pairs)
    p = rng.uniform(0.3, 0.85)
    for u, v in pairs:
        if rng.random() < p and (non[u] & non[v]) == 0:
            non[u] |= (1 << v)
            non[v] |= (1 << u)
    adj = [0]*n
    for u in range(n):
        for v in range(u+1, n):
            if (non[u] >> v) & 1: continue
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    if not is_sc(n, adj): continue
    out1, out2 = get_out12(n, adj)
    full = (1 << n) - 1
    # random adversarial-ish weights (including sparse weights!)
    if trial % 2 == 0:
        w = [rng.randint(0, 10) for _ in range(n)]
    else:
        w = [0]*n
        for _ in range(rng.randint(2, n)):
            w[rng.randrange(n)] += rng.randint(1, 5)
    W = sum(w)
    if W == 0: continue
    total += 1

    def best_king_of(mask):
        best_k, best_kw, best_kc = -1, -1, -1
        x = mask
        while x:
            k = (x & -x).bit_length() - 1
            cov = out1[k] & mask
            kw = sum(w[i] for i in range(n) if (cov >> i) & 1)
            kc = cov.bit_count()
            if (kw, kc) > (best_kw, best_kc):
                best_kw, best_kc, best_k = kw, kc, k
            x &= x - 1
        return best_k

    # (1) Psi-maximizer
    best_u, best_psi = -1, (-1, -1)
    for u in range(n):
        psi2 = sum(2*w[i] for i in range(n) if (out1[u] >> i) & 1) + sum(w[i] for i in range(n) if (non[u] >> i) & 1)
        cnt2 = 2 * out1[u].bit_count() + non[u].bit_count()
        if (psi2, cnt2) > best_psi:
            best_psi = (psi2, cnt2)
            best_u = u

    k = best_king_of(non[best_u]) if non[best_u] else -1
    cov2 = out2[best_u] | (out2[k] if k >= 0 else 0)
    if cov2 != full:
        fails_psi += 1
        # Check if ANY u with Psi(u) >= W/2 has a king k of N_G(u) making {u,k} a QK!
        found_valid_psi = False
        for u in range(n):
            psi2 = sum(2*w[i] for i in range(n) if (out1[u] >> i) & 1) + sum(w[i] for i in range(n) if (non[u] >> i) & 1)
            if psi2 >= W:
                ku = best_king_of(non[u]) if non[u] else -1
                if (out2[u] | (out2[ku] if ku >= 0 else 0)) == full:
                    found_valid_psi = True
                    break
        if not found_valid_psi:
            fails_any_valid_psi += 1
            if fails_any_valid_psi <= 3:
                print(f"NO valid Psi(u)>=W/2 Q(u) QK! n={n}, w={w}, W={W}")
                # Check if ANY QK has cov >= W/2
                best_qk_w = 0
                for u in range(n):
                    if out2[u] == full:
                        best_qk_w = max(best_qk_w, sum(w[i] for i in range(n) if (out1[u] >> i) & 1))
                    x = non[u] & ~((1 << (u+1)) - 1)
                    while x:
                        v = (x & -x).bit_length() - 1
                        if (out2[u] | out2[v]) == full:
                            c = out1[u] | out1[v]
                            best_qk_w = max(best_qk_w, sum(w[i] for i in range(n) if (c >> i) & 1))
                        x &= x - 1
                print(f"  best QK cov = {best_qk_w}/{W}")

    # (2) IS-maximizer
    best_S, best_Sval = None, (-1, -1)
    for u in range(n):
        cw = sum(w[i] for i in range(n) if (out1[u] >> i) & 1)
        if (cw, out1[u].bit_count()) > best_Sval:
            best_Sval = (cw, out1[u].bit_count())
            best_S = (u,)
        x = non[u] & ~((1 << (u+1)) - 1)
        while x:
            v = (x & -x).bit_length() - 1
            c = out1[u] | out1[v]
            cw = sum(w[i] for i in range(n) if (c >> i) & 1)
            if (cw, c.bit_count()) > best_Sval:
                best_Sval = (cw, c.bit_count())
                best_S = (u, v)
            x &= x - 1
    c2 = out2[best_S[0]] | (out2[best_S[1]] if len(best_S) == 2 else 0)
    if c2 != full:
        fails_is += 1

print(f"Total: {total}, fails_psi: {fails_psi}, fails_any_valid_psi: {fails_any_valid_psi}, fails_is: {fails_is}")
