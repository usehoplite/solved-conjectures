from fractions import Fraction
import random

def N1_closed(adj, S):
    res = S
    m = S
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def N2_closed(adj, S):
    return N1_closed(adj, N1_closed(adj, S))

def is_acyclic(adj, sub):
    rem = sub
    while rem:
        f = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (adj[u] & rem) == 0:
                f = lsb
                break
            m ^= lsb
        if not f:
            return False
        rem ^= f
    return True

def test_qr7_and_c7():
    # QR_7: quadratic residues mod 7 are {1, 2, 4}
    qr7 = [0] * 7
    c7 = [0] * 7
    for i in range(7):
        for d in [1, 2, 4]:
            qr7[i] |= (1 << ((i + d) % 7))
        for d in [1, 2, 3]:
            c7[i] |= (1 << ((i + d) % 7))
    full = (1 << 7) - 1
    for name, adj in [("QR_7", qr7), ("C_7(1,2,3)", c7)]:
        # Uniform weights w = 1/7
        # Check 1-step, 2-step, 3-step peeling min |bad|
        min_b1 = 99
        min_b2 = 99
        min_b3 = 99
        for x in range(7):
            b1 = adj[x]
            r1 = full & ~(b1 | (1 << x))
            if is_acyclic(adj, r1):
                min_b1 = min(min_b1, bin(b1).count('1'))
            for y in range(7):
                if not ((r1 >> y) & 1):
                    continue
                b2 = adj[y] & r1
                r2 = r1 & ~(b2 | (1 << y))
                if is_acyclic(adj, r2):
                    min_b2 = min(min_b2, bin(b1 | b2).count('1'))
                for z in range(7):
                    if not ((r2 >> z) & 1):
                        continue
                    b3 = adj[z] & r2
                    r3 = r2 & ~(b3 | (1 << z))
                    if is_acyclic(adj, r3):
                        min_b3 = min(min_b3, bin(b1 | b2 | b3).count('1'))
        print(f"{name} (uniform w=1/7): min |bad| for 1-step={min_b1}/7, 2-step={min_b2}/7, 3-step={min_b3}/7")
        # Notice: for QR_7, d+=3, so |b1|=3, |r1|=3! If r1 is C3, |b2|=1 -> |b1|+|b2|=4 > 7/2!!
        # WAIT A SECOND! In QR_7, for EVERY x, r1 = T \ N+[x] is a C3 (since QR_7 is vertex-transitive and N-(x) is a C3)!
        # Let's check!
        r0 = full & ~(adj[0] | 1)
        print(f"  For {name}, R_0 = {[i for i in range(7) if (r0>>i)&1]}, acyclic={is_acyclic(adj, r0)}")

def test_delta3_zi_size1():
    # Check if |Z_i| = 1 and deg_{D_bar}(z) > 0 EVER fails to have a pair QK {z, k}!
    rng = random.Random(20261205)
    def is_sc(adj, n):
        full = (1 << n) - 1
        for s in range(n):
            vis = 1 << s
            q = [s]
            while q:
                u = q.pop()
                m = adj[u] & ~vis
                while m:
                    lsb = m & -m
                    vis |= lsb
                    q.append(lsb.bit_length() - 1)
                    m ^= lsb
            if vis != full:
                return False
        return True

    zi1_deg_gt0 = 0
    zi1_no_pair_qk = 0
    zi1_no_pair_qk_ex = None
    for n in [8, 9, 10, 11, 12]:
        for _ in range(4000):
            gbar = [0] * n
            deg = [0] * n
            for b in [1, 2, 3]:
                gbar[0] |= (1 << b); gbar[b] |= (1 << 0)
                deg[0] += 1; deg[b] += 1
            pairs = [(i, j) for i in range(1, n) for j in range(i + 1, n)]
            rng.shuffle(pairs)
            for u, v in pairs:
                if u in (1, 2, 3) and v in (1, 2, 3): continue
                if u == 4 and v in (1, 2, 3): continue
                if deg[u] < 3 and deg[v] < 3 and (gbar[u] & gbar[v]) == 0 and rng.random() < 0.25:
                    gbar[u] |= (1 << v); gbar[v] |= (1 << u)
                    deg[u] += 1; deg[v] += 1
            adj = [0] * n
            adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
            if (gbar[0] >> 4) & 1: continue
            adj[0] |= (1 << 4)
            for b in [1, 2, 3]: adj[4] |= (1 << b)
            for m in range(5, n):
                if not ((gbar[4] >> m) & 1):
                    if rng.random() < 0.85: adj[m] |= (1 << 4)
                    else: adj[4] |= (1 << m)
                if not ((gbar[0] >> m) & 1):
                    if (adj[4] >> m) & 1: adj[0] |= (1 << m)
                    else:
                        if rng.random() < 0.85: adj[m] |= (1 << 0)
                        else: adj[0] |= (1 << m)
            for i in range(1, n):
                for j in range(i + 1, n):
                    if (gbar[i] >> j) & 1: continue
                    if ((adj[i] >> j) & 1) or ((adj[j] >> i) & 1): continue
                    if rng.random() < 0.5: adj[i] |= (1 << j)
                    else: adj[j] |= (1 << i)
            full = (1 << n) - 1
            if (full & ~N2_closed(adj, 1 << 4)) != 1: continue
            if not is_sc(adj, n): continue
            for b in [1, 2, 3]:
                Z = full & ~N2_closed(adj, (1 << 0) | (1 << b))
                if bin(Z).count('1') == 1:
                    z = Z.bit_length() - 1
                    if gbar[z] != 0:
                        zi1_deg_gt0 += 1
                        ok = False
                        km = gbar[z]
                        while km:
                            klsb = km & -km
                            k = klsb.bit_length() - 1
                            km ^= klsb
                            if N2_closed(adj, (1 << z) | (1 << k)) == full:
                                ok = True
                                break
                        if not ok:
                            zi1_no_pair_qk += 1
                            if zi1_no_pair_qk_ex is None:
                                zi1_no_pair_qk_ex = (n, adj[:], b, z, gbar[z])
    print(f"|Z_i|=1 with deg>0: total={zi1_deg_gt0}, no_pair_qk={zi1_no_pair_qk}")
    if zi1_no_pair_qk_ex:
        print(f"  EX: {zi1_no_pair_qk_ex}")

if __name__ == "__main__":
    test_qr7_and_c7()
    test_delta3_zi_size1()
