import time
from itertools import permutations

# Super-fast pure-Python QK + certificate checker for n=9, alpha<=2
def check_h_tilde_9(adj, heavy_mask):
    """
    Check if Q_0 (avoiding vertex 1) satisfies:
    - single QK covers heavy_mask, OR
    - two QKs cover all 9 vertices (Strong-P), OR
    - three QKs cover heavy_mask >= 2 times and all 9 vertices >= 1 time.
    """
    a0, a1, a2, a3, a4, a5, a6, a7, a8 = adj
    # Quick inline N2 computation using adj tuple
    covs = []
    # Size-1 QKs (u != 1)
    for u in (0, 2, 3, 4, 5, 6, 7, 8):
        n1 = (1 << u) | adj[u]
        n2 = n1
        m = n1
        while m:
            lb = m & -m
            n2 |= adj[lb.bit_length() - 1]
            m ^= lb
        if n2 == 511:
            if (n1 & heavy_mask) == heavy_mask:
                return True
            covs.append(n1)
    # Size-2 QKs (u < v, neither is 1, non-adjacent)
    # Note: u=0 is ONLY non-adjacent to B!
    for idx_i, u in enumerate((0, 2, 3, 4, 5, 6, 7, 8)):
        au = adj[u]
        bu = 1 << u
        for v in (0, 2, 3, 4, 5, 6, 7, 8)[idx_i + 1:]:
            if ((au >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            n1 = bu | (1 << v) | au | adj[v]
            n2 = n1
            m = n1
            while m:
                lb = m & -m
                n2 |= adj[lb.bit_length() - 1]
                m ^= lb
            if n2 == 511:
                if (n1 & heavy_mask) == heavy_mask:
                    return True
                covs.append(n1)
    # Check Strong-P (2 QKs)
    k = len(covs)
    for i in range(k):
        ci = covs[i]
        for j in range(i + 1, k):
            if (ci | covs[j]) == 511:
                return True
    # Check 3-QK weighted cover
    for i in range(k):
        ci = covs[i]
        for j in range(i + 1, k):
            cj = covs[j]
            z = 511 ^ (ci | cj)
            if z & heavy_mask:
                continue
            need = z | ((ci ^ cj) & heavy_mask)
            for l in range(j + 1, k):
                if (covs[l] & need) == need:
                    return True
    return False

# Quick timing on (3, 1, 4) Branch 1 (aM = 0000) for M4 = C4 / T4 (first 5 M4s)
def get_all_4_alpha2():
    pairs = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    seen = set()
    res = []
    for code in range(729):
        adj = [0, 0, 0, 0]
        x = code
        for u, v in pairs:
            t = x % 3; x //= 3
            if t == 1: adj[u] |= 1 << v
            elif t == 2: adj[v] |= 1 << u
        bad = False
        for i in range(4):
            for j in range(i+1, 4):
                for k in range(j+1, 4):
                    m = (1<<i)|(1<<j)|(1<<k)
                    if (adj[i]&m)==0 and (adj[j]&m)==0 and (adj[k]&m)==0:
                        bad = True; break
                if bad: break
            if bad: break
        if bad: continue
        best = None
        for p in permutations(range(4)):
            g = [0, 0, 0, 0]
            for u in range(4):
                au = adj[p[u]]
                gu = 0
                for v in range(4):
                    if (au >> p[v]) & 1: gu |= 1 << v
                g[u] = gu
            gt = tuple(g)
            if best is None or gt < best:
                best = gt
        if best not in seen:
            seen.add(best)
            res.append(best)
    return res

t0 = time.time()
M4s = get_all_4_alpha2()
C3 = (2, 4, 1)
ab_mask = (1<<1)|(1<<2)|(1<<3)|(1<<4)
tot = 0; fails = 0
for mi, Mg in enumerate(M4s[:8]):
    nes = []
    for u in range(4):
        for v in range(u+1, 4):
            if not ((Mg[u]>>v)&1) and not ((Mg[v]>>u)&1):
                nes.append((1<<u)|(1<<v))
    states = []
    for t0_ in range(3):
      for t1_ in range(3):
        for t2_ in range(3):
          for t3_ in range(3):
            nm = (1 if t0_==0 else 0)|(2 if t1_==0 else 0)|(4 if t2_==0 else 0)|(8 if t3_==0 else 0)
            if any((nm & nem) == nem for nem in nes): continue
            tm = (1 if t0_==1 else 0)|(2 if t1_==1 else 0)|(4 if t2_==1 else 0)|(8 if t3_==1 else 0)
            mt = (1 if t0_==2 else 0)|(2 if t1_==2 else 0)|(4 if t2_==2 else 0)|(8 if t3_==2 else 0)
            states.append((tm, mt))
    S = len(states)
    min_in = [sum((Mg[u]>>v)&1 for u in range(4)) for v in range(4)]
    for s0 in range(S):
        bm0, mb0 = states[s0]
        for s1 in range(s0, S):
            bm1, mb1 = states[s1]
            for s2 in range(s0, S):
                bm2, mb2 = states[s2]
                if (min_in[0] + (bm0&1) + (bm1&1) + (bm2&1) < 2 or
                    min_in[1] + ((bm0>>1)&1) + ((bm1>>1)&1) + ((bm2>>1)&1) < 2 or
                    min_in[2] + ((bm0>>2)&1) + ((bm1>>2)&1) + ((bm2>>2)&1) < 2 or
                    min_in[3] + ((bm0>>3)&1) + ((bm1>>3)&1) + ((bm2>>3)&1) < 2):
                    continue
                adj = (
                    2, 0,
                    (C3[0]<<2)|(bm0<<5), (C3[1]<<2)|(bm1<<5), (C3[2]<<2)|(bm2<<5),
                    1|(Mg[0]<<5)|((mb0&1)<<2)|((mb1&1)<<3)|((mb2&1)<<4),
                    1|(Mg[1]<<5)|(((mb0>>1)&1)<<2)|(((mb1>>1)&1)<<3)|(((mb2>>1)&1)<<4),
                    1|(Mg[2]<<5)|(((mb0>>2)&1)<<2)|(((mb1>>2)&1)<<3)|(((mb2>>2)&1)<<4),
                    1|(Mg[3]<<5)|(((mb0>>3)&1)<<2)|(((mb1>>3)&1)<<3)|(((mb2>>3)&1)<<4),
                )
                tot += 1
                if not check_h_tilde_9(adj, ab_mask):
                    fails += 1
dt = time.time() - t0
print(f"First 8/33 M4s Branch 1: tot={tot}, fails={fails} in {dt:.2f}s ({tot/max(dt,1e-9):.0f}/s)")
