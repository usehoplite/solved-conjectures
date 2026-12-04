from fractions import Fraction
import random
from probe_v1d_fsqk import exact_v1d_fsqk, is_source_free

rng = random.Random(777)

def gen_cograph_adj(n):
    # Random undirected cograph via cotree, then orient edges (possibly digons)
    if n == 1:
        return [0]
    k = rng.randint(1, n - 1)
    a1 = gen_cograph_adj(k)
    a2 = gen_cograph_adj(n - k)
    join = rng.random() < 0.6
    adj = [0] * n
    for i in range(k): adj[i] = a1[i]
    for i in range(n - k): adj[k + i] = a2[i] << k
    if join:
        for i in range(k):
            for j in range(k, n):
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    return adj

def orient_from_adj(n, adj, allow_digons=True):
    out = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                r = rng.random()
                if allow_digons and r < 0.2:
                    out[u] |= (1 << v)
                    out[v] |= (1 << u)
                elif r < 0.6:
                    out[u] |= (1 << v)
                else:
                    out[v] |= (1 << u)
    return out

def is_qt(n, out):
    for u in range(n):
        m = out[u]
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            m2 = out[v]
            while m2:
                w = (m2 & -m2).bit_length() - 1
                m2 &= m2 - 1
                if w != u:
                    if not (((out[u] >> w) & 1) or ((out[w] >> u) & 1)):
                        return False
    return True

# 1. Cographs
cog_tested = 0
cog_fsqk_fail = 0
cog_ex = None
for _ in range(800):
    n = rng.randint(3, 8)
    adj = gen_cograph_adj(n)
    out = orient_from_adj(n, adj, allow_digons=(rng.random() < 0.5))
    if not is_source_free(n, out): continue
    cog_tested += 1
    for t in range(n):
        v = exact_v1d_fsqk(n, out, t)
        if v > Fraction(1, 2):
            cog_fsqk_fail += 1
            if cog_ex is None: cog_ex = (n, list(out), t, v)
            break
print(f"Cographs tested={cog_tested}, V1D-FSQK>1/2 fails={cog_fsqk_fail}")
if cog_ex: print("  cograph V1D-FSQK>1/2 example:", cog_ex)

# 2. Quasi-transitive (check our 4-vertex example [6,5,8,0] - is it QT? 0->1,2; 1->0,2; 2->3: 0->2->3 no arc 0-3, not QT!)
# Generate QT digraphs by substitution into semicomplete or transitive digraphs!
qt_tested = 0
qt_fsqk_fail = 0
qt_ex = None
for _ in range(1000):
    # Build random semicomplete or transitive quotient of size q=2..5, substitute small QT
    q = rng.randint(2, 4)
    # quotient: either semicomplete or transitive
    q_out = [0] * q
    if rng.random() < 0.5:
        for i in range(q):
            for j in range(i + 1, q):
                r = rng.random()
                if r < 0.2: q_out[i] |= (1 << j); q_out[j] |= (1 << i)
                elif r < 0.6: q_out[i] |= (1 << j)
                else: q_out[j] |= (1 << i)
    else:
        for i in range(q):
            for j in range(i + 1, q):
                if rng.random() < 0.7: q_out[i] |= (1 << j)
    sizes = [rng.randint(1, 2) for _ in range(q)]
    n = sum(sizes)
    if n < 3 or n > 8: continue
    out = [0] * n
    off = []
    c = 0
    for s in sizes:
        off.append(c)
        c += s
    for i in range(q):
        if sizes[i] == 2 and rng.random() < 0.5:
            # add arc or digon inside
            if rng.random() < 0.5: out[off[i]] |= (1 << (off[i]+1))
            else: out[off[i]] |= (1 << (off[i]+1)); out[off[i]+1] |= (1 << off[i])
        for j in range(q):
            if (q_out[i] >> j) & 1:
                for a in range(sizes[i]):
                    for b in range(sizes[j]):
                        out[off[i]+a] |= (1 << (off[j]+b))
    if not is_source_free(n, out) or not is_qt(n, out): continue
    qt_tested += 1
    for t in range(n):
        v = exact_v1d_fsqk(n, out, t)
        if v > Fraction(1, 2):
            qt_fsqk_fail += 1
            if qt_ex is None: qt_ex = (n, list(out), t, v)
            break
print(f"QT tested={qt_tested}, V1D-FSQK>1/2 fails={qt_fsqk_fail}")
if qt_ex: print("  QT V1D-FSQK>1/2 example:", qt_ex)

# Check if our n=4 V1D-FSQK=1 example [6, 5, 8, 0] is 3-colorable / 2-KP / cograph!
# [6,5,8,0]: 0<->1, 0->2, 1->2, 2->3. Underlying graph: K3 on {0,1,2} plus pendant edge 2-3!
# That is 3-colorable (hence 4-colorable, hence 2-KP!), NOT a cograph (wait: P4? 0-2-3 no, 0-1-2-3 has no P4! It IS a cograph? Wait: {0,1,2} is K3, 3 is only adj to 2: 0-2-3 and 0-1-2: no induced P4! It's a paw graph, which IS a cograph: (K2 U K1) v K1 -> wait: 2 is universal! 2 is adj to 0, 1, 3!! So {0,1,3} = K2 U K1, joined to {2}!)
print("Check [6,5,8,0] (paw graph = (K2 U K1) v K1, 3-colorable cograph): V1D-FSQK at t=3 =", exact_v1d_fsqk(4, [6,5,8,0], 3))
