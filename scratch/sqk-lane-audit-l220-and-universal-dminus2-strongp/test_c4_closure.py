import random
from fractions import Fraction

def nplus_closed(out, S):
    r = S
    t = S
    while t:
        lb = t & -t
        u = lb.bit_length() - 1
        t ^= lb
        r |= out[u]
    return r

def check_alpha2(n, out):
    adj = [out[i] | sum((1 << j) for j in range(n) if out[j] & (1 << i)) for i in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            if adj[a] & (1 << b): continue
            for c in range(b + 1, n):
                if not ((adj[a] & (1 << c)) or (adj[b] & (1 << c))):
                    return False
    return True

def generate_c4_proxy_graphs(num_target=60, seed=20261205):
    rng = random.Random(seed)
    patterns = []
    for out_k in range(16):
        for in_k in range(16):
            adj = out_k | in_k
            if not (adj & 0b0101) or not (adj & 0b1010): continue
            ok = True
            for i in range(4):
                j = (i + 1) % 4
                if (in_k & (1 << i)) and (out_k & (1 << j)):
                    ok = False; break
            if ok:
                patterns.append((in_k, out_k))
    k0_pats = [p for p in patterns if p[0] == 0]

    graphs = []
    for mode in range(3):
        found_mode = 0
        attempts = 0
        while found_mode < num_target // 3 and attempts < 5000:
            attempts += 1
            k_sz = rng.randint(1, 5)
            n = 4 + k_sz
            out = [0] * n
            inn = [0] * n
            for u, v in [(1,0),(2,1),(3,2),(0,3)]:
                out[u] |= 1 << v; inn[v] |= 1 << u
            for k in range(4, n):
                if mode == 0:
                    ik, ok_m = rng.choice(patterns)
                elif mode == 1:
                    ik, ok_m = rng.choice(k0_pats if k == 4 else patterns)
                else:
                    ik, ok_m = rng.choice(k0_pats if k <= min(5, n-1) else patterns)
                for b in range(4):
                    if ik & (1 << b): out[b] |= 1 << k; inn[k] |= 1 << b
                    if ok_m & (1 << b): out[k] |= 1 << b; inn[b] |= 1 << k
            for i in range(4, n):
                for j in range(i + 1, n):
                    r = rng.randint(0, 3)
                    if r == 0: out[i] |= 1 << j; inn[j] |= 1 << i
                    elif r == 1: out[j] |= 1 << i; inn[i] |= 1 << j
                    elif r == 2:
                        out[i] |= 1 << j; inn[j] |= 1 << i
                        out[j] |= 1 << i; inn[i] |= 1 << j
            if any(inn[v] == 0 for v in range(n)): continue
            if not check_alpha2(n, out): continue
            full = (1 << n) - 1
            kings = [v for v in range(n) if nplus_closed(out, nplus_closed(out, 1 << v)) == full]
            if kings != list(range(4, n)): continue
            p_ok = True
            for b, z in [(0,1),(1,2),(2,3),(3,0)]:
                if not (out[z] & (1 << b)) or (out[b] & (1 << z)) or (out[b] & inn[z]):
                    p_ok = False; break
            if not p_ok: continue
            q02 = (nplus_closed(out, nplus_closed(out, (1<<0)|(1<<2))) == full)
            q13 = (nplus_closed(out, nplus_closed(out, (1<<1)|(1<<3))) == full)
            gmode = 0 if (q02 and q13) else (1 if (q02 ^ q13) else 2)
            if gmode == mode:
                graphs.append((n, out, inn, q02, q13))
                found_mode += 1
    return graphs

graphs = generate_c4_proxy_graphs(60)
cnts = [0, 0, 0]
for n, out, inn, q02, q13 in graphs:
    m = 0 if (q02 and q13) else (1 if (q02 ^ q13) else 2)
    cnts[m] += 1
print(f"Generated {len(graphs)} C4-proxy graphs: CaseA(both)={cnts[0]}, CaseB(one)={cnts[1]}, CaseC(neither)={cnts[2]}")

for idx, (n, out, inn, q02, q13) in enumerate(graphs):
    if q02 and q13: continue
    full = (1 << n) - 1
    miss0 = [v for v in range(n) if not (nplus_closed(out, nplus_closed(out, (1<<0)|(1<<2))) & (1<<v))]
    miss1 = [v for v in range(n) if not (nplus_closed(out, nplus_closed(out, (1<<1)|(1<<3))) & (1<<v))]
    for v in miss0:
        assert (inn[v] & 15) == 0, "miss0 vertex has in-neighbor in B!"
        ok0 = bool((out[v] & (1<<0)) and not (out[0] & (1<<v)) and (out[0] & inn[v]) == 0)
        ok2 = bool((out[v] & (1<<2)) and not (out[2] & (1<<v)) and (out[2] & inn[v]) == 0)
        assert ok0 or ok2, "miss0 vertex is NOT a proxy for 0 or 2!"
    for v in miss1:
        assert (inn[v] & 15) == 0, "miss1 vertex has in-neighbor in B!"
        ok1 = bool((out[v] & (1<<1)) and not (out[1] & (1<<v)) and (out[1] & inn[v]) == 0)
        ok3 = bool((out[v] & (1<<3)) and not (out[3] & (1<<v)) and (out[3] & inn[v]) == 0)
        assert ok1 or ok3, "miss1 vertex is NOT a proxy for 1 or 3!"
print("All Case B & C structural proxy assertions PASSED!")
