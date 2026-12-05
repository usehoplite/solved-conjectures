import random
from fractions import Fraction
from test_probes import exact_jss_lp, get_qks

def is_sc(n, out):
    full = (1<<n) - 1
    vis = 1; fr = 1
    while fr:
        nxt = 0
        for u in range(n):
            if (fr>>u)&1: nxt |= out[u]
        fr = nxt & ~vis
        vis |= fr
    if vis != full: return False
    inm = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u]>>v)&1: inm[v] |= (1<<u)
    vis = 1; fr = 1
    while fr:
        nxt = 0
        for u in range(n):
            if (fr>>u)&1: nxt |= inm[u]
        fr = nxt & ~vis
        vis |= fr
    return vis == full

def is_alpha_le_2(n, out):
    adj = [0]*n
    for u in range(n):
        adj[u] = out[u] | (1<<u)
    for u in range(n):
        for v in range(n):
            if (out[u]>>v)&1: adj[v] |= (1<<u)
    full = (1<<n) - 1
    for i in range(n):
        ni = full & ~adj[i]
        for j in range(i+1, n):
            if (ni>>j)&1:
                if (ni & ~adj[j]) != 0:
                    return False
    return True

def diam_ge_3(n, out):
    full = (1<<n) - 1
    for u in range(n):
        r1 = (1<<u) | out[u]
        r2 = r1
        for v in range(n):
            if (r1>>v)&1: r2 |= out[v]
        if r2 != full:
            return True
    return False

def has_gen_in_dom(n, out):
    inm = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u]>>v)&1: inm[v] |= (1<<u)
    for u in range(n):
        for v in range(n):
            if not ((out[u]>>v)&1): continue
            need = inm[u] & ~(1<<v)
            if (need & ~inm[v]) != 0: continue
            sf = True
            for w in range(n):
                if w != v and (inm[w] & ~(1<<v)) == 0:
                    sf = False; break
            if sf: return True
    return False

def has_strong_p(n, qks):
    full = (1<<n) - 1
    for i in range(len(qks)):
        q1, r1 = qks[i]
        for j in range(i+1, len(qks)):
            q2, r2 = qks[j]
            if (q1 & q2) == 0 and (r1 | r2) == full:
                return True
    return False

def gen_random_alpha2_sc(n, rng, digon_prob=0.15):
    # Start from a C_5 blowup or random complement of triangle-free graph
    # Even simpler: start with a random tournament + digons, then delete some edges while keeping alpha<=2
    out = [0]*n
    for i in range(n):
        for j in range(i+1, n):
            r = rng.random()
            if r < 0.45: out[i] |= (1<<j)
            elif r < 0.90: out[j] |= (1<<i)
            else:
                out[i] |= (1<<j); out[j] |= (1<<i)
    # Try deleting random edges keeping alpha<=2
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    rng.shuffle(pairs)
    for i, j in pairs:
        if rng.random() < 0.35:
            old_i, old_j = out[i], out[j]
            out[i] &= ~(1<<j)
            out[j] &= ~(1<<i)
            if not is_alpha_le_2(n, out):
                out[i], out[j] = old_i, old_j
    return out

rng = random.Random(12345)
for n in [7, 8, 9]:
    found = 0
    non_sp = 0
    min_y = Fraction(1, 1)
    min_ex = None
    case_b_only = 0
    for _ in range(4000):
        out = gen_random_alpha2_sc(n, rng)
        if not is_sc(n, out): continue
        if not diam_ge_3(n, out): continue
        if has_gen_in_dom(n, out): continue
        found += 1
        qks = get_qks(n, out)
        sp = has_strong_p(n, qks)
        if not sp:
            non_sp += 1
        ok, y_val, p_vals = exact_jss_lp(n, qks)
        if y_val < min_y:
            min_y = y_val
            min_ex = (list(out), qks, p_vals, sp)
        # Check if Case B only (every dist>=3 pair (x,y) has y->x)
        full = (1<<n)-1
        has_case_a = False
        for x in range(n):
            r1 = (1<<x) | out[x]
            r2 = r1
            for v in range(n):
                if (r1>>v)&1: r2 |= out[v]
            far = full & ~r2
            for y in range(n):
                if (far>>y)&1 and not ((out[y]>>x)&1):
                    has_case_a = True
        if not has_case_a:
            case_b_only += 1
    print(f"n={n}: found={found} (diam>=3, no-GenInDom, alpha<=2 SC), case_B_only={case_b_only}, non_SP={non_sp}, min_y={min_y}")
    if min_ex:
        out_e, qks_e, p_e, sp_e = min_ex
        print(f"  tightest out={out_e}, #QKs={len(qks_e)}, SP={sp_e}")
        if p_e:
            supp = [(p_e[i], [v for v in range(n) if (qks_e[i][0]>>v)&1]) for i in range(len(p_e)) if p_e[i] > 0]
            print(f"  JSS dist: {supp}")
