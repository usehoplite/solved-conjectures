import random
from probe_all_t2 import all_qks, get_in

def has_no_pair_1dom(n, out):
    in_m = get_in(n, out)
    qks = all_qks(n, out)
    for v0 in range(n):
        if in_m[v0] == 0:
            continue
        in0 = in_m[v0] | (1 << v0)
        for v2 in range(n):
            if v2 == v0: continue
            in2 = in_m[v2] | (1 << v2)
            if not any((q & in0) and (q & in2) for q in qks):
                return (v0, v2)
    return None

def is_p4_free(n, out):
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if ((out[u]>>v)&1) or ((out[v]>>u)&1):
                adj[u] |= (1<<v)
    for a in range(n):
        for b in range(n):
            if b == a or not ((adj[a]>>b)&1): continue
            for c in range(n):
                if c in (a,b) or not ((adj[b]>>c)&1) or ((adj[a]>>c)&1): continue
                for d in range(n):
                    if d in (a,b,c) or not ((adj[c]>>d)&1) or ((adj[a]>>d)&1) or ((adj[b]>>d)&1): continue
                    return False
    return True

random.seed(42)
found_gen = []
found_cog = []
for trial in range(4000):
    n = random.choice([5, 6])
    out = [0] * n
    p = random.uniform(0.25, 0.55)
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                out[u] |= (1 << v)
    res = has_no_pair_1dom(n, out)
    if res:
        cog = is_p4_free(n, out)
        ori = all(not (((out[u]>>v)&1) and ((out[v]>>u)&1)) for u in range(n) for v in range(n))
        if len(found_gen) < 3:
            found_gen.append((n, out, res, cog, ori))
        if cog and len(found_cog) < 3:
            found_cog.append((n, out, res, cog, ori))

print(f"General found: {len(found_gen)}, Cograph found: {len(found_cog)}")
for x in found_gen:
    print("  GEN:", x)

# Also directly sample random cographs on n=5, 6, 7!
from probe_cograph_join import random_cograph
cog_hits = []
for trial in range(4000):
    n = random.choice([5, 6, 7])
    out = random_cograph(n, p_join=0.55, p_digon=0.2)
    res = has_no_pair_1dom(n, out)
    if res:
        ori = all(not (((out[u]>>v)&1) and ((out[v]>>u)&1)) for u in range(n) for v in range(n))
        cog_hits.append((n, out, res, ori))
        if len(cog_hits) >= 5:
            break
print(f"Direct cograph sampling hits: {len(cog_hits)}")
for x in cog_hits:
    print("  COG:", x)
