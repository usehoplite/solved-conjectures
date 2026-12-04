import random
from probe_all_t2 import all_qks, get_in, reach1_set

# Test 1: Check ALL digraphs on n=3, 4, and random n=5, 6 for a pair (v0, v2)
# such that NO QK of D2 (of ANY size) 1-dominates both v0 and v2!
# Note: D2 does NOT even need to be source-free! Because E_m -> (V2 \ {v0}) supplies in-arcs to every v != v0!
# Only v0 needs an in-neighbor in D2 (since v0 -> E_m, v0 has no in-neighbor from E_m)!

def has_no_pair_1dom(n, out, require_v0_in=True):
    in_m = get_in(n, out)
    qks = all_qks(n, out)
    for v0 in range(n):
        if require_v0_in and in_m[v0] == 0:
            continue
        in0 = in_m[v0] | (1 << v0)
        for v2 in range(n):
            if v2 == v0: continue
            in2 = in_m[v2] | (1 << v2)
            # check if ANY q in qks hits both in0 and in2
            if not any((q & in0) and (q & in2) for q in qks):
                return (v0, v2)
    return None

# Check n=3, 4 random/exhaustive (for n=3 exhaustive is 2^6=64, n=4 is 2^12=4096!)
found_3 = None
for bits in range(1 << 6):
    out = [0, 0, 0]
    idx = 0
    for u in range(3):
        for v in range(3):
            if u != v:
                if (bits >> idx) & 1: out[u] |= (1 << v)
                idx += 1
    res = has_no_pair_1dom(3, out)
    if res:
        found_3 = (out, res)
        break
print("n=3 found:", found_3)

found_4 = []
for bits in range(1 << 12):
    out = [0, 0, 0, 0]
    idx = 0
    for u in range(4):
        for v in range(4):
            if u != v:
                if (bits >> idx) & 1: out[u] |= (1 << v)
                idx += 1
    res = has_no_pair_1dom(4, out)
    if res:
        found_4.append((out, res))
        if len(found_4) >= 5:
            break
print("n=4 found count (capped 5):", len(found_4))
for out, (v0, v2) in found_4:
    # check if P4-free (cograph) in underlying undirected graph!
    adj = [0]*4
    for u in range(4):
        for v in range(4):
            if ((out[u]>>v)&1) or ((out[v]>>u)&1):
                adj[u] |= (1<<v)
    # P4 on 4 vertices has degrees (1,2,2,1)
    degs = sorted(adj[u].bit_count() for u in range(4))
    is_cograph = (degs != [1, 2, 2, 1])
    # check oriented
    ori = all(not (((out[u]>>v)&1) and ((out[v]>>u)&1)) for u in range(4) for v in range(4))
    print(f"  out={out}, (v0,v2)=({v0},{v2}), is_cograph={is_cograph}, oriented={ori}, degs={degs}")
