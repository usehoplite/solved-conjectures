from itertools import combinations

qr7 = {1, 2, 4}
p7 = [0] * 7
for i in range(7):
    for j in range(7):
        if i != j and (j - i) % 7 in qr7:
            p7[i] |= (1 << j)

valid_S = []
for comb in combinations(range(7), 3):
    m = sum(1 << x for x in comb)
    comp = 127 ^ m
    has_src = any(((p7[i] | (1 << i)) & comp) == comp for i in range(7) if (comp >> i) & 1)
    if not has_src:
        valid_S.append(m)

# For each ordered 3-cycle T = (S1, S2, S3) of valid_S, find which Sv in valid_S it kills!
# Also find which g in P_7 it kills!
def killed_by_3cycle(S1, S2, S3):
    killed_Sv = set()
    for Sv in valid_S:
        Gv = 127 ^ Sv
        ok = True
        for g in range(7):
            if not ((Gv >> g) & 1): continue
            Ng = ((1 << g) | p7[g]) & Gv
            k1 = ((Ng & ~S1) == 0) and ((S3 >> g) & 1)
            k2 = ((Ng & ~S2) == 0) and ((S1 >> g) & 1)
            k3 = ((Ng & ~S3) == 0) and ((S2 >> g) & 1)
            if not (k1 or k2 or k3):
                ok = False
                break
        if ok:
            killed_Sv.add(Sv)
    return killed_Sv

# Check max number of Sv killed by a single 3-cycle (S1, S2, S3)
# And check if there is ANY directed graph on 3-cycles where T_a kills all 3 elements of T_b!
kill_map = {}
max_k = 0
for S1 in valid_S:
    for S2 in valid_S:
        for S3 in valid_S:
            ks = killed_by_3cycle(S1, S2, S3)
            if ks:
                kill_map[(S1, S2, S3)] = ks
                if len(ks) > max_k: max_k = len(ks)

print(f"3-cycles killing >=1 valid Sv: {len(kill_map)}, max #Sv killed by one 3-cycle: {max_k}")

# Build directed graph on 3-cycles: T -> T' iff all 3 elements of T' are in kill_map[T]!
edges = 0
adj_T = {}
for T, ks in kill_map.items():
    nbrs = []
    # T' = (a, b, c) with a,b,c in ks AND T' in kill_map
    ks_list = list(ks)
    for a in ks_list:
        for b in ks_list:
            for c in ks_list:
                if (a, b, c) in kill_map:
                    nbrs.append((a, b, c))
    if nbrs:
        adj_T[T] = nbrs
        edges += len(nbrs)
print(f"Directed edges T -> T' (where T kills all 3 vertices of T'): {edges}, active 3-cycles: {len(adj_T)}")

# Check if there is ANY cycle in adj_T!
# Standard DFS cycle detection
state = {}
parent = {}
cycle_found = None
for start in list(adj_T.keys()):
    if state.get(start, 0) != 0: continue
    stack = [(start, iter(adj_T.get(start, [])))]
    state[start] = 1
    while stack and not cycle_found:
        u, it = stack[-1]
        try:
            v = next(it)
            if state.get(v, 0) == 1:
                # Found cycle!
                cyc = [v]
                for node, _ in reversed(stack):
                    cyc.append(node)
                    if node == v: break
                cyc.reverse()
                cycle_found = cyc
                break
            elif state.get(v, 0) == 0:
                state[v] = 1
                stack.append((v, iter(adj_T.get(v, []))))
        except StopIteration:
            state[u] = 2
            stack.pop()
    if cycle_found:
        break

print(f"Cycle of 3-cycles found? {cycle_found is not None}")
if cycle_found:
    print(f"  Cycle length: {len(cycle_found)-1}")
    for T in cycle_found[:-1]:
        print("   ", [[i for i in range(7) if (s >> i) & 1] for s in T])
