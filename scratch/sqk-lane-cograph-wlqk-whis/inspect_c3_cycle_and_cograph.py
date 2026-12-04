n = 9
w = [21, 28, 27, 21, 28, 27, 21, 28, 27]
arcs = [
    (0,2),(0,4),(0,6),(0,7),
    (1,0),(1,4),(1,5),
    (2,1),
    (3,0),(3,1),(3,5),(3,7),
    (4,3),(4,7),(4,8),
    (5,4),
    (6,1),(6,3),(6,4),(6,8),
    (7,1),(7,2),(7,6),
    (8,7),
]

out = [set() for _ in range(n)]
inn = [set() for _ in range(n)]
und = [set() for _ in range(n)]
for u, v in arcs:
    out[u].add(v); inn[v].add(u)
    und[u].add(v); und[v].add(u)

has_digon = any(u in out[v] for u in range(n) for v in out[u])
sources = [u for u in range(n) if len(inn[u]) == 0]
sinks = [u for u in range(n) if len(out[u]) == 0]
print(f"G9_maxdiff: n={n}, |A|={len(arcs)}, has_digon={has_digon}, sources={sources}, sinks={sinks}")

def closed_out(S):
    C = set(S)
    for u in S: C |= out[u]
    return C

def exact_violators(S):
    C = closed_out(S)
    U = set(range(n)) - C
    best_def = 0
    violators = []
    U_list = sorted(U)
    for mask in range(1, 1 << len(U_list)):
        A = {U_list[i] for i in range(len(U_list)) if (mask >> i) & 1}
        nbrC = set()
        for a in A: nbrC |= (und[a] & C)
        d = sum(w[a] for a in A) - sum(w[c] for c in nbrC)
        if d > best_def:
            best_def = d
            violators = [A]
        elif d == best_def and d > 0:
            violators.append(A)
    if best_def == 0:
        return 0, None, None, []
    minA = set.intersection(*violators)
    maxA = set.union(*violators)
    return best_def, minA, maxA, violators

def det_lane56_maxdiff(A):
    R = set(A)
    I = set()
    trace = []
    while R:
        diffs = []
        for v in sorted(R):
            np = (out[v] | {v}) & R
            nm = inn[v] & R
            diff = sum(w[x] for x in np) - sum(w[x] for x in nm)
            diffs.append((diff, v))
        max_d = max(d for d, _ in diffs)
        ties = [v for d, v in diffs if d == max_d]
        v = ties[0]
        trace.append((sorted(R), diffs, ties, v))
        I.add(v)
        R -= ({v} | und[v])
    return I, trace

for use_max in [False, True]:
    print(f"\n--- Trace use_maxA={use_max} from S={{1}} ---")
    S = {1}
    for step in range(4):
        C = closed_out(S)
        U = set(range(n)) - C
        d, minA, maxA, viols = exact_violators(S)
        A = maxA if use_max else minA
        IA, trace = det_lane56_maxdiff(A)
        B = {u for u in S if any(u in und[a] for a in IA)}
        S_next = (S - B) | IA
        print(f"Step {step}: S={sorted(S)}, C={sorted(C)}, U={sorted(U)}, def={d}, minA={sorted(minA)}, maxA={sorted(maxA)}, #max_viols={len(viols)}")
        for R_st, diffs, ties, chosen in trace:
            print(f"   peel R={R_st}: diffs={[(v,df) for df,v in diffs]}, ties={ties}, chosen={chosen}")
        print(f"   IA={sorted(IA)}, B={sorted(B)} -> S_next={sorted(S_next)}")
        S = S_next
