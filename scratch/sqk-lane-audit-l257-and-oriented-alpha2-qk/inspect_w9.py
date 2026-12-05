from itertools import combinations
from probe_init import decode_adj, closed_out, two_out

def is_acyclic(verts, out):
    verts = set(verts)
    indeg = {v: 0 for v in verts}
    for u in verts:
        for v in out[u]:
            if v in verts:
                indeg[v] += 1
    q = [v for v in verts if indeg[v] == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        for v in out[u]:
            if v in verts:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(verts)

def is_sf(verts, out):
    verts = set(verts)
    for v in verts:
        if not any(v in out[u] for u in verts):
            return False
    return True

def is_2dicolorable(verts, out):
    verts = list(verts)
    m = len(verts)
    for mask in range(1 << m):
        a = [verts[i] for i in range(m) if (mask >> i) & 1]
        b = [verts[i] for i in range(m) if not ((mask >> i) & 1)]
        if is_acyclic(a, out) and is_acyclic(b, out):
            return True
    return False

def is_indep(out, S):
    for u in S:
        for v in S:
            if u != v and (v in out[u] or u in out[v]):
                return False
    return True

def find_qks_in_sub(verts, out):
    verts = sorted(verts)
    vset = set(verts)
    qks = []
    for r in range(1, len(verts) + 1):
        for comb in combinations(verts, r):
            if not is_indep(out, comb):
                continue
            c1 = set(comb)
            for u in comb: c1 |= (out[u] & vset)
            c2 = set(c1)
            for u in c1: c2 |= (out[u] & vset)
            if c2 == vset:
                qks.append(comb)
    return qks

def analyze_w9(name, adj):
    n, out = decode_adj(adj)
    print(f"=== {name} ===")
    # Find all partitions V = W u R where R is acyclic (V_2), D[W] is SF and 2-dicolorable
    for rsize in range(1, n):
        for R in combinations(range(n), rsize):
            Rset = set(R)
            Wset = set(range(n)) - Rset
            if not is_acyclic(Rset, out): continue
            if not is_sf(Wset, out): continue
            if not is_2dicolorable(Wset, out): continue
            # Find Strong-P pair (Q0, Q1) in D[W]
            qks = find_qks_in_sub(Wset, out)
            sp_pairs = []
            for i in range(len(qks)):
                for j in range(i + 1, len(qks)):
                    q0, q1 = set(qks[i]), set(qks[j])
                    if q0 & q1: continue
                    c0 = set(q0)
                    for u in q0: c0 |= (out[u] & Wset)
                    c1 = set(q1)
                    for u in q1: c1 |= (out[u] & Wset)
                    if (c0 | c1) == Wset:
                        sp_pairs.append((qks[i], qks[j]))
            if sp_pairs:
                print(f"  Valid SF-W: W={sorted(Wset)}, R={sorted(Rset)}, #SP_pairs={len(sp_pairs)}, sample={sp_pairs[:3]}")
                # Check each SP pair for M_0, M_1 (uncovered in R)
                for q0, q1 in sp_pairs[:3]:
                    for side, Qw in enumerate([q0, q1]):
                        U = set(range(n)) - two_out(out, Qw)
                        # Check if U subset R
                        # Out-kernel of D[U] (since U subset R is acyclic, unique out-kernel K = sources of D[U]!)
                        # Wait: out-kernel of acyclic digraph is unique: iteratively take sinks? No, out-kernel = independent set K s.t. K -> V\K,
                        # i.e. every v not in K has an arc FROM K! In an acyclic digraph, sources have no in-neighbors so must be in K!
                        rem = set(U)
                        M = set()
                        while rem:
                            srcs = {v for v in rem if not any(v in out[u] for u in rem)}
                            M |= srcs
                            rem -= srcs
                            for s in srcs: rem -= (out[s] & rem)
                        # Blocked vertices in Qw: vertices in Qw that have an arc to M or from M
                        B = {q for q in Qw if any(m in out[q] or q in out[m] for m in M)}
                        #Wait: M is outside N^{++}[Qw], so no q in Qw has arc to M! Only M -> Qw can happen!
                        B_from = {q for q in Qw if any(q in out[m] for m in M)}
                        print(f"    SP={q0}/{q1} side{side} Qw={Qw}: U={sorted(U)}, M={sorted(M)}, B={sorted(B_from)}")
                break
        else:
            continue
        break

analyze_w9("W_9^cyc", [6,300,80,288,3,12,182,32,2])
analyze_w9("W_9^noOK", [16,384,16,320,296,15,273,16,33])
