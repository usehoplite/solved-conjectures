import random
from fractions import Fraction

def Nplus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return frozenset(res)

def Npp_closed(adj, S):
    return Nplus_closed(adj, Nplus_closed(adj, S))

def all_qks(n, adj):
    full = frozenset(range(n))
    qks = []
    for u in range(n):
        if Npp_closed(adj, {u}) == full:
            qks.append(frozenset({u}))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                if Npp_closed(adj, {u, v}) == full:
                    qks.append(frozenset({u, v}))
    return qks

def get_blockers(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    return {x: in_adj[x] - Npp_closed(adj, {x}) for x in range(n)}

def build_H10_star():
    # Construct a canonical symmetric blocked co-bipartite digraph on n=10 (S1={0..4}, S2={5..9})
    # where vertex 0 has 3 blockers {1,2,3} forming a 3-cycle in S1, and 0 -> 4 in S1,
    # and 0 is non-adjacent to {5,6,7} in S2 (forming a 3-cycle!) with 5->1, 6->2, 7->3 (and 1->6,7; 2->5,7; 3->5,6)!
    # Let's check! If {5,6,7} is a 3-cycle: 5->6->7->5, then every king of M(0)={5,6,7} is one of 5,6,7.
    # If 5->1, 6->2, 7->3, and 1->2->3->1:
    #   {0, 5}: 5->1->2 (2 steps), 5->6->2 (2 steps), can 5 reach 3 in <=2?
    #   If 5->1 and 1->2->3, dist(5,3)=3! So if 6->3 is NOT present, {0,5} does NOT reach 3 in <=2!
    #   Wait: 5->6 and 6->2, 5->1->2, so if 5 doesn't reach 3 in <=2, then {0,5}, {0,6}, {0,7} are ALL NOT QKs!
    #   So 0 is OUTSIDE union(Q(D))!!
    # Let's build this exact 10-vertex co-bipartite digraph!
    n = 10
    adj = [set() for _ in range(n)]
    # S1 = {0, 1, 2, 3, 4} semicomplete:
    # 0 -> 4; {1,2,3} -> 0 (so 1,2,3 are in-neighbors of 0)
    # 1->2->3->1 (3-cycle)
    # 4 -> {1,2,3}? NO! If 0->4->1, then 1 in N^{++}[0] (not blocked!).
    # So {1,2,3} -> 4! Then 0->4 has NO arc to {1,2,3}, so {1,2,3} are BLOCKERS of 0!
    adj[0].add(4)
    for w in [1, 2, 3]:
        adj[w].add(0)
        adj[w].add(4)
    adj[1].add(2); adj[2].add(3); adj[3].add(1)

    # S2 = {5, 6, 7, 8, 9} semicomplete:
    # {5,6,7} = 5->6->7->5; {8,9}: 8->9, 9->{5,6,7}, {5,6,7}->8 (wait, make 8,9 also interesting)
    adj[5].add(6); adj[6].add(7); adj[7].add(5)
    adj[8].add(9)
    for u in [5, 6, 7]:
        adj[u].add(8)
        adj[9].add(u)

    # Cross arcs between S1 and S2:
    # 0 is non-adjacent to {5,6,7}; 0 -> {8,9}? Wait: if 0->9 and 9->{5,6,7}, still need no 2-path from 0 to {1,2,3}!
    # So 8,9 must NOT have arcs to {1,2,3}! Let {1,2,3} -> {8,9}, and 0 -> {8,9}!
    adj[0].update([8, 9])
    for w in [1, 2, 3]:
        adj[w].update([8, 9])
    # 4 -> {5,6,7,8,9}? If 4->{5,6,7} then 0->4->5 (still no 2-path 0->4->w). Let 4 -> {5,6,7}, and {8,9} -> 4!
    adj[4].update([5, 6, 7])
    adj[8].add(4); adj[9].add(4)
    # Between {5,6,7} and {1,2,3}:
    # 5->1, 6->2, 7->3 (each blocker has an in-neighbor in M(0)={5,6,7}, so in-dom-free!)
    # And 1->7, 2->5, 3->6 (so {0,5} has 5->1->2? Wait: 5->1->2 reaches 2 in 2 steps, 5->6->2 reaches 2, does 5 reach 3 in <=2?
    #   N^+(5) = {6, 8, 1}. N^+(6)={7,8,2}, N^+(8)={9,4}, N^+(1)={2,0,4,8,9,7}.
    #   3 is NOT in N^{++}[5]!! So {0,5} misses 3! By 3-fold symmetry, {0,6} misses 1, {0,7} misses 2!)
    # And non-adjacent pairs: (5,2), (5,3) -> wait, 2->5, 3 non-adj 5? Let 1->7, 2->5, 3->6, and (5,3),(6,1),(7,2) non-adjacent!
    adj[5].add(1); adj[6].add(2); adj[7].add(3)
    adj[1].add(7); adj[2].add(5); adj[3].add(6)
    return n, adj

def solve_dh(n, adj, qks):
    cov_map = {Q: Nplus_closed(adj, Q) for Q in qks}
    mask_to_q = {}
    for Q, C in cov_map.items():
        if C not in mask_to_q:
            mask_to_q[C] = Q
    opts = {v: [C for C in mask_to_q if v in C] for v in range(n)}
    for v in range(n):
        if not opts[v]:
            return None
    assign = {}
    order = sorted(range(n), key=lambda v: len(opts[v]))
    def dfs(idx):
        if idx == n:
            return True
        v = order[idx]
        for C in opts[v]:
            if all((u in C or v in Cu) for u, Cu in assign.items()):
                assign[v] = C
                if dfs(idx + 1):
                    return True
                del assign[v]
        return False
    return {v: mask_to_q[assign[v]] for v in range(n)} if dfs(0) else None

def main():
    n, adj = build_H10_star()
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    sf = all(len(in_adj[v]) > 0 for v in range(n))
    indom = [(u, v) for u in range(n) for v in range(n) if u != v and (in_adj[u] | {u}) <= (in_adj[v] | {v})]
    qks = all_qks(n, adj)
    blockers = get_blockers(n, adj)
    uq = set().union(*qks)
    covs = [Nplus_closed(adj, Q) for Q in qks]
    fail_1oc = [v for v in range(n) if not any(Nplus_closed(adj, {v}) <= C for C in covs)]
    print(f"Constructed Co-Bipartite H10_sym (n={n}): sf={sf}, indom_pairs={indom}")
    print(f"  |Q|={len(qks)}, outside UQ={sorted(set(range(n)) - uq)}, fail_1oc={fail_1oc}")
    print(f"  Blockers: { {v: sorted(blockers[v]) for v in range(n) if blockers[v]} }")
    print(f"  QKs: {[sorted(Q) for Q in qks]}")
    sol = solve_dh(n, adj, qks)
    print(f"  DH exists? {sol is not None}")
    if sol:
        for v in range(n):
            Q = sol[v]
            C = Nplus_closed(adj, Q)
            missed = sorted(Nplus_closed(adj, {v}) - C)
            print(f"  v={v}: Q_v={sorted(Q)} | N^+[v]\\N^+[Q_v]={missed} | N^+[Q_v]={sorted(C)}")

if __name__ == "__main__":
    main()
