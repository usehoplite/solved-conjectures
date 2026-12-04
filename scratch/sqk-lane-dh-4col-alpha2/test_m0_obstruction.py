from fractions import Fraction
from exact_alpha2_fh_test import (
    Nplus_closed, Npp_closed, all_qks_alpha2, get_blockers, check_thm5_extension
)
from probe_hypotheses import check_fh_lp

def build_obstruction():
    # Vertices:
    #   0 = x (blocked by w=1)
    #   1 = w (blocker of x: 1 -> 0)
    #   2 = m0 (in M_0: 2 -> 1, non-adj to 0)
    #   3, 4, 5 = M_1 \ M_0 (3-cycle 3->4->5->3, all -> 2, non-adj to 0)
    #   6 = v4 in M(x) \ M_1 (2 -> 6, 6 -> {3,4,5}, non-adj to 0)
    #   7 = y in N^+(0) (so 0 -> 7, and 1 -> 7 or 1 non-adj 7)
    # Wait: to keep alpha(D) <= 2, let S1 = {0, 1, 7} semicomplete, S2 = {2, 3, 4, 5, 6} semicomplete!
    # That's a CO-BIPARTITE digraph (3, 5) on n = 8!
    # Let's test BOTH:
    #   Case A: 1 (w) is non-adjacent to {3,4,5,6} (so mu_w only gives 1/2 on {3,4,5,6}!)
    #   Case B: 1 -> {3,4,5,6}
    for case_name, w_to_rest in [("w non-adj to {3,4,5,6}", False), ("w -> {3,4,5,6}", True)]:
        n = 8
        adj = [set() for _ in range(n)]
        # S1 = {0, 1, 7}: 1 -> 0 -> 7, and 1 -> 7 (so 1 is a blocker of 0!)
        adj[1].add(0); adj[0].add(7); adj[1].add(7)
        # S2 = {2, 3, 4, 5, 6}:
        adj[3].add(4); adj[4].add(5); adj[5].add(3)
        for u in [3, 4, 5]:
            adj[u].add(2)
            adj[6].add(u)
        adj[2].add(6)
        # Cross arcs:
        # 0 is non-adjacent to all of S2 = {2,3,4,5,6}
        # 2 -> 1 (so M_0 = {2})
        adj[2].add(1)
        if w_to_rest:
            adj[1].update([3, 4, 5, 6])
        # For 7 (out-neighbor of 0): 7 cannot beat 1 (else 0->7->1 kills blocker 1).
        # Give 7 arcs to S2 or from S2 so everything is source-free & in-dom-free:
        # e.g. {3,4,5,6} -> 7, 7 -> 2
        adj[7].add(2)
        for u in [3, 4, 5, 6]:
            adj[u].add(7)

        qks = all_qks_alpha2(n, adj)
        bl = get_blockers(n, adj)
        val_ext, mu_ext = check_thm5_extension(n, adj, qks)
        val_fh = check_fh_lp(n, adj, qks)
        print(f"=== {case_name} ===")
        print(f"  blockers: { {v: sorted(bl[v]) for v in range(n) if bl[v]} }")
        print(f"  |Q|={len(qks)}, QKs containing 0: {[sorted(Q) for Q in qks if 0 in Q]}")
        print(f"  Exact Thm5 Extension val = {val_ext}, Full FH val = {val_fh}")
        if mu_ext:
            for v in range(n):
                if bl[v] or v in (0, 1, 2, 6):
                    tag = "BLOCKED" if bl[v] else "unblocked"
                    print(f"    v={v} ({tag}): { {tuple(sorted(Q)): str(p) for Q, p in mu_ext[v].items()} }")

if __name__ == "__main__":
    build_obstruction()
