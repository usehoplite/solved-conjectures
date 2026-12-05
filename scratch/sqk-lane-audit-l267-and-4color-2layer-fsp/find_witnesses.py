import random
from fractions import Fraction
from probe_all import all_qks, has_strong_p, exact_fsp_lp
from test_targets23 import classify_hierarchy, has_out_kernel

def main():
    rng = random.Random(2701)
    # 1. Construct a clean witness in 2B \ 2A!
    # Idea: Take two copies of 4-vertex digraphs V1={0,1,2,3} (out-kernel {0}, {1,2,3}=C_3)
    # and V2={4,5,6,7} (out-kernel {4}, {5,6,7}=C_3).
    # To prevent 2A: make D a TOURNAMENT (or near-tournament) so alpha=1!
    # Wait: if D is a TOURNAMENT on n=8 with V1={0..3} (0->1,2,3, {1,2,3}=C_3) and V2={4..7} (4->5,6,7, {5,6,7}=C_3):
    # Then D is AUTOMATICALLY in 2B!
    # For D NOT to be in 2A: since alpha(D)=1, for EVERY vertex v in 0..7, D - N^+[v] must be OK-free (i.e. contain no dominating vertex, e.g. C_3 or OK-free 4-tournament!).
    w_2b = None
    for trial in range(2000):
        adj = [0] * 8
        # V1: 0 -> 1,2,3; 1->2->3->1
        adj[0] |= (1<<1)|(1<<2)|(1<<3)
        adj[1] |= (1<<2); adj[2] |= (1<<3); adj[3] |= (1<<1)
        # V2: 4 -> 5,6,7; 5->6->7->5
        adj[4] |= (1<<5)|(1<<6)|(1<<7)
        adj[5] |= (1<<6); adj[6] |= (1<<7); adj[7] |= (1<<5)
        # Random tournament arcs between V1 and V2
        for u in range(4):
            for v in range(4, 8):
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        # Check SF
        if any(not any((adj[u] >> v) & 1 for u in range(8)) for v in range(8)):
            continue
        ok, iok, c2c, c2a, c2b = classify_hierarchy(8, adj)
        if c2b and not c2a:
            w_2b = adj
            print("FOUND 8v tournament in 2B \\ 2A:", adj)
            print("  hierarchy:", (ok, iok, c2c, c2a, c2b))
            break

    # 2. Construct 10v_2A_CE (n=10, 2A & 2B, Strong-P fails, exact t*=4/7)!
    # Easy: take 9v_2A_CE ([14, 168, 98, 292, 1, 449, 283, 93, 135]) and split/extend a vertex or add a vertex dominated by K1!
    # Actually, let's check 9v_2A_CE's 2A decomposition first!
    adj9 = [14, 168, 98, 292, 1, 449, 283, 93, 135]
    full9 = 511
    for k1 in range(1, full9):
        # check k1 independent
        if any((adj9[u] & k1) for u in range(9) if (k1 >> u) & 1):
            continue
        m1 = 0
        for u in range(9):
            if (k1 >> u) & 1:
                m1 |= adj9[u]
        rem = full9 ^ (k1 | m1)
        if rem and has_out_kernel(9, adj9, rem):
            k1_list = [u for u in range(9) if (k1 >> u) & 1]
            m1_list = [u for u in range(9) if (m1 >> u) & 1]
            rem_list = [u for u in range(9) if (rem >> u) & 1]
            print(f"9v_2A_CE 2A decomp: K1={k1_list}, M1={m1_list}, U={rem_list}")
            break

    # Make 10v_2A_CE by cloning vertex 0 (or adding a vertex 9 with same arcs as some vertex, oriented 9 -> 0)
    # Actually if we add vertex 9 into M1 (e.g. K1 -> 9, 9 -> same out-neighbors as a vertex in M1, oriented with M1):
    for clone_v in range(9):
        adj10 = adj9[:] + [adj9[clone_v]]
        for u in range(9):
            if (adj9[u] >> clone_v) & 1:
                adj10[u] |= (1 << 9)
        adj10[clone_v] |= (1 << 9) # orient clone_v -> 9
        qks10 = all_qks(10, adj10)
        if not has_strong_p(10, adj10, qks10):
            ok, iok, c2c, c2a, c2b = classify_hierarchy(10, adj10)
            if c2a and not c2c:
                t10, d10 = exact_fsp_lp(10, qks10, enforce_size=True)
                print(f"FOUND 10v_2A_CE (clone {clone_v}): #QKs={len(qks10)}, Strong-P=False, exact t*={t10}, hier={(ok,iok,c2c,c2a,c2b)}")
                print("  adj10 =", adj10)
                break

if __name__ == "__main__":
    main()
