import random
from fractions import Fraction

def n1_mask(adj, Q):
    m = Q
    x = Q
    while x:
        b = x & -x
        m |= adj[b.bit_length() - 1]
        x ^= b
    return m

def n2_mask(adj, Q):
    m1 = n1_mask(adj, Q)
    m2 = m1
    x = m1 ^ Q
    while x:
        b = x & -x
        m2 |= adj[b.bit_length() - 1]
        x ^= b
    return m2

def is_indep(adj, Q):
    x = Q
    while x:
        b = x & -x
        if adj[b.bit_length() - 1] & Q:
            return False
        x ^= b
    return True

def is_oriented(adj, n):
    for i in range(n):
        if (adj[i] >> i) & 1:
            return False
        for j in range(i + 1, n):
            if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                return False
    return True

def check_cor2e1_witness(name, n, adj, K_mask):
    full = (1 << n) - 1
    H_mask = full ^ K_mask
    assert is_oriented(adj, n), f"{name} not oriented"
    # 2-in-regular and sink-free
    for v in range(n):
        indeg = sum(1 for u in range(n) if (adj[u] >> v) & 1)
        outdeg = adj[v].bit_count()
        assert indeg == 2, f"{name} v={v} indeg={indeg}"
        assert outdeg >= 1, f"{name} v={v} is sink"
    # K is an out-kernel of D
    assert is_indep(adj, K_mask), f"{name} K not indep"
    assert n1_mask(adj, K_mask) == full, f"{name} K not 1-dom"
    # Enumerate all maximal ISs of D[H] (actually all ISs of D[H] that 2-cover H, or all max ISs of D[H])
    # In Cor 2.E.1, we pick an IS I of H that is a QK of H (for disjoint union of cycles, maximal IS = QK of H)
    # and check if I 1-dominates K (so K subset N^+(I), making (I, K) a Strong-P pair!)
    h_verts = [v for v in range(n) if (H_mask >> v) & 1]
    max_is_list = []
    def bt(idx, cur):
        if idx == len(h_verts):
            # check maximal in H
            for v in h_verts:
                if not ((cur >> v) & 1):
                    # can v be added?
                    if not (adj[v] & cur) and not any((adj[u] >> v) & 1 for u in h_verts if (cur >> u) & 1):
                        return
            max_is_list.append(cur)
            return
        v = h_verts[idx]
        bt(idx + 1, cur)
        if not (adj[v] & cur) and not any((adj[u] >> v) & 1 for u in h_verts if (cur >> u) & 1):
            bt(idx + 1, cur | (1 << v))
    bt(0, 0)
    good = 0
    for I in max_is_list:
        # check if K subset N^+(I) (i.e. every k in K has an in-neighbor in I)
        if (n1_mask(adj, I) & K_mask) == K_mask:
            good += 1
    print(f"[{name}] n={n}, |H|={H_mask.bit_count()}, |K|={K_mask.bit_count()}, max_IS={len(max_is_list)}, good={good}")
    assert good == 0, f"{name} had {good} good max ISs!"

def test_cor2e1_witnesses():
    # 1. W6_Cor2E1: |H|=3 (C3: 0->1->2->0), |K|=3 ({3,4,5})
    # k_j (3+j) gets in-neighbors {j, (j+1)%3} and points to (j+2)%3 (oriented, 2-in-reg, sink-free!)
    adj6 = [0] * 6
    for j in range(3):
        adj6[j] |= 1 << ((j + 1) % 3)
        adj6[j] |= 1 << (3 + j)
        adj6[(j + 1) % 3] |= 1 << (3 + j)
        adj6[3 + j] |= 1 << ((j + 2) % 3)
    check_cor2e1_witness("W6_Cor2E1", 6, adj6, 0b111000)

    # 2. W14_Cor2E1_Even: |H|=8 (C4={0,1,2,3} U C4={4,5,6,7}), |K|=6 ({8..13})
    # C4 #1: 0->1->2->3->0. Max ISs of C4 #1 are {0,2} and {1,3}.
    # k0 (8): in={0,2}, out={1,3}; k1 (9): in={1,3}, out={0,2}.
    # Wait: just k0 and k1 ALREADY kill both max ISs of C4 #1 AND 1-dominate {0,1,2,3}!
    # For C4 #2 ({4,5,6,7}): k2 (10): in={4,6}, out={5}; k3 (11): in={5,7}, out={6};
    # k4 (12): in={4,6}, out={7}; k5 (13): in={5,7}, out={4}!
    # Check in-degrees of H: each v in H has 1 in-neighbor in H and 1 in-neighbor in K => indeg=2!
    # Check in-degrees of K: each k in K has 2 in-neighbors in H => indeg=2!
    # Check oriented: k0 has in={0,2}, out={1,3} (disjoint!), etc. => 0 digons!
    adj14 = [0] * 14
    for u, v in [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4)]:
        adj14[u] |= 1 << v
    # K -> H and H -> K
    k_spec14 = [
        (8,  [0, 2], [1, 3]),
        (9,  [1, 3], [0, 2]),
        (10, [4, 6], [5]),
        (11, [5, 7], [6]),
        (12, [4, 6], [7]),
        (13, [5, 7], [4]),
    ]
    for k, ins, outs in k_spec14:
        for u in ins: adj14[u] |= 1 << k
        for v in outs: adj14[k] |= 1 << v
    check_cor2e1_witness("W14_Cor2E1_Even", 14, adj14, sum(1 << k for k in range(8, 14)))

    # 3. W18_Cor2E1_Odd: |H|=12 (all-odd: C3={0,1,2} U C3={3,4,5} U C3={6,7,8} U C3={9,10,11}), |K|=6 ({12..17})
    # Block 1 (C3={0,1,2}): k0(12) in={0,1} out={2,3}; k1(13) in={1,2} out={0,4}; k2(14) in={2,0} out={1,5}
    # Block 2 (C3={6,7,8}): k3(15) in={6,7} out={8,9}; k4(16) in={7,8} out={6,10}; k5(17) in={8,6} out={7,11}
    # Every v in H has 1 in-neighbor in H and 1 in K => 2-in-regular!
    # Every k in K has 2 in-neighbors in H and 2 out-neighbors in H (disjoint!) => oriented, 2-in-reg, SF!
    adj18 = [0] * 18
    for base in [0, 3, 6, 9]:
        for j in range(3):
            adj18[base + j] |= 1 << (base + (j + 1) % 3)
    k_spec18 = [
        (12, [0, 1], [2, 3]),
        (13, [1, 2], [0, 4]),
        (14, [2, 0], [1, 5]),
        (15, [6, 7], [8, 9]),
        (16, [7, 8], [6, 10]),
        (17, [8, 6], [7, 11]),
    ]
    for k, ins, outs in k_spec18:
        for u in ins: adj18[u] |= 1 << k
        for v in outs: adj18[k] |= 1 << v
    check_cor2e1_witness("W18_Cor2E1_Odd", 18, adj18, sum(1 << k for k in range(12, 18)))

test_cor2e1_witnesses()
