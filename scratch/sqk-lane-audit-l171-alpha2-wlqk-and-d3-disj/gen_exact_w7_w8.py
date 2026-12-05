from fractions import Fraction

def check_witness(name, n, arcs, w):
    out = [0]*n; inn = [0]*n
    for u, v in arcs:
        out[u] |= 1<<v; inn[v] |= 1<<u
    allm = (1<<n)-1
    def np(S):
        r = S
        for i in range(n):
            if (S>>i)&1: r |= out[i]
        return r
    def npp(S): return np(np(S))
    def wm(S): return sum(w[i] for i in range(n) if (S>>i)&1)
    sf = all(inn[i] > 0 for i in range(n))
    # check alpha <= 2
    a2 = True
    iss = []
    for i in range(n):
        iss.append(1<<i)
        for j in range(i+1, n):
            if not ((out[i]>>j)&1) and not ((out[j]>>i)&1):
                iss.append((1<<i)|(1<<j))
                for k in range(j+1, n):
                    if not (((out[i]>>k)&1) or ((out[k]>>i)&1) or ((out[j]>>k)&1) or ((out[k]>>j)&1)):
                        a2 = False
    qks = [S for S in iss if npp(S) == allm]
    v_qk = 0
    for q in qks: v_qk |= q
    W = sum(w)
    I_star = max(iss, key=lambda S: (wm(np(S)), np(S).bit_count()))
    B_star = allm ^ npp(I_star)
    max_phi = Fraction(0)
    for v in range(n):
        if not ((v_qk>>v)&1): continue
        mqk = 0
        for u in range(n):
            if u != v and not ((out[v]>>u)&1) and not ((out[u]>>v)&1):
                if npp((1<<v)|(1<<u)) == allm: mqk |= 1<<u
        val = Fraction(wm(np(1<<v)), W) + Fraction(wm(mqk), 2*W)
        if val > max_phi: max_phi = val
    max_bistar = max((Fraction(wm(np(q)), W) for q in qks if (q & B_star) == q), default=Fraction(0))
    max_b2 = Fraction(0)
    max_b12 = Fraction(0)
    for S in iss:
        if 2*wm(np(S)) <= W: continue
        BS = allm ^ npp(S)
        if not BS: continue
        for q in qks:
            if (q & BS) == q:
                val = Fraction(wm(np(q)), W)
                if val > max_b12: max_b12 = val
                if S.bit_count() == 2 and val > max_b2: max_b2 = val
    max_qk = max(Fraction(wm(np(q)), W) for q in qks)
    print(f"{name}: sf={sf} a2={a2} W={W} I*={[i for i in range(n) if (I_star>>i)&1]} B*={[i for i in range(n) if (B_star>>i)&1]}")
    print(f"  Phi_QK={max_phi} BI*={max_bistar} B2={max_b2} B12={max_b12} max_QK={max_qk}")

# Deterministic W7_break_BIstar & W7_break_B2:
# Take n=7: {0, 1} is the unique non-adjacent pair? No, let {0, 1} be a 2-QK,
# 0 -> 2,3; 1 -> 4,5; {2,3,4,5} has 2->3->4->5->2 and 2->4? No, let 2,3->1, 4,5->0, 2,3,4,5->6, 6->0,1.
# Wait: if 2,3,4,5->6, then 6 is 2-reached by 0 and 1.
# Let's test!
arcs_7 = [
    (0,2),(0,3), (1,4),(1,5),
    (2,1),(3,1), (4,0),(5,0),
    (2,3),(3,4),(4,5),(5,2),
    (2,4),(3,5), # tournament on {2,3,4,5} is not possible with 2->3->4->5->2 and 2->4,3->5 (each has outdeg 1 or 2)
    (6,0),(6,1),
    (2,6),(3,6),(4,6),(5,6),
]
# Wait: in arcs_7, 2 has outdeg 2 in {2,3,4,5} ({3,4}) plus 1 and 6.
# Make 6 -> 2,3,4,5? No, then 6 is heavy.
# Make 2->3, 3->4, 4->5, 5->2 (so {2,4} and {3,5} are independent, STILL alpha=2!),
# and 6 -> 0, 1, and 2,3,4,5 -> 6, and weights w = [1, 1, 10, 10, 10, 10, 1] -> W=43.
arcs_7b = [
    (0,2),(0,3), (1,4),(1,5),
    (2,1),(3,1), (4,0),(5,0),
    (2,3),(3,4),(4,5),(5,2),
    (6,0),(6,1),
    (2,6),(3,6),(4,6),(5,6),
]
check_witness("Test7b", 7, arcs_7b, [1, 1, 10, 10, 10, 10, 1])

# Now make B(I*) NONEMPTY too!
# Wait: if 0 -> 2,3 and 2,3 -> 6 and 6 -> 0,1, then {0,1} IS a QK, so B(I*)=empty => BI*=0 and B2=0!
# Check Test7b with w = [1, 1, 10, 10, 10, 10, 10] (W=52) or without (2,6),(3,6):
# Wait: if 0->2, 1->4, and 2->3, 3->4, 4->5, 5->2:
# Let's test a 7v graph where Phi_QK < 1/2 and BI*=0, B2=0!
# For Phi_QK(2) to be < W/2: we don't want {2, 4} to be a QK, OR we want 2->3 only (weight 10) and w(2)=10, w(4)=10 => 20 + 5 = 25 < 26!
# In Test7b with w=[1,1,10,10,10,10,10] (W=52): N+[2]={2,3,1,6} (weight 31) because 2->6 has weight 10!
# Just set w(6)=1 and add a 7th vertex? No, set 6->2,3,4,5? No, set w=[1, 1, 10, 10, 10, 10, 1] and remove 2->3, 4->5?
# Wait: if 2,3 are non-adjacent, then {2,3,1} has 2->1 so not IS.
# Let's test Test7c: remove (2,3) and (4,5) -> 2->4, 4->3, 3->5, 5->2? No, just give 2,3,4,5 each out-degree 1 in {2,3,4,5} and w(6)=1, AND put w(0)=w(1)=10? No, if w(0)=10 then 4->0 gives 4 weight 10.
# Even simpler: in Test7b, 2->3 (10), 2->1 (1), 2->6 (1) => N+[2] = {2,3,1,6} = 22, M(2)={4} (10) => Phi_QK(2) = 27 vs W/2 = 21.5.
# Why was Phi_QK(2) > 21.5? Because 2,3,4,5 only had 4 vertices of weight 10!
# With n=8: put 3 vertices in N+(0)={2,3,4} (a C_3: 2->3->4->2!) and 3 vertices in N+(1)={5,6,7} (a C_3: 5->6->7->5!)
# No, then {2,5} is independent and {2,5,?} could be alpha=3.
# To keep alpha=2 on n=8: make 2,3,4 -> 1 and 5,6,7 -> 0, and add a tournament between {2,3,4} and {5,6,7}?!
# If we add all arcs from {2,3,4} to {5,6,7} then 2 has huge out-degree.
# Instead, make it balanced: 2->5, 3->6, 4->7, and reverse all other cross-arcs (5->3,4; 6->2,4; 7->2,3)!
# Then every vertex in {2,3,4} has outdeg 2 in {2..7}, every vertex in {5,6,7} has outdeg 3 in {2..7}.
# Let's test a symmetric 8v graph (W8_tight_PB)!
arcs_8 = []
# C4 on {0,1,2,3} and C4 on {4,5,6,7}?
# Wait: W8_tight_PB has Phi_QK = 1/2, B12 = 0, max_QK = 1!
# Take a 4-vertex + 4-vertex bipartite-like alpha=2?
# Even simpler: 0->1,2,3; 4->5,6,7; {0,4} non-adjacent, so N+[{0,4}] = V (max_QK = 1!!)!
# And on {0,1,2,3} make 1->2->3->1 (C3), on {4,5,6,7} make 5->6->7->5 (C3),
# and 1,2,3 -> 4, 5,6,7 -> 0, and between {1,2,3} and {5,6,7} add 1->5, 2->6, 3->7, 5->2, 6->3, 7->1, 1->7, 2->5, 3->6?
# Wait: if N+[{0,4}]=V, then I*={0,4} IS a QK with weight 1!
# Set w = [0, 1, 1, 1, 0, 1, 1, 1] (W=6)!
# Then N+[0] = {0,1,2,3} has weight 3 = W/2, M(0)={4} has weight 0 => Phi_QK(0) = 3/6 = 1/2!
# N+[4] = {4,5,6,7} has weight 3 = W/2, M(4)={0} has weight 0 => Phi_QK(4) = 3/6 = 1/2!
# And for 1,2,3,5,6,7: each has out-degree 1 in its C3 (weight 1) + self (weight 1) + 1 cross-arc (weight 1) = 3 = W/2!
# Let's check!!
arcs_8_tight = [
    (0,1),(0,2),(0,3), (4,5),(4,6),(4,7),
    (1,4),(2,4),(3,4), (5,0),(6,0),(7,0),
    (1,2),(2,3),(3,1), (5,6),(6,7),(7,5),
    # Cross-arcs between {1,2,3} and {5,6,7}: tournament with each vertex having out-degree <= 2?
    # Wait: 9 cross-edges between 3 and 3! Each of the 6 vertices can have cross out-deg = 1 or 2 (avg 1.5)!
    # Wait: if we leave 3 cross-edges as non-adjacent pairs (1-5, 2-6, 3-7), then alpha is STILL 2!
    # And orient the remaining 6 cross-edges so EVERY vertex has cross out-degree EXACTLY 1!!
    # 1->6, 2->7, 3->5, 5->2, 6->3, 7->1!
    (1,6),(2,7),(3,5), (5,2),(6,3),(7,1),
]
check_witness("W8_tight_PB", 8, arcs_8_tight, [0, 1, 1, 1, 0, 1, 1, 1])

# Now check if we can make Phi_QK STRICTLY < 1/2 by breaking {1,5} from being a QK?
# Wait: in W8_tight_PB, for vertex 1: N+[1] = {1, 2, 4, 6} (weight 3), M(1) = {5} (weight 1)!
# Let's see what W8_tight_PB prints!
