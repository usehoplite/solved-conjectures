from fractions import Fraction

# Part A: Inspect winning local t2_arc in G_18^{dig,2}
def check_G18_dig2():
    k = 3
    n = 6 * k
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, v): out[u].add(v); inn[v].add(u)
    def hub(i, a): return 2 * (i % k) + a
    def leaf(i, a, b): return 2 * k + 4 * (i % k) + 2 * a + b
    for i in range(k):
        for a in range(2):
            h = hub(i, a)
            add(h, hub(i + 1, 0))
            add(h, hub(i + 1, 1))
            for b in range(2):
                l = leaf(i, a, b)
                add(h, l)
                add(l, hub(i, 0))
                add(l, hub(i, 1))
    # Evaluate v* = hub(0, 0)
    v = hub(0, 0)
    Npv = out[v]
    Sv = {s for s in range(n) if s not in (Npv | {v}) and inn[s].issubset(Npv)}
    loc = {v} | Npv | Sv
    print(f"G_18^{{dig,2}}: v*={v}, N+(v*)={sorted(Npv)}, S(v*)={sorted(Sv)}")
    for u in sorted(loc):
        for w in sorted(out[u] & loc):
            base = {u, w} | out[u] | out[w]
            Np = out[u] | out[w]
            S = {s for s in range(n) if s not in base and inn[s].issubset(Np)}
            NpS = set()
            for s in S: NpS |= out[s]
            U = base | S | NpS
            a_arc = 0 if ((S & inn[u]) and (S & inn[w])) else 1
            m = len(U) - 2 * (len(S) + a_arc)
            if m >= 0:
                print(f"  WINNING local arc {u} -> {w}: |base|={len(base)}, |S|={len(S)}, |U|={len(U)}, a_arc={a_arc}, margin={m}")

check_G18_dig2()

# Part B: Exact Fraction check for Target 2: k=2,3,4, q=2 V1-leaves with a1(v)=1
# Verify exact maximum of Phi_loc^*(v) - 1 (after lh-arc) as a function of t = |T^{-1}(v)|
# WITH our proved constraints:
#   (1) A(x) cap A(v) = empty for all x in N^-(v)
#   (2) v not in A(x) for all x in N^-(v) (since a_1(v)=1)
#   (3) u_1, u_2 not in A(x) for all x in N^-(v)
#   (4) If w_1, w_2 in A(u_1) and w_1 in A(w_2), then d^+(w_1) >= 3!
print("\n=== Target 2: Exact k=4, q=2 (two V1-leaves u1,u2 + two non-leaves w1,w2) ===")
for t in range(0, 5):
    best = Fraction(-100)
    best_cfg = None
    # For u1, u2: subsets of {w1, w2} (2 bits) + count in T (0..t), total <= 4
    # For w1: subset of {w2} (1 bit) + count in T (0..t), total <= 4;
    #   if w1 in A(u_i) and w2 in A(u_i) and w1 in A(w2) => d^+(w1) >= 3!
    for in_u1 in range(4): # bit 0 = w1, bit 1 = w2
        for in_u2 in range(4):
            for w1_in_Aw2 in [0, 1]:
                for w2_in_Aw1 in [0, 1]:
                    # Lower bound on d^+(w1) and d^+(w2):
                    d1 = 2
                    if w1_in_Aw2 and ((in_u1 == 3) or (in_u2 == 3)):
                        d1 = 3
                    d2 = 2
                    if w2_in_Aw1 and ((in_u1 == 3) or (in_u2 == 3)):
                        d2 = 3
                    au1 = min(4, bin(in_u1).count('1') + t)
                    au2 = min(4, bin(in_u2).count('1') + t)
                    aw1 = min(4, w2_in_Aw1 + t)
                    aw2 = min(4, w1_in_Aw2 + t)
                    val = (au1 - 2) + (au2 - 2) + (Fraction(aw1, d1) - 1) + (Fraction(aw2, d2) - 1) - t
                    if val > best:
                        best = val
                        best_cfg = (in_u1, in_u2, w1_in_Aw2, w2_in_Aw1, d1, d2, au1, au2, aw1, aw2)
    print(f"  t={t}: max Phi_loc*(v) = {str(best):>5} (after -1 lh-arc: {str(best-1):>5})  cfg={best_cfg}")
