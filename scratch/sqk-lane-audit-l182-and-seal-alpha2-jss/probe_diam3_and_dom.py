import random
from fractions import Fraction
from test_probes import exact_jss_lp, get_qks
from probe_alpha2_exact import is_sc, is_alpha_le_2, diam_ge_3, has_gen_in_dom, has_strong_p

def check_all_dom_variants():
    # Test on random digraphs n=4..7 whether:
    # (A) Out-domination: u->v and N^+(v)\{u} <= N^+(u) (with D-v source-free) preserves QKs / JSS?
    # Wait: if Q is a QK of D-v, does Q remain a QK of D?
    # Only if Q 2-reaches v! Out-domination says nothing about N^-(v) except u->v!
    # What if u is at dist 2 from Q in D-v? Then v is at dist 3 from Q! So Q is NOT a QK of D!
    # Let's construct a tiny concrete counterexample where Q is a QK of D-v but NOT a QK of D!
    # Even better: test whether JSS(D-v) => JSS(D) can still be lifted (e.g. by replacing u with v?)
    # Wait: if v -> N^+(v)\{u} <= N^+(u), v has FEWER out-neighbors than u, so replacing u with v is WORSE.
    # What about REVERSE out-domination: v->u and N^+(v)\{u} <= N^+(u)? Still v might not be 2-reached!
    # What about 2-Step In-Domination: N^-(u)\{v} <= N^-2(v) (or u->v and every w->u has dist(w,v)<=2)?
    # Check: if Q 2-reaches u via q->w->u, then w->...->v of length 2 would make dist(q,v)=3!
    # What about Pairwise In-Domination: {u1, u2} -> v and ...
    # Let's test!
    print("=== Testing Domination Variants ===")
    # 1. Generalized In-Domination: u->v, N^-(u)\{v} <= N^-(v), D-v source-free.
    #    What if D-v has a source? Check if JSS(D-v) is False (vacuous), AND check if
    #    a vertex s with N^-(s)={v} can occur when u->v and N^-(u)\{v}<=N^-(v).
    # 2. Check Strong-In-Twin / Multi-Parent In-Domination:
    #    Suppose there is a set U <= N^-(v) such that EVERY QK Q of D-v 1-reaches some u in U?
    #    No, even simpler: suppose u->v and N^-(u)\{v} <= N^-(v) U {x : ...}.
    #    Wait: what if v is a SINK (d^+(v)=0) and d^-(v) >= 1?
    #    If v is a sink, D-v is AUTOMATICALLY source-free (since v has no out-neighbors!).
    #    Wait: if v is a sink, does JSS(D-v) => JSS(D) if N^-(v) is NOT a superset of any N^-(u)?
    #    Test on a 4-vertex digraph: C_3 (0->1->2->0) plus sink 3 with 0->3!
    #    In C_3, QKs are {0}, {1}, {2}.
    #    For Q={1}: 1->2->0->3 is dist 3! So {1} is NOT a QK of D!
    #    Only {0} (dist 1 to 3) and {2} (dist 2 to 3) are QKs of D!
    #    Wait: on D = C_3 + (0->3), QKs are {0}, {2}, {1, 3}.
    #    Distribution: 1/2 {0} + 1/2 {1, 3}: Pr[v in Q] <= 1/2, Pr[v in N^+[Q]]:
    #    N^+[{0}]={0,1,3}, N^+[{1,3}]={1,2,3} => 0 has 1/2, 1 has 1, 2 has 1/2, 3 has 1! JSS holds!
    #    Wait: in C_3 + (0->3), N^-(0) = {2} is NOT subset of N^-(3) = {0}!
    #    So Q={1} did NOT remain a QK of D, showing N^-(u)\{v} <= N^-(v) is genuinely needed for direct lift!
    out = [0b1010, 0b0100, 0b0001, 0] # 0->1, 0->3, 1->2, 2->0
    qks_dv = get_qks(3, [0b010, 0b100, 0b001])
    qks_d = get_qks(4, out)
    print("C_3 + (0->3): QKs of D-3:", [bin(q) for q,_ in qks_dv], "QKs of D:", [bin(q) for q,_ in qks_d])

    # 3. Check 2-step domination counterexample to direct lift:
    #    Suppose u->v and every w in N^-(u) has dist(w, v) <= 2 (not 1).
    #    Take C_3 (0->1->2->0) + (0->3), (1->3): N^-(0)={2}, dist(2,3)=2 (2->0->3).
    #    Is {1} a QK of D? 1->3 (dist 1)!
    #    What about C_4 (0->1->2->3->0) + sink 4 with 0->4, 1->4?
    #    For u=0, N^-(0)={3}, dist(3,4)=2 (3->0->4).
    #    QK of C_4: {2, 0} -> 0->4 ok; {1, 3} -> 1->4 ok.
    #    What about C_4 + sink 4 with ONLY 0->4? Then N^-(0)={3}, dist(3,4)=2 (3->0->4).
    #    QK of C_4: {1, 3}: 3->0->4 (dist 2)!
    #    Wait: for C_5 (0->1->2->3->4->0) + sink 5 with 0->5:
    #    N^-(0)={4}, dist(4,5)=2 (4->0->5).
    #    QK of C_5: {1, 3}: 3->4->0->5 is dist 3! So {1, 3} is NOT a QK of D!
    out5 = [0b100010, 0b000100, 0b001000, 0b010000, 0b000001, 0] # 0->1,5; 1->2; 2->3; 3->4; 4->0
    qks_c5 = get_qks(5, [0b00010, 0b00100, 0b01000, 0b10000, 0b00001])
    qks_c5s = get_qks(6, out5)
    print("C_5 + (0->5): #QKs of D-5 =", len(qks_c5), "#QKs of D =", len(qks_c5s),
          "({1,3} in D-5:", any(q==0b01010 for q,_ in qks_c5), "in D:", any(q==0b01010 for q,_ in qks_c5s), ")")

check_all_dom_variants()

# Now check if we can find ANY alpha<=2, diam>=3, SC digraph that is non-Strong-P!
# Let's do a fast randomized + greedy local search for n=7,8,9,10.
def find_non_sp_diam3(n, seed=0, steps=15000):
    rng = random.Random(seed)
    # Start with C_5 blowup (which has alpha=2 and diam=4!)
    # Assign vertices to 5 parts
    parts = [i % 5 for i in range(n)]
    out = [0]*n
    for i in range(n):
        for j in range(n):
            if i == j: continue
            if parts[i] == parts[j]:
                if i < j: out[i] |= (1<<j)
            elif (parts[i] + 1) % 5 == parts[j]:
                out[i] |= (1<<j)
            elif (parts[i] + 2) % 5 == parts[j]:
                # keep some chords? No, in C_5 no chords gives alpha=2!
                pass
    # Wait: in C_5 blowup, parts 0 and 2 are non-adjacent, parts 0 and 3 are non-adjacent -> alpha=2!
    assert is_alpha_le_2(n, out) and is_sc(n, out) and diam_ge_3(n, out)
    best_sp_pairs = 999
    for step in range(steps):
        # propose flipping a random arc (u,v)
        u = rng.randrange(n)
        v = rng.randrange(n)
        if u == v: continue
        out[u] ^= (1<<v)
        if not is_alpha_le_2(n, out) or not is_sc(n, out) or not diam_ge_3(n, out):
            out[u] ^= (1<<v)
            continue
        qks = get_qks(n, out)
        full = (1<<n) - 1
        sp_cnt = 0
        for i in range(len(qks)):
            q1, r1 = qks[i]
            for j in range(i+1, len(qks)):
                q2, r2 = qks[j]
                if (q1 & q2) == 0 and (r1 | r2) == full:
                    sp_cnt += 1
        if sp_cnt == 0:
            ok, y_val, p_vals = exact_jss_lp(n, qks)
            print(f"FOUND non-SP diam>=3 alpha<=2 SC at n={n} (step {step})! out={out}, #QKs={len(qks)}, genInDom={has_gen_in_dom(n,out)}, JSS ok={ok}, max_y={y_val}")
            return out
        if sp_cnt <= best_sp_pairs or rng.random() < 0.08:
            best_sp_pairs = min(best_sp_pairs, sp_cnt)
        else:
            out[u] ^= (1<<v)
    print(f"n={n}: no non-SP diam>=3 found in {steps} steps (min sp_pairs={best_sp_pairs})")
    return None

for n in [7, 8, 9, 10]:
    find_non_sp_diam3(n, seed=100+n, steps=6000)
