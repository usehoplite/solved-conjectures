from fractions import Fraction
from build_d14_and_target3 import is_sc, all_qks, count_sp, check_upgraded_thm21

def build_exact_k4_0sp():
    # Remember: in a |K|=4 kernel digraph with 0 disjK, we can use a 10-vertex gadget on V\K:
    # K = {0, 1, 2, 3}.
    # For each k in K, let k have private out-neighbor p_k (so N^-(p_k) cap K = {k}).
    # Wait: if N^-(p_k) = {k} (ONLY k points to p_k!) AND N^-(k) = A_k, then ANY QK not containing k
    # MUST either contain p_k OR hit A_k!
    # If we give each k TWO non-adjacent? No, ONE private vertex p_k and ONE in-neighbor?
    # Even better: recall the EXACT construction of a 0-SP |K|=4 digraph from S_4^* (a 4-vertex digraph on K):
    # S_4^* is the 4-vertex digraph with 0->1->2->0 (C_3) and 3->0, 3->1, 3->2 (or 0,1,2->3)!
    # Wait: in DMK / blowup of S_4^*:
    # For every arc u -> v of S_4^*, put an intermediate vertex x_{uv} with u -> x_{uv} -> v?
    # NO! Put K = {0, 1, 2, 3} with:
    #   - 6 vertices A = {4..9}, one for each ordered/unordered pair?
    # Let's test our clean 14v (K + E + P) where:
    #   E = {4..9} = digon-complement of C_6, e_{ab} -> a, b (and K \ {a,b} -> e_{ab} OR a,b -> e_{ab})
    #   P = {10..13}, i -> p_i, AND P -> E or E -> P?
    # Let's test the 8 natural orientations of (K-E, P-E, P-P) on 14v!
    pairs = [(0,1), (0,2), (1,2), (1,3), (2,3), (0,3)]
    for k_to_e in ["own", "other", "all"]:
        for p_to_e in ["none", "own", "other", "all"]:
            for p_clique in [False, True]:
                n = 14
                out = [set() for _ in range(n)]
                for i in range(4):
                    out[i].add(10 + i)
                for idx, (a, b) in enumerate(pairs):
                    e = 4 + idx
                    out[e].add(a); out[e].add(b)
                    for k in range(4):
                        if k_to_e == "own" and k in (a, b): out[k].add(e)
                        elif k_to_e == "other" and k not in (a, b): out[k].add(e)
                        elif k_to_e == "all": out[k].add(e)
                for i in range(6):
                    for j in range(6):
                        if i != j and (j - i) % 6 not in (1, 5):
                            out[4 + i].add(4 + j)
                for i in range(4):
                    for idx, (a, b) in enumerate(pairs):
                        if p_to_e == "own" and i in (a, b): out[10 + i].add(4 + idx)
                        elif p_to_e == "other" and i not in (a, b): out[10 + i].add(4 + idx)
                        elif p_to_e == "all": out[10 + i].add(4 + idx)
                if p_clique:
                    for i in range(4):
                        for j in range(4):
                            if i != j: out[10 + i].add(10 + j)
                qks = all_qks(n, out)
                disj_k = [q for q in qks if (q & 0b1111) == 0]
                sp = count_sp(n, out, qks)
                if len(disj_k) == 0 or sp == 0:
                    std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
                    print(f"HIT! k_to_e={k_to_e} p_to_e={p_to_e} p_clq={p_clique}: SC={is_sc(n, out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}, Std2.1={std}, Up2.1'={up}")

build_exact_k4_0sp()
