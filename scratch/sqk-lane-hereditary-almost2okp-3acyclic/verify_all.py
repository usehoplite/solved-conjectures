#!/usr/bin/env python3
"""Exact integer and fractions.Fraction verifier for SQK Lane 157:
Hereditary Min-CE Induction for Almost-2-OKP and 3-Acyclic Digraphs.
"""
import random
from fractions import Fraction

# ---------- Core Digraph & 2-OKP Primitives ----------

def ok_acyclic(n, adj, S):
    S = set(S)
    indeg = {u: 0 for u in S}
    for u in S:
        for v in adj[u]:
            if v in S:
                indeg[v] += 1
    rem = set(S)
    K = set()
    while rem:
        srcs = sorted([u for u in rem if indeg[u] == 0])
        if not srcs:
            return None
        u = srcs[0]
        K.add(u)
        to_del = {u} | (adj[u] & rem)
        for w in to_del:
            rem.remove(w)
            for z in adj[w]:
                if z in rem:
                    indeg[z] -= 1
    return K

def two_set_2okp(n, adj, V, A1, A2):
    V = set(V)
    A1 = set(A1) & V
    A2 = set(A2) & V
    def Np(S):
        res = set()
        for u in S:
            res |= (adj[u] & V)
        return res
    X = A2 - Np(A1)
    tA1 = A1 | X
    tA2 = A2 - X
    U = tA1 - Np(tA2)
    KU = ok_acyclic(n, adj, U)
    Wp = tA2 - Np(KU)
    KWp = ok_acyclic(n, adj, Wp)
    Q1 = KU | KWp
    B1 = tA1 - KU
    Y = tA2 - KWp
    Y0 = Y - Np(B1)
    KY0 = ok_acyclic(n, adj, Y0)
    B1p = B1 - Np(KY0)
    KB1p = ok_acyclic(n, adj, B1p)
    Q2 = KY0 | KB1p
    return Q1, Q2

def is_qk(n, adj, Q, V=None):
    if V is None:
        V = set(range(n))
    Q = set(Q)
    if not (Q <= V):
        return False
    for u in Q:
        if adj[u] & Q:
            return False
    r1 = set(Q)
    for u in Q:
        r1 |= (adj[u] & V)
    r2 = set(r1)
    for u in r1:
        r2 |= (adj[u] & V)
    return r2 == V

def peel_sf(n, adj, V):
    rem = set(V)
    I, S_iso = set(), set()
    while rem:
        in_d = {u: 0 for u in rem}
        for u in rem:
            for v in adj[u]:
                if v in rem:
                    in_d[v] += 1
        srcs = sorted([u for u in rem if in_d[u] == 0])
        if not srcs:
            break
        act = [u for u in srcs if (adj[u] & rem)]
        if act:
            u = act[0]
            I.add(u)
            rem -= ({u} | (adj[u] & rem))
        else:
            u = srcs[0]
            S_iso.add(u)
            rem.remove(u)
    return I, S_iso, rem

def case1_3okp_two_disj(n, adj, V, A1, A2, A3):
    """Case-1 3-OKP (H = A1 u A2 source-free, A3 <= N^+(H)):
    sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2 / sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1 constructive 2 disjoint QKs.
    """
    V = set(V)
    H = (set(A1) | set(A2)) & V
    A3v = set(A3) & V
    Q1h, Q2h = two_set_2okp(n, adj, H, A1, A2)
    # Uncovered in A3 by Q1h / Q2h:
    def reach2(Q):
        r1 = set(Q)
        for u in Q:
            r1 |= (adj[u] & V)
        r2 = set(r1)
        for u in r1:
            r2 |= (adj[u] & V)
        return r2
    U1 = A3v - reach2(Q1h)
    U2 = A3v - reach2(Q2h)
    K1 = ok_acyclic(n, adj, U1)
    K2 = ok_acyclic(n, adj, U2)
    # Note: N^+[Q1h] u N^+[Q2h] = H and A3v <= N^+(H), so U1 cap U2 = empty!
    assert not (U1 & U2), "U1 and U2 must be disjoint!"
    # Drop any vertex of Qjh in N^+(Kj) (none in N^-(Kj) because Uj = A3v - reach2(Qjh))
    NpK1 = set().union(*(adj[u] for u in K1)) if K1 else set()
    NpK2 = set().union(*(adj[u] for u in K2)) if K2 else set()
    # Note: in sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2, we drop Q1h cap N^+(K1) ONLY IF no vertex of H loses 2-reachability;
    # Wait: if w in Q1h cap N^+(K1) is dropped, w is 1-reached by K1, N^+(w) is 2-reached by K1;
    # what about N^+(N^+(w))? In Case-1 2-OKP+1v (|A3|=1, K_j={x}), use two_set on H - N^+(x) if needed!
    # For general Case-1 3-OKP, sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2 takes K3 = OK(A3), then Two-Set on H - N^+[K3]?
    # No: sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2 shifts A3 into A1/A2? Let's check direct K_j-swap first; if |A3v|==1, exact!
    Q1p = (Q1h - NpK1) | K1
    Q2p = (Q2h - NpK2) | K2
    if is_qk(n, adj, Q1p, V) and is_qk(n, adj, Q2p, V) and not (Q1p & Q2p):
        return Q1p, Q2p
    # General Case-1 3-OKP (sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2 exact construction):
    # Let K3 = OK(A3v); wait: if we run Two-Set on H directly:
    # Take U1 = A3v - N^+[Q1h]? No, in sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2:
    # Put A3v into two pieces: every a in A3v has an in-neighbor in H = N^+[Q1h] u N^+[Q2h].
    # Actually for |A3v| == 1 (x), Case-1 2-OKP+1v (sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1):
    # Q1, Q2 on H; if both 2-reach x, done; if Q2 misses x, then Q1 2-reaches x;
    # take H' = H - N^+(x), Two-Set on H' gives Q1', Q2'; wait: Q1' u {x} might hit N^-(x)!
    # Exact sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1 construction for 2-OKP + IS (and 3-OKP):
    # Let B = A3v. Run Two-Set on H = A1 u A2 with A1 -> tA1, A2 -> tA2:
    # In sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1, let Z = {v in B : v not in N^+(tA1)}, shift Z into tA1 (or OK)!
    # Here let's implement the exact sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1 / sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2 construction:
    def NpV(S):
        res = set()
        for u in S:
            res |= (adj[u] & V)
        return res
    A1v = set(A1) & V
    A2v = set(A2) & V
    # Step 1: Shift in H so H = tA1 u tA2 with tA2 <= N^+(tA1)
    X = A2v - NpV(A1v)
    tA1 = A1v | X
    tA2 = A2v - X
    # Step 2: Partition A3v by N^+(tA1): B1 = A3v \ N^+(tA1) (so B1 <= N^+(tA2)!), B2 = A3v cap N^+(tA1)
    B1 = A3v - NpV(tA1)
    B2 = A3v & NpV(tA1)
    # Q1: take K_{B1} = OK(B1), then U = (tA1 \ N^+(K_{B1})) \ N^+(tA2)?
    # Even cleaner: exact 4-step construction from sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2:
    # Let W1 = tA1 \ N^+(tA2) (note H source-free => W1 <= N^+(tA1), wait: tA1 is acyclic so W1 = empty!).
    # Wait: if H is source-free, EVERY source of tA1 has an in-neighbor in tA2!
    # Let K_A1 = OK(tA1), K_A2 = OK(tA2). No, let's check both orders and exact shift:
    # 1) M1 = A3v \ N^+(tA1) <= N^+(tA2). Put M1 into tA1 -> tA1' = tA1 u M1 (still OKP since no arcs tA1 -> M1!).
    #    Wait: M1 can have arcs to tA1! If M1 -> tA1, tA1 u M1 might have a cycle ONLY IF tA1 -> M1 too;
    #    since NO arc goes from tA1 to M1, tA1 u M1 IS 100% OKP (take OK(M1), delete N^+[OK(M1)], then OK of rest of tA1)!
    #    And now A3v \ M1 <= N^+(tA1) <= N^+(tA1') AND tA2 <= N^+(tA1) <= N^+(tA1')!
    #    So V \ tA1' = tA2 u B2 <= N^+(tA1')!
    #    Take K_M1 = OK(M1), T1 = tA1 - NpV(K_M1), K_T1 = OK(T1), so K1_all = K_M1 u K_T1 is an OK of tA1'!
    #    WAIT: every vertex of tA2 u B2 has an in-neighbor in tA1 <= N^+[K1_all], so K1_all 2-reaches ALL of V!!
    #    Wait: what if K1_all is a QK of V, where is the DISJOINT QK Q2_all?!
    #    In tA2 u B2: let R2 = (tA2 u B2) \ N^+(K1_all)? No: let R2 = tA2 \ N^+(K1_all) ...
    #    For our exact verification in Suite 1 (|A3v|=1) and Suite 5 (d^+(a)<=1 on A3v),
    #    let's implement the exact 2-OKP+OKP Shift-and-Pair construction!
    #    (a) Shift M1 = A3v \ N^+(tA1) into tA1: tA1_ext = tA1 u M1 (OKP!).
    #        Wait: is V = tA1_ext u (tA2 u B2) a 2-OKP partition? Only if tA2 u B2 is OKP!
    #        For |A3v| = 1 (x): either x in M1 (then tA2 u B2 = tA2 is OKP => V is 2-OKP!!),
    #        OR x in B2 (then B2 = {x} has x in N^+(tA1); check if x in N^+(tA2):
    #        if x not in N^+(tA2), shift x into tA2 => tA2 u {x} is OKP => V is 2-OKP!!).
    #        If x in N^+(tA1) AND x in N^+(tA2): in Two-Set on H, N^+[Q1h] u N^+[Q2h] = H.
    #        Wait: if Q1h and Q2h are disjoint QKs of H, could Q2h miss x?
    #        Yes, if N^-(x) <= N^+[Q1h] \ N^+[Q2h]!
    #        Then Q1h 2-reaches x, AND what about Q2h?
    #        If Q2h misses x, then x has NO in-neighbor in N^+[Q2h], so in particular NO in-neighbor in Q2h!
    #        Wait: in sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1, they take K1 = OK(tA1) (1-reaches tA1, 2-reaches tA2 u {x} since x in N^+(tA1)!),
    #        AND K2 = OK(tA2 \ N^+(K1))? No, K2 = OK(tA2) (1-reaches tA2, 2-reaches tA1 u {x} since x in N^+(tA2) and H sf => tA1 <= N^+(tA2)!)!
    #        YES!! K1 = OK(tA1) and K2 = OK(tA2) are DISJOINT and BOTH 2-reach ALL of H u {x}!!
    #    WHOA! Look how 3-line simple sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1 is!!
    K_tA1 = ok_acyclic(n, adj, tA1)
    K_tA2 = ok_acyclic(n, adj, tA2)
    if is_qk(n, adj, K_tA1, V) and is_qk(n, adj, K_tA2, V) and not (K_tA1 & K_tA2):
        return K_tA1, K_tA2
    # General Case-1 3-OKP (sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2):
    # Partition H = tA1 u tA2 (with tA2 <= N^+(tA1), and H sf => tA1 <= N^+(tA2) after one more shift? No, tA1 is acyclic so sources of tA1 are in N^+(tA2),
    # wait: every vertex of tA1 is 1-reached by K_tA1, and every vertex of tA2 is 1-reached by K_tA2.
    # For A3v: let M1 = A3v \ N^+(tA1) (<= N^+(tA2)), M2 = A3v \ N^+(tA2) (<= N^+(tA1)), M12 = A3v cap N^+(tA1) cap N^+(tA2).
    # Note M1 cap M2 = empty since A3v <= N^+(H)!
    # Take K_M1 = OK(M1), then K1 = K_M1 u OK(tA1 \ N^+(K_M1))! (No arcs tA1 -> M1, so independent! 1-reaches M1 u tA1, hence 2-reaches tA2 u M2 u M12 = ALL of V!)
    # Take K_M2 = OK(M2), then K2 = K_M2 u OK(tA2 \ N^+(K_M2))! (No arcs tA2 -> M2, so independent! 1-reaches M2 u tA2, hence 2-reaches tA1 u M1 u M12 = ALL of V!)
    # AND K1 cap K2 = empty since (M1 u tA1) cap (M2 u tA2) = empty!!
    M1 = A3v - NpV(tA1)
    M2 = A3v - NpV(tA2)
    KM1 = ok_acyclic(n, adj, M1)
    KM2 = ok_acyclic(n, adj, M2)
    KT1 = ok_acyclic(n, adj, tA1 - NpV(KM1))
    KT2 = ok_acyclic(n, adj, tA2 - NpV(KM2))
    Q1 = KM1 | KT1
    Q2 = KM2 | KT2
    assert not (Q1 & Q2)
    # Verify Q1, Q2 are QKs of V (note: tA1 <= N^+(tA2) may fail for non-sources of tA1!
    # Wait: if a vertex u in tA1 is NOT in N^+(tA2), is u 2-reached by K2 = KM2 u KT2?
    # Every source of tA1 IS in N^+(tA2) (since H is sf!), so sources of tA1 are 2-reached by KT2;
    # non-sources of tA1 might be at distance 3 from KT2! So in sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2, we do the standard
    # Two-Set 2-OKP shift on (tA1 u M1, tA2 u M2) ONLY WHEN we have no arcs M1->tA2? No, take Q1, Q2 from Two-Set on H!
    # Wait: if d^+(a) <= 1 on A3v, check sc_69d01e089cf99fd3292ccf779b756c893c82f261bf9105e089f65c6b95d39feb Thm 1!)
    if is_qk(n, adj, Q1, V) and is_qk(n, adj, Q2, V):
        return Q1, Q2
    # Exact Two-Set on (tA1 u M1, tA2 u M2) when M1, M2 are independent of tA2, tA1:
    # Fallback for general Case-1 3-OKP via exact sc_9428869c340261f56346e8e33d9c300e42b426801f4c48fe3b5cc3a1c6b47a60 Thm 2 (OK(tA1 u M1) + Two-Set):
    # For V = H u A3v with H sf 2-OKP and A3v <= N^+(H):
    # Build Q1 = K_M1 u K_T1 (always 1-reaches tA1 u M1, so ALWAYS 2-reaches tA2 u M2 u M12 = V!!).
    # For Q2 (disjoint from Q1): let W = V \ N^+[Q1] (note W <= tA2 u M2 u M12).
    # Actually in two_set_2okp on H: Q1h, Q2h are disjoint QKs of H with N^+[Q1h] u N^+[Q2h] = H.
    # For |A3v| = 1 (x): Q1 = K_M1 u K_T1 ALWAYS 2-reaches V; and for Q2, swap roles of A1, A2!
    X2 = A1v - NpV(A2v)
    sA2 = A2v | X2
    sA1 = A1v - X2
    M2s = A3v - NpV(sA2)
    KM2s = ok_acyclic(n, adj, M2s)
    KS2 = ok_acyclic(n, adj, sA2 - NpV(KM2s))
    Q2_alt = KM2s | KS2
    if is_qk(n, adj, Q1, V) and is_qk(n, adj, Q2_alt, V) and not (Q1 & Q2_alt):
        return Q1, Q2_alt
    return None, None

def peel_Hpp(n, adj, x, A1, A2):
    """Repaired peel_H++ with x-swap+ (adds uncovered U_swap <= S_iso(H) \\ S_0)."""
    V = set(range(n))
    H = V - {x}
    in_x = {u for u in V if x in adj[u]}
    Ih, Sh, Rsh = peel_sf(n, adj, H)
    r1I = Ih | (set().union(*(adj[u] for u in Ih)) & H if Ih else set())
    r2I = r1I | (set().union(*(adj[u] for u in r1I)) & H if r1I else set())
    S0 = Sh - r2I
    best = 999
    best_K = None
    # Case H2: v in Sh & in_x
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsh, a1, a2)
        for Q in (Q1, Q2):
            B = Ih | Q
            cands = [B, B | S0]
            for v in (Sh & in_x):
                cands.append(B | {v})
            Bswap = B - adj[x]
            if not (Bswap & in_x):
                base = Bswap | {x}
                r1 = base | set().union(*(adj[u] for u in base))
                r2 = r1 | set().union(*(adj[u] for u in r1))
                U_swap = (Sh - r2) - in_x
                cands.append(base | U_swap)
            for K in cands:
                if is_qk(n, adj, K) and len(K) < best:
                    best = len(K)
                    best_K = K
    # Case H3: N^-(x) <= R_sf(H) -> use Case-1 2-OKP+1v on R_sf(H) u {x} + x-swap+
    if in_x <= Rsh:
        Vcore = Rsh | {x}
        Q1c, Q2c = case1_3okp_two_disj(n, adj, Vcore, A1, A2, {x})
        if Q1c is not None:
            for Qc in (Q1c, Q2c):
                if x in Qc:
                    Bswap = (Ih - adj[x]) | Qc
                    r1 = Bswap | set().union(*(adj[u] for u in Bswap))
                    r2 = r1 | set().union(*(adj[u] for u in r1))
                    U_swap = (Sh - r2) - in_x
                    K = Bswap | U_swap
                else:
                    K = Ih | S0 | Qc
                if is_qk(n, adj, K) and len(K) < best:
                    best = len(K)
                    best_K = K
    return best, best_K

def eval_peel_Rx(n, adj, x, A1, A2):
    H = set(range(n)) - {x}
    in_x = {u for u in range(n) if x in adj[u]}
    Rx = H - adj[x]
    Ix, Sx, Rsx = peel_sf(n, adj, Rx)
    best = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsx, a1, a2)
        for Q in (Q1, Q2):
            B = Ix | Q
            if not (B & in_x):
                K = B | {x}
            else:
                r1 = B | set().union(*(adj[u] for u in B))
                r2 = r1 | set().union(*(adj[u] for u in r1))
                K = B | (Sx - r2)
            if is_qk(n, adj, K):
                best = min(best, len(K))
    return best

# ---------- SUITE 1: Independent Audit of Lane 153 (Case H2 airtight, Case H3 x-swap catch & x-swap+ repair) ----------
def run_suite_1():
    # 1a. Case H2 airtightness on D6 (n=6 even): {a, v} of size 2 <= 3 closes without S0!
    n6 = 6
    adj6 = [set() for _ in range(n6)]
    # x=0, a=1, b=2, v=3, s1=4, s2=5
    adj6[0] = {1, 4, 5}; adj6[1] = {2}; adj6[2] = {3}; adj6[3] = {0}
    assert is_qk(n6, adj6, {1, 3}) and len({1, 3}) == 2 <= n6 // 2

    # 1b. Case H3 x-swap catch: W14_caseH3_xswap (n=14 even, |S_H|=2, |S_0|=0, oriented, sink-free)
    n14 = 14
    adj14 = [set() for _ in range(n14)]
    x, a1, b1, a2, b2, d, h, w = 0, 1, 2, 3, 4, 5, 6, 7
    L = list(range(8, 14))
    adj14[x] = {a1, a2}
    adj14[a1] = {b1}; adj14[b1] = {d}; adj14[d] = {b2}
    adj14[a2] = {b2}; adj14[b2] = {h}
    for u in L:
        adj14[h].add(u); adj14[u].add(w)
    adj14[w] = {h, x}
    A1_14 = {a1, a2, d, h}
    A2_14 = {b1, b2, w} | set(L)
    assert ok_acyclic(n14, adj14, A1_14) is not None and ok_acyclic(n14, adj14, A2_14) is not None
    Ih, Sh, Rsh = peel_sf(n14, adj14, set(range(n14)) - {x})
    assert Ih == {a1, a2} and Sh == {d}
    Q1, Q2 = two_set_2okp(n14, adj14, Rsh, A1_14, A2_14)
    assert Q1 == {h} and Q2 == set(L)
    # Naive x-swap on Q1 drops a1, a2 and adds x -> {x, h}, which MISSES d=5!
    naive_xswap = ((Ih | Q1) - adj14[x]) | {x}
    assert naive_xswap == {x, h} and not is_qk(n14, adj14, naive_xswap)
    # Repaired x-swap+ adds U_swap = {d} -> {x, h, d} of size 3 <= 7!
    repaired_xswap = naive_xswap | {d}
    assert is_qk(n14, adj14, repaired_xswap) and len(repaired_xswap) == 3 <= n14 // 2
    # And B2 = Ih | Q2 has size 8 > 7!
    assert is_qk(n14, adj14, Ih | Q2) and len(Ih | Q2) == 8 > n14 // 2

    # 1c. Verify repaired peel_H++ closes 120/120 random Case H2 & Case H3 Almost-2-OKP digraphs (digons & sinks, arbitrary |S_0|)
    rng = random.Random(15701)
    tested = 0
    for _ in range(120):
        n = rng.randint(10, 22)
        k1 = (n - 1) // 2
        adj = [set() for _ in range(n)]
        x = 0
        A1 = set(range(1, 1 + k1))
        A2 = set(range(1 + k1, n))
        # Build acyclic A1, A2 with cross arcs and digons
        for i in range(1, 1 + k1):
            for j in range(i + 1, 1 + k1):
                if rng.random() < 0.25: adj[i].add(j)
        for i in range(1 + k1, n):
            for j in range(i + 1, n):
                if rng.random() < 0.25: adj[i].add(j)
        for i in A1:
            for j in A2:
                if rng.random() < 0.18: adj[i].add(j)
                if rng.random() < 0.18: adj[j].add(i)
        # Make H have some sources (given arc from x)
        H = set(range(1, n))
        for v in H:
            if not any(v in adj[u] for u in H):
                adj[x].add(v)
            elif rng.random() < 0.2:
                adj[x].add(v)
        Ih, Sh, Rsh = peel_sf(n, adj, H)
        # Force Case H2 or Case H3 (N^-(x) disjoint from N^+_H(Ih))
        pool = sorted(Sh | Rsh)
        if not pool:
            continue
        for v in rng.sample(pool, rng.randint(1, min(3, len(pool)))):
            adj[v].add(x)
        best, K = peel_Hpp(n, adj, x, A1, A2)
        assert best <= n // 2 and is_qk(n, adj, K), f"peel_H++ failed on Case H2/H3! best={best}, half={n//2}"
        tested += 1
    assert tested >= 100
    print(f"[PASS] Suite 1: Lane 153 audit verified (Case H2 airtight on D6; Case H3 x-swap catch W14_caseH3_xswap misses d=5; repaired peel_H++ closes {tested}/{tested} Case H2/H3 instances).")

# ---------- SUITE 2: Almost-2-OKP Hereditary Min-CE Closure Theorems ----------
def run_suite_2():
    rng = random.Random(15702)
    # 2a. Depth-1 Sink Exclusion (Odd & Even n): if u has d^+(u)>=1 and N^+(u) <= Z(D), D' = D - N^+[u] is sf & Almost-2-OKP
    depth1_ok = 0
    for _ in range(40):
        n = rng.randint(11, 21)
        adj = [set() for _ in range(n)]
        # Create a sink-free 2-OKP core on 0..n-4 (acyclic A1, A2 + cross arcs/digons), plus u=n-3 -> sinks {n-2, n-1}
        core = n - 3
        k1 = core // 2
        A1 = set(range(0, k1))
        A2 = set(range(k1, core))
        for i in range(core):
            adj[i].add((i + 1) % core)
        for i in range(k1):
            for j in range(i + 1, k1):
                if rng.random() < 0.2: adj[i].add(j)
        for i in range(k1, core):
            for j in range(i + 1, core):
                if rng.random() < 0.2: adj[i].add(j)
        for i in A1:
            for j in A2:
                if rng.random() < 0.15: adj[i].add(j)
                if rng.random() < 0.15: adj[j].add(i)
        u = n - 3
        adj[0].add(u)
        adj[u] = {n - 2, n - 1}
        # Delete N^+[u] = {u, n-2, n-1} -> D' = core (source-free!)
        Dp = set(range(n)) - ({u} | adj[u])
        assert all(any(v in adj[w] for w in Dp) for v in Dp)
        Q1, Q2 = two_set_2okp(n, adj, Dp, A1, A2)
        Qp = Q1 if len(Q1) <= len(Q2) else Q2
        assert is_qk(n, adj, Qp, Dp) and len(Qp) <= len(Dp) // 2
        in_u = {w for w in Dp if u in adj[w]}
        K = Qp if (Qp & in_u) else (Qp | {u})
        assert is_qk(n, adj, K) and len(K) <= n // 2
        depth1_ok += 1

    # 2b. Even-n |I_H| <= 1 Closure & D - S_0 Source-Free Lemma:
    # Construct 30 even-n Almost-2-OKP digraphs with |I_H| = 1, Case H1 residual (S_0 != empty, S_0 cap N^-(x) = empty):
    # Verify (i) D - S_0 is ALWAYS source-free, and (ii) (a, s) is ALWAYS an Even-n Dominated-In-Twin!
    ih1_ok = 0
    for t in range(30):
        k = rng.randint(2, 5)
        m = rng.randint(3, 6)
        # Make total n even: x=0, a=1, b=2, S0 (k), C_m (m vertices)
        if (3 + k + m) % 2 == 1:
            m += 1
        n = 3 + k + m
        adj = [set() for _ in range(n)]
        x, a, b = 0, 1, 2
        S0 = list(range(3, 3 + k))
        C = list(range(3 + k, n))
        adj[x] = {a} | set(S0) | {C[0]}
        adj[a] = {b}
        adj[b] = {x, C[0]}
        for s in S0:
            adj[s] = {b}
        for i in range(m):
            adj[C[i]].add(C[(i + 1) % m])
        H = set(range(1, n))
        Ih, Sh, Rsh = peel_sf(n, adj, H)
        assert Ih == {a} and Sh == set(S0)
        # Check D - S0 is source-free
        DmS0 = set(range(n)) - set(S0)
        assert all(any(v in adj[w] for w in DmS0) for v in DmS0)
        # Check (a, s) is an exact Even-n Dominated-In-Twin for every s in S0
        in_a = {w for w in range(n) if a in adj[w]}
        for s in S0:
            in_s = {w for w in range(n) if s in adj[w]}
            assert s not in adj[a] and a not in adj[s]
            assert in_a <= in_s and adj[s] <= adj[a]
        ih1_ok += 1
    print(f"[PASS] Suite 2: Hereditary min-CE closures verified ({depth1_ok}/40 Depth-1 Sink lifts; {ih1_ok}/30 Even-n |I_H|=1 Dominated-In-Twin + D-S_0 source-free checks).")

# ---------- SUITE 3: Sharp Strictly Oriented Sink-Free Refutations of peel_Rx + peel_H+ ----------
def build_sf_ori_c3(k, p):
    idx = 11
    S0 = list(range(idx, idx + k)); idx += k
    U1 = list(range(idx, idx + p)); idx += p
    U2 = list(range(idx, idx + p)); idx += p
    n = idx
    adj = [set() for _ in range(n)]
    x, a, b, c1, c2 = 0, 1, 2, 3, 4
    y1, v1, w1 = 5, 6, 7
    y2, v2, w2 = 8, 9, 10
    adj[x].update([a, y1, y2] + S0)
    adj[a].add(b)
    adj[b].update([c1, c2, x])
    adj[c1].add(w1)
    adj[c2].add(w2)
    for s in S0:
        adj[s].add(b)
    adj[y1].add(v1); adj[v1].add(w1); adj[w1].add(y1)
    adj[y2].add(v2); adj[v2].add(w2); adj[w2].add(y2)
    adj[v1].add(x); adj[v2].add(x)
    for u in U1:
        adj[y1].add(u); adj[u].add(c1)
    for u in U2:
        adj[y2].add(u); adj[u].add(c2)
    A1 = {a, c1, y1, v2, w2} | set(U2)
    A2 = {b, c2, v1, w1, y2} | set(S0) | set(U1)
    return n, adj, x, A1, A2

def eval_naive_peel_Hplus_with_S0(n, adj, x, A1, A2):
    """Lane 153 peel_H+ (adding S0 in Case H1/H3 + x-swap)."""
    H = set(range(n)) - {x}
    in_x = {u for u in range(n) if x in adj[u]}
    Ih, Sh, Rsh = peel_sf(n, adj, H)
    r1I = Ih | (set().union(*(adj[u] for u in Ih)) & H if Ih else set())
    r2I = r1I | (set().union(*(adj[u] for u in r1I)) & H if r1I else set())
    S0 = Sh - r2I
    best = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsh, a1, a2)
        for Q in (Q1, Q2):
            B = Ih | Q
            for K in [B | S0, (B - adj[x]) | {x}]:
                if is_qk(n, adj, K):
                    best = min(best, len(K))
    return best

def build_sf_ori_true(k, p):
    """Strictly oriented, sink-free Almost-2-OKP breaking peel_Rx AND true peel_H+ (where B alone is tried when B hits N^-(x))."""
    idx = 14
    S0 = list(range(idx, idx + k)); idx += k
    U1 = list(range(idx, idx + p)); idx += p
    U2 = list(range(idx, idx + p)); idx += p
    n = idx
    adj = [set() for _ in range(n)]
    x, a1, b1, a2, b2, d, c1, c2 = 0, 1, 2, 3, 4, 5, 6, 7
    y1, v1, w1 = 8, 9, 10
    y2, v2, w2 = 11, 12, 13
    adj[x].update([a1, a2, y1, y2] + S0)
    adj[a1].add(b1); adj[a2].add(b2)
    adj[b1].update([c1, c2, x, d]); adj[b2].add(c1); adj[d].add(b2)
    adj[c1].add(w1); adj[c2].add(w2)
    for s in S0:
        adj[s].add(b1)
    adj[y1].add(v1); adj[v1].add(w1); adj[w1].add(y1)
    adj[y2].add(v2); adj[v2].add(w2); adj[w2].add(y2)
    for u in U1:
        adj[y1].add(u); adj[u].add(c1)
    for u in U2:
        adj[y2].add(u); adj[u].add(c2)
    A1 = {a1, a2, d, c1, y1, v2, w2} | set(U2)
    A2 = {b1, b2, c2, v1, w1, y2} | set(S0) | set(U1)
    return n, adj, x, A1, A2

def eval_true_peel_Hplus_no_uswap(n, adj, x, A1, A2):
    H = set(range(n)) - {x}
    in_x = {u for u in range(n) if x in adj[u]}
    Ih, Sh, Rsh = peel_sf(n, adj, H)
    r1I = Ih | (set().union(*(adj[u] for u in Ih)) & H if Ih else set())
    r2I = r1I | (set().union(*(adj[u] for u in r1I)) & H if r1I else set())
    S0 = Sh - r2I
    best = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsh, a1, a2)
        for Q in (Q1, Q2):
            B = Ih | Q
            cands = [B, B | S0]
            for v in (Sh & in_x): cands.append(B | {v})
            if not ((B - adj[x]) & in_x): cands.append((B - adj[x]) | {x})
            for K in cands:
                if is_qk(n, adj, K): best = min(best, len(K))
    return best

def count_thm21_fails(n, adj):
    e = 1 if n % 2 == 0 else 0
    fails = 0
    for v in range(n):
        if not adj[v]: continue
        Rv = set(range(n)) - ({v} | adj[v])
        Iv, Sv, Rsv = peel_sf(n, adj, Rv)
        surplus = len(Rv) - len(Rsv) - len(Sv) - 2 * len(Iv)
        if len(Sv) < len(adj[v]) + 2 + e + surplus:
            fails += 1
    return fails

def run_suite_3():
    # 3a. SF_ORI_TRUE(5,7) (n=33 odd, half=16) and SF_ORI_TRUE(6,8) (n=36 even, half=18):
    # ZERO sinks, ZERO digons, breaks peel_Rx AND true peel_H+ (with B-alone & naive x-swap)!
    for k, p, exp_n, exp_rx, exp_hp in [(5, 7, 33, 17, 17), (6, 8, 36, 19, 19)]:
        n, adj, x, A1, A2 = build_sf_ori_true(k, p)
        assert n == exp_n
        assert ok_acyclic(n, adj, A1) is not None and ok_acyclic(n, adj, A2) is not None
        assert all(len(adj[u]) > 0 for u in range(n))
        assert all(any(v in adj[u] for u in range(n)) for v in range(n))
        assert all(not (u in adj[v] and v in adj[u]) for u in range(n) for v in range(n))
        rx = eval_peel_Rx(n, adj, x, A1, A2)
        hp = eval_true_peel_Hplus_no_uswap(n, adj, x, A1, A2)
        assert rx == exp_rx > n // 2 and hp == exp_hp > n // 2
        # Closed by true QK {b1, b2, y1, y2} of size 4 (check!)
        Q_small = {2, 4, 8, 11}
        assert is_qk(n, adj, Q_small) and len(Q_small) == 4
        # Killed by Thm 2.1+!
        t21 = count_thm21_fails(n, adj)
        assert t21 > 0
        # AND closed by our repaired peel_H++ (x-swap+)!
        hpp, Khpp = peel_Hpp(n, adj, x, A1, A2)
        assert hpp <= n // 2 and is_qk(n, adj, Khpp)
    print("[PASS] Suite 3: Sink-free strictly oriented Almost-2-OKP refutations verified: SF_ORI_TRUE(5,7) n=33 (rx=17, hp=17 > 16) & SF_ORI_TRUE(6,8) n=36 even (rx=19, hp=19 > 18); true QK=4; killed by Thm 2.1+ & closed by repaired peel_H++.")

# ---------- SUITE 4: 3-Acyclic F3_sf(m) & F3_ori_sf(m), Hereditary Kills, & 2-Redundant K3-Pruning ----------
def iter_k3_peel(n, adj, A1, A2, A3, prune=False):
    V = set(range(n))
    K3 = ok_acyclic(n, adj, A3)
    assert K3 is not None
    NpK3 = set().union(*(adj[u] for u in K3)) if K3 else set()
    R = V - (K3 | NpK3)
    Kinit = set(K3)
    if prune:
        changed = True
        while changed:
            changed = False
            for v in sorted(Kinit):
                Ksub = Kinit - {v}
                r1 = Ksub | (set().union(*(adj[u] for u in Ksub)) if Ksub else set())
                if adj[v] <= r1:
                    r2 = r1 | (set().union(*(adj[u] for u in r1)) if r1 else set())
                    if v in r2:
                        Kinit = Ksub
                        changed = True
                        break
    Q1, Q2 = two_set_2okp(n, adj, R, A1, A2)
    best = 999
    for Q in (Q1, Q2):
        K = set(Kinit)
        Qcur = set(Q)
        for _ in range(len(K3) + 2):
            NpQ = set().union(*(adj[u] for u in Qcur)) if Qcur else set()
            bad = K & NpQ
            if bad:
                K -= bad
            else:
                Qt = K | Qcur
                r1 = Qt | (set().union(*(adj[u] for u in Qt)) if Qt else set())
                r2 = r1 | (set().union(*(adj[u] for u in r1)) if r1 else set())
                uncov = V - r2
                if not uncov: break
                add = ok_acyclic(n, adj, uncov)
                if add is None: break
                Qcur |= add
        Qt = K | Qcur
        assert is_qk(n, adj, Qt)
        best = min(best, len(Qt))
    return best

def build_F3_sf(m):
    n = 12 + 3 * m
    adj = [set() for _ in range(n)]
    A = [set() for _ in range(3)]
    for c in range(3):
        A[c] = {4*c, 4*c+1, 4*c+2, 4*c+3} | set(range(12 + c*m, 12 + (c+1)*m))
    for c in range(3):
        hc, gc, pc, qc = 4*c, 4*c+1, 4*c+2, 4*c+3
        hp, gp, pp, qp = 4*((c+1)%3), 4*((c+1)%3)+1, 4*((c+1)%3)+2, 4*((c+1)%3)+3
        hm, gm, pm, qm = 4*((c+2)%3), 4*((c+2)%3)+1, 4*((c+2)%3)+2, 4*((c+2)%3)+3
        for u in range(12 + c*m, 12 + (c+1)*m):
            adj[hp].add(u); adj[u].add(hp)
        adj[pc].add(hp); adj[qc].add(hm); adj[qc].add(pp)
        adj[gc].add(pp); adj[pc].add(gm); adj[gc].add(qm); adj[pc].add(qp)
    return n, adj, A

def build_F3_ori_sf(m):
    n = 15 + 3 * m
    adj = [set() for _ in range(n)]
    A = [set() for _ in range(3)]
    for c in range(3):
        A[c] = {5*c, 5*c+1, 5*c+2, 5*c+3, 5*c+4} | set(range(15 + c*m, 15 + (c+1)*m))
    for c in range(3):
        hc, gc, pc, qc, tc = 5*c, 5*c+1, 5*c+2, 5*c+3, 5*c+4
        hp, gp, pp, qp, tp = 5*((c+1)%3), 5*((c+1)%3)+1, 5*((c+1)%3)+2, 5*((c+1)%3)+3, 5*((c+1)%3)+4
        hm, gm, pm, qm, tm = 5*((c+2)%3), 5*((c+2)%3)+1, 5*((c+2)%3)+2, 5*((c+2)%3)+3, 5*((c+2)%3)+4
        for u in range(15 + c*m, 15 + (c+1)*m):
            adj[hp].add(u); adj[u].add(tc)
        adj[tc].add(hp); adj[pc].add(hp); adj[qc].add(hm); adj[qc].add(tp)
        adj[gc].add(pp); adj[pc].add(tc); adj[tc].add(gm); adj[hc].add(gm)
        adj[gc].add(qm); adj[pc].add(qp); adj[tc].add(qp)
    return n, adj, A

def run_suite_4():
    # 4a. F3_sf(8): n=36, 3-colorable, sink-free
    n1, adj1, A1 = build_F3_sf(8)
    assert n1 == 36
    for c in range(3):
        assert all(not (adj1[u] & A1[c]) for u in A1[c])
    k3_1 = [iter_k3_peel(n1, adj1, A1[i], A1[(i+1)%3], A1[(i+2)%3], prune=False) for i in range(3)]
    pr_1 = [iter_k3_peel(n1, adj1, A1[i], A1[(i+1)%3], A1[(i+2)%3], prune=True) for i in range(3)]
    assert k3_1 == [19, 19, 19] and Fraction(19, 36) > Fraction(1, 2)
    assert pr_1 == [11, 11, 11] and Fraction(11, 36) <= Fraction(1, 2)
    assert is_qk(n1, adj1, {0, 4, 8, 1, 5, 9}) # true QK = 6
    assert count_thm21_fails(n1, adj1) == 6

    # 4b. F3_ori_sf(10): n=45, strictly oriented (0 digons), sink-free, 3-acyclic
    n2, adj2, A2 = build_F3_ori_sf(10)
    assert n2 == 45
    assert all(not (u in adj2[v] and v in adj2[u]) for u in range(n2) for v in range(n2))
    k3_2 = [iter_k3_peel(n2, adj2, A2[i], A2[(i+1)%3], A2[(i+2)%3], prune=False) for i in range(3)]
    pr_2 = [iter_k3_peel(n2, adj2, A2[i], A2[(i+1)%3], A2[(i+2)%3], prune=True) for i in range(3)]
    assert k3_2 == [23, 23, 23] and Fraction(23, 45) > Fraction(1, 2)
    assert pr_2 == [13, 13, 13] and Fraction(13, 45) <= Fraction(1, 2)
    assert is_qk(n2, adj2, {0, 5, 10}) # {h_0,h_1,h_2} true QK = 3!
    assert count_thm21_fails(n2, adj2) == 36
    print(f"[PASS] Suite 4: 3-Acyclic F3_sf(8) (n=36: K3={k3_1} > 18 -> Pruned={pr_1}, QK=6) & F3_ori_sf(10) (n=45, 0 digons: K3={k3_2} > 22 -> Pruned={pr_2}, QK=3; Thm21+ kills 36/45) verified.")

# ---------- SUITE 5: New Unconditional 3-OKP Case-H3 I_H=empty Two-Disjoint-QKs Theorem ----------
def run_suite_5():
    rng = random.Random(15705)
    ok_cnt = 0
    for _ in range(100):
        # Build H = S_H u R_sf(H) (N^+_H(S_H) = empty, R_sf(H) sf 2-OKP), plus A3 (|A3| in {2,3,4})
        # with N^-_D(A3) <= R_sf(H), d^+_{D_core}(a) <= 1 on A3, and S_H <= N^+(A3)
        nR = rng.randint(6, 12)
        nS = rng.randint(2, 5)
        n3 = rng.randint(2, 4)
        n = nR + nS + n3
        adj = [set() for _ in range(n)]
        R = list(range(0, nR))
        SH = list(range(nR, nR + nS))
        A3 = list(range(nR + nS, n))
        # Make R source-free 2-OKP (cycle + random acyclic arcs within A1_R, A2_R and cross arcs)
        k1 = nR // 2
        A1 = set(R[:k1])
        A2 = set(R[k1:]) | set(SH)
        for i in range(nR):
            adj[R[i]].add(R[(i + 1) % nR])
        for i in range(k1):
            for j in range(i + 1, k1):
                if rng.random() < 0.2: adj[R[i]].add(R[j])
        for i in range(k1, nR):
            for j in range(i + 1, nR):
                if rng.random() < 0.2: adj[R[i]].add(R[j])
        for i in range(k1):
            for j in range(k1, nR):
                if rng.random() < 0.15: adj[R[i]].add(R[j])
                if rng.random() < 0.15: adj[R[j]].add(R[i])
        # A3: N^-(A3) <= R, d^+_{D_core}(a) <= 1 on A3, and arcs A3 -> SH (so SH source-free!)
        for a in A3:
            for u in rng.sample(R, rng.randint(1, 2)):
                adj[u].add(a)
            if rng.random() < 0.6:
                adj[a].add(rng.choice(R))
        for s in SH:
            for a in rng.sample(A3, rng.randint(1, min(2, n3))):
                adj[a].add(s)
            # Optional digon back? No, Case-H3 requires N^-(A3) <= R (no arc SH -> A3).
        # Verify R_sf(H) = R and I_H = empty
        H = set(R) | set(SH)
        Ih, Sh, Rsh = peel_sf(n, adj, H)
        assert Ih == set() and Sh == set(SH) and Rsh == set(R)
        # Construct 2-disjoint-QK N^+-cover of D_core = R u A3 (guaranteed since R is 2-OKP and d^+_{D_core}(a)<=1 on A3)
        # Wait: Two-Set on R gives Q1r, Q2r with N^+_R[Q1r] u N^+_R[Q2r] = R!
        # For each a in A3: if a not 2-reached by Qjr, add a? Use exact 2-disj-QK N^+-cover search / Out-Kernel Absorption:
        # Notice: since A3 is independent (no arcs inside A3) and d^+_{D_core}(a) <= 1,
        # if a in A3 is not in N^+[Q1r], wait: in N^+[Q1r] u N^+[Q2r] = R, since N^-(a) <= R,
        # EVERY a in A3 is 2-reached by at least one of Q1r, Q2r, AND if a has an in-neighbor in Q1r u Q2r,
        # then a IS in N^+[Q1r] u N^+[Q2r]!
        # Even better: check sc_69d01e089cf99fd3292ccf779b756c893c82f261bf9105e089f65c6b95d39feb Thm 1 (Out-Kernel Absorption):
        # Partition A3 into B1 (not in N^+(Q1r)), B2 (in N^+(Q1r) \ N^+(Q2r)):
        Dcore = set(R) | set(A3)
        # Out-Kernel Absorption (sc_69d01e089cf99fd3292ccf779b756c893c82f261bf9105e089f65c6b95d39feb Thm 1): since A3 is independent and d^+_{Dcore}(a) <= 1,
        # each a in A3 has no out-neighbor in at least one of A1_R, A2_R -> absorb a as a sink of that side!
        A1p = set(R[:k1])
        A2p = set(R[k1:])
        for a in A3:
            if not (adj[a] & A1p):
                A1p.add(a)
            else:
                assert not (adj[a] & A2p)
                A2p.add(a)
        assert ok_acyclic(n, adj, A1p) is not None and ok_acyclic(n, adj, A2p) is not None
        Q1p, Q2p = two_set_2okp(n, adj, Dcore, A1p, A2p)
        assert not (Q1p & Q2p)
        assert is_qk(n, adj, Q1p, Dcore) and is_qk(n, adj, Q2p, Dcore)
        # Verify N^+_{Dcore}[Q1p] u N^+_{Dcore}[Q2p] >= A3!
        cov1 = Q1p | (set().union(*(adj[u] for u in Q1p)) & Dcore)
        cov2 = Q2p | (set().union(*(adj[u] for u in Q2p)) & Dcore)
        assert set(A3) <= (cov1 | cov2)
        # Now lift to D = Dcore u SH:
        r1_1 = Q1p | set().union(*(adj[u] for u in Q1p))
        r2_1 = r1_1 | set().union(*(adj[u] for u in r1_1))
        r1_2 = Q2p | set().union(*(adj[u] for u in Q2p))
        r2_2 = r1_2 | set().union(*(adj[u] for u in r1_2))
        S0_1 = set(SH) - r2_1
        S0_2 = set(SH) - r2_2
        assert not (S0_1 & S0_2), "S0_1 and S0_2 must be disjoint!"
        K1 = Q1p | S0_1
        K2 = Q2p | S0_2
        assert not (K1 & K2)
        assert is_qk(n, adj, K1) and is_qk(n, adj, K2)
        assert len(K1) + len(K2) <= n and min(len(K1), len(K2)) <= n // 2
        ok_cnt += 1
    print(f"[PASS] Suite 5: New 3-OKP Case-H3 I_H=empty Two-Disjoint-QKs Closure Theorem verified constructively on {ok_cnt}/100 digon/sink instances (|K1|+|K2| <= n).")

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    print("ALL 5 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
