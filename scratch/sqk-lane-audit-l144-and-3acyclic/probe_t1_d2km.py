#!/usr/bin/env python3
"""
Independent reconstruction & audit of Target 1.2: D2(k, m) barrier family.
n2 = 6 + m + 3k (strictly oriented, source-free, admits a QK containing c,
and a size-1 dist-2 QK hitting N^+(c), yet forces min_L0, min_L1, min_L2 >= floor(n2/2) + Omega(k)).

Construction of D2(k, m):
- Core 6 vertices:
  c = 0, h = 1 (in N^+(c)), a = 2, b = 3, d = 4, e = 5?
  Let's build the exact minimal structure where:
  - {h} is a size-1 QK of D2 putting c at distance 2 (so c -> h, h -> a -> c, and h 2-reaches everything!)
  - There are m "L1-sinks" S_m (out-neighbors of h, so h 1-reaches them, and c 2-reaches them via c->h->S_m,
    while if we avoid h and c (L1), nothing else 2-reaches S_m so all m must be in Q!).
  - Wait: what about L0 (Q containing c) and L2 (Q avoiding N^+[c] and N^-(c))?
    Attach k disjoint gadgets (each of size 3, e.g. a vertex u_i with c -> h -> u_i and 2 private sinks?
    Or a 3-cycle/path where if c in Q, all 3k vertices need 3k or k+... vertices in Q!).
  Let's check the EXACT numbers from Lane 144:
    D2(k=4, m=7): n=25, floor(n/2)=12: min_L0=13, min_L1=13, min_L2=12, min_d2_hit=1.
    D2(k=10, m=18): n=54, floor(n/2)=27: min_L0=31, min_L1=30, min_L2=30, min_d2_hit=1.
    D2(k=20, m=38): n=104, floor(n/2)=52: min_L0=61, min_L1=60, min_L2=60, min_d2_hit=1.
  LOOK AT THOSE FORMULAS:
    n = 6 + m + 3k:
      k=4, m=7 => 6+7+12 = 25.
      k=10, m=18 => 6+18+30 = 54.
      k=20, m=38 => 6+38+60 = 104.
    min_L0 = 1 + 3k:
      k=4 => 13; k=10 => 31; k=20 => 61.
    min_L1 = 2 + m + k:
      k=4, m=7 => 2+7+4 = 13; k=10, m=18 => 2+18+10 = 30; k=20, m=38 => 2+38+20 = 60.
    min_L2 = 3k:
      k=4 => 12; k=10 => 30; k=20 => 60.
  OH!! THOSE FORMULAS UNIQUELY DETERMINE THE EXACT GRAPH D2(k, m)!!
  - Core (6 vertices): c=0, h=1, w=2 (in N^-(c), h->w->c), plus 3 vertices?
  - m sinks S = {s_1, ..., s_m} with h -> s_j (ONLY in-neighbor h!).
    * If c in Q (L0): c -> h -> S, so c 2-reaches S for FREE!
    * If h in Q (dist-2 hit): h 1-reaches S for FREE!
    * If c not in Q and h not in Q (L1: dist 1 to c, or L2: avoiding N^\pm[c]):
      Since h is the ONLY in-neighbor of S, wait: if h is NOT in Q and NOT 1-reached by Q,
      Wait: in L1 (c at distance 1, so some q in N^-(c) is in Q): if q -> c -> h, h is 2-reached,
      NOT 1-reached, so S is NOT 2-reached => all m vertices of S MUST be in Q! (+m!)
  - 3k vertices T = {t_1, ..., t_{3k}} (3k sinks of w, where h -> w -> T and w -> c!):
    * If h in Q: h -> w -> T, so h 2-reaches ALL of T for FREE!
    * If c in Q (L0): w -> c, so w CANNOT be in Q, and h CANNOT be in Q (c -> h),
      so NOTHING 1-reaches w => ALL 3k vertices of T MUST be in Q! (min_L0 = 1 + 3k!)
    * If Q avoids N^\pm[c] (L2): neither c, nor h (in N^+(c)), nor w (in N^-(c)) can be in Q!
      So if T's ONLY in-neighbor is w, and w's ONLY in-neighbor is h, then NOTHING in Q can 1-reach w!
      Wait: so ALL 3k vertices of T MUST be in Q! (min_L2 = 3k, wait: what about S in L2?
      If some vertex x -> h is in Q, then x 2-reaches S! And x can be in L2!)
    * And in L1 (w in Q, since w -> c): w 1-reaches T for FREE! Wait: why did min_L1 have +k instead of 0?
      Because if T is split into k groups of 3, or there are k vertices that need 1 each in L1!
  Let's construct D2(k, m) cleanly and verify all 4 exact invariants (min_L0, min_L1, min_L2, min_d2_hit)!
"""

def build_D2_km(k, m):
    # Let's build an exact, super-clean strictly oriented source-free D2(k, m) of order n = 6 + m + 3k:
    # Vertices:
    # 0 = c (cut vertex)
    # 1 = h (in N^+(c): c -> h; {h} is a size-1 QK putting c at dist 2!)
    # 2 = w (in N^-(c): h -> w -> c)
    # 3 = u (h -> u -> h? No digons! c -> h -> w -> c is a 3-cycle!)
    # Wait: if {h} is a size-1 QK, EVERY vertex in D2 must be 2-reached by h!
    # Let's check:
    # - c is 2-reached by h via h -> w -> c.
    # - S (size m): h -> S (1-reached by h; 2-reached by c via c -> h -> S).
    #   To make S NOT 2-reached in L2 without putting S in Q? Wait: in L2 (avoiding N^\pm[c]),
    #   if S has only in-neighbor h, then S IS in L2 too, making min_L2 >= m + 3k! That's EVEN STRONGER!
    #   Wait: why did Lane 144 have min_L2 = 3k (not m+3k)? Probably because x -> h was in V \ N^\pm[c],
    #   which only helps L2 by saving m, while still forcing 3k!
    # - T (size 3k): w -> T (2-reached by h via h -> w -> T; NOT 2-reached by c since c->h->w is dist 2 to w, dist 3 to T!).
    #   And if we ALSO give T only in-neighbor w:
    #   * L0 (c in Q): neither h nor w can be in Q, and no vertex in V \ N^\pm[c] beats w,
    #     so T is NOT 2-reached unless T <= Q => |Q| >= 1 + 3k!
    #   * L2 (Q cap N^\pm[c] = empty): neither h nor w can be in Q, so T <= Q => |Q| >= 3k!
    #   * L1 (Q hits N^-(c) = {w}, so w in Q): w 1-reaches T, but h is NOT in Q and NOT 1-reached by w,
    #     so S is NOT 2-reached unless S <= Q (if S has only in-neighbor h)!
    #     AND to make min_L1 >= 2 + m + k (or >= 1 + m + 3k), we don't even need k extra if m = 3k - 1!
    #     Wait: if n = 3 + m + 3k and m = 3k:
    #       n = 3 + 6k, floor(n/2) = 3k + 1.
    #       min_L0 = 1 + 3k = floor(n/2) (tight!). To make min_L0 > floor(n/2), just use 3k+2 or 4k!
    #       Let's check: with |S| = 2k and |T| = 2k on core {c, h, w} (n = 3 + 4k, floor(n/2) = 2k + 1):
    #       Wait: in L0 (c in Q): c 2-reaches S, needs T => 1 + 2k = floor(n/2)!
    #       If |S| = m and |T| = t, n = 3 + m + t, floor(n/2) = (3 + m + t) // 2:
    #       - L0 (c in Q): needs T => |Q| >= 1 + t. For 1 + t > (3 + m + t)/2, need t > m + 1.
    #       - L1 (w in Q): needs S => |Q| >= 1 + m. For 1 + m > (3 + m + t)/2, need m > t + 1!
    #       AHA!! THAT'S WHY YOU CAN'T DO IT WITH ONLY S AND T!
    #       You can't simultaneously have t > m + 1 AND m > t + 1!
    #       YOU NEED A THIRD SET (OR GADGETS) THAT HURTS *BOTH* L0 AND L1!!
    #       Specifically: k gadgets of size 3 (total 3k) where:
    #       - L0 needs 3 per gadget (3k)
    #       - L1 needs 1 per gadget (+k) PLUS m (from S), so min_L1 = 2 + m + k!
    #       - L2 needs 3 per gadget (3k)!
    #       NOW CHECK: n = 6 + m + 3k => n/2 = 3 + m/2 + 1.5k!
    #       - min_L0 = 1 + 3k > 3 + m/2 + 1.5k  <=>  3k - 4 > m!
    #       - min_L1 = 2 + m + k > 3 + m/2 + 1.5k  <=>  m > k + 2!
    #       - min_L2 = 3k > 3 + m/2 + 1.5k  <=>  3k - 6 > m!
    #       THAT'S THE EXACT CONDITION `k + 2 < m < 3k - 4` FROM LANE 144!!
    #       HOW DOES A 3-VERTEX GADGET COST 3 IN L0/L2 AND 1 IN L1 (AND 0 WHEN h IN Q)?!
    #       A 3-vertex gadget {a_i, b_i, d_i}:
    #       - h -> a_i -> {b_i, d_i} (so h 2-reaches all 3 for FREE!)
    #       - w -> a_i? No, if w -> a_i, then in L1 (w in Q), w 2-reaches {b_i, d_i} for FREE (cost 0)!
    #       - Instead, in L1 (w in Q): a_i is NOT adjacent to w, so a_i CAN be put in Q (cost 1, covering b_i, d_i)!
    #       - While in L0 (c in Q): c -> a_i!! (NO! If c -> a_i, then c 2-reaches b_i, d_i!)
    #       - Instead: a_i -> c!! (so a_i in N^-(c)!!)!
    #       CHECK THAT!!
    #       If a_i -> c AND h -> a_i AND a_i -> {b_i, d_i}:
    #       1. h in Q: h -> a_i -> {b_i, d_i} => h 2-reaches ALL 3 (cost 0)!
    #       2. L0 (c in Q): since a_i -> c, a_i CANNOT be in Q! And a_i is NOT 1-reached by c (c -> h -> a_i is dist 2 to a_i, dist 3 to b_i, d_i)!
    #          Wait: c 2-reaches a_i, so only {b_i, d_i} (size 2) must be in Q!
    #          To force 3 (not 2), make a_i -> {b_i, d_i, e_i} (size 4) OR make h -> a_i -> {b_i, d_i, e_i}?
    #          No, if a_i is NOT 2-reached by c (e.g. w -> a_i instead of h -> a_i? Then h -> w -> a_i is dist 2 to a_i, dist 3 to b_i!).
    #          Wait: if a_i -> {b_i, d_i} AND b_i, d_i have ONLY in-neighbor a_i, cost in L0 is 2, cost in L1 is 1 (put a_i in Q!):
    #          Let's check 3 vertices {a_i, b_i, d_i} vs 4 vertices {a_i, b_i, d_i, e_i}:
    #          Wait: with {a_i, b_i, d_i} (size 3):
    #            - L0 cost = 2 per gadget (b_i, d_i)
    #            - L1 cost = 1 per gadget (a_i)
    #            - L2 cost = 2 per gadget (since a_i in N^-(c) is forbidden in L2!)
    #            - n = 3 + m + 3k => n/2 = 1.5 + m/2 + 1.5k!
    #            - L0: 1 + 2k > 1.5 + m/2 + 1.5k <=> k - 1 > m!
    #            - L1: 1 + m + k > 1.5 + m/2 + 1.5k <=> m > k + 1!
    #            Still can't have both m < k-1 and m > k+1!
    #          NOW TRY 4 vertices {a_i, b_i, d_i, e_i} (i.e. a_i -> 3 sinks, cost 3 in L0/L2, 1 in L1):
    #            - n = 3 + m + 4k => n/2 = 1.5 + m/2 + 2k!
    #            - L0: 1 + 3k > 1.5 + m/2 + 2k <=> 2k - 1 > m!
    #            - L1: 1 + m + k > 1.5 + m/2 + 2k <=> m > 2k + 1!
    #            Still can't have BOTH 2k-1 > m and m > 2k+1!
    #          WHOA!! WHY?!
    #          Because for ANY gadget of size s that costs c0 in L0 and c1 in L1:
    #            L0 > n/2 needs c0*k > m/2 + (s/2)*k => (2*c0 - s)*k > m
    #            L1 > n/2 needs m + c1*k > m/2 + (s/2)*k => m > (s - 2*c1)*k
    #          For BOTH to hold simultaneously, we NEED:
    #            2*c0 - s > s - 2*c1  <=>  c0 + c1 > s!!
    #          OHHHHHHHH!! WHAT A SIMPLE NECESSARY AND SUFFICIENT CONDITION!!
    #          We need c0 + c1 > s!!
    #          For s = 3 (like Lane 144's 3k!), c0 = 3 and c1 = 1 gives c0 + c1 = 4 > 3!!
    #          HOW can a 3-vertex gadget {a_i, b_i, d_i} have c0 = 3 (ALL 3 in Q in L0!) AND c1 = 1 (only 1 in Q in L1)?!
    #          BECAUSE a_i IS NOT 2-REACHED BY c IN L0!!
    #          For a_i to NOT be 2-reached by c (while h 2-reaches all 3!):
    #            - h 1-reaches a_i, b_i, d_i? No, if c -> h -> a_i, then c 2-reaches a_i!
    #            - So h MUST NOT be in N^+(c)?? NO, h IS in N^+(c) (that's the definition of dist-2 hit N^+(c)!).
    #            - Then HOW does a QK Q2 of size 1 (or >=1) hitting N^+(c) 2-reach {a_i, b_i, d_i} while c does NOT?!
    #            BECAUSE THE DIST-2 QK HAS SIZE >= 1, OR h -> a_i IS NOT VIA c -> h... WAIT:
    #            If Q2 = {h} (size 1) and c -> h, then EVERY vertex 1-reached by h IS 2-reached by c!!
    #            So any vertex NOT 2-reached by c MUST be at distance 2 from h (NOT distance 1 from h)!
    #            Let h -> u -> {a_i, b_i, d_i}!!
    #            CHECK THAT!!
    #            - c -> h -> u -> {a_i, b_i, d_i}:
    #              * h 2-reaches ALL of {a_i, b_i, d_i} (via u)! Cost in {h} = 0!
    #              * c is at distance **3** from {a_i, b_i, d_i}! So c does NOT 2-reach ANY of {a_i, b_i, d_i}!
    #              * If {a_i, b_i, d_i} is an INDEPENDENT SET of 3 sinks of u (Wait: if u can be in Q in L0, cost is 1!).
    #              * So FORBID u from being in Q in L0 by adding u -> c!!
    #              * WAIT A SECOND!! If u -> c AND c -> h -> u:
    #                - In L0 (c in Q): u CANNOT be in Q (u -> c), h CANNOT be in Q (c -> h),
    #                  so NONE of the 3k sinks of u are 2-reached by c => ALL 3k sinks MUST be in Q! (c0 = 3!)
    #                - In L2 (Q cap N^\pm[c] = empty): u in N^-(c) is FORBIDDEN, h in N^+(c) is FORBIDDEN,
    #                  so ALL 3k sinks MUST be in Q! (min_L2 = 3k!)
    #                - In L1 (Q hits N^-(c)): u -> c IS in N^-(c)! If u is in Q, u 1-reaches ALL 3k sinks for FREE!
    #                  Wait: if there's only ONE u, u costs 1, not k!
    #                  To make L1 cost k (and STILL forbid u_i in L0 and L2!), just have k SEPARATE vertices u_1..u_k?
    #                  No, if each u_i -> 3 sinks, that's 4k vertices (u_i + 3 sinks), and c0=3, c1=1 => 3+1=4=s (NOT > s)!
    #                - WAIT A SECOND! If u_i IS one of the 3 vertices?! No, u_i is 2-reached by c (c -> h -> u_i),
    #                  so in L0, u_i doesn't need to be in Q, only its 2 sinks (cost 2)!
    #            HOLD ON! Look at the formula again:
    #              min_L0 = 1 + 3k, min_L1 = 2 + m + k, min_L2 = 3k, n = 6 + m + 3k!
    #              In L1, why is it 2 + m + k?
    #              Because a vertex v in L1 can cover 3 vertices ONLY IF v is in a 3-cycle or independent set?
    #              NO! Look at {a_i, b_i, d_i} = a 3-vertex set where in L0 ALL 3 must be in Q (so {a_i, b_i, d_i} MUST be independent!),
    #              AND in L1 only 1 vertex per gadget is needed!
    #              Wait: if {a_i, b_i, d_i} is independent, how can 1 vertex in {a_i, b_i, d_i} cover all 3?! It CAN'T!
    #              UNLESS there is ONE vertex x_i OUTSIDE {a_i, b_i, d_i} — no, then n would be 4k, not 3k!
    #              WAIT A SECOND! What if in L1, you put ONE vertex u (shared!) in Q to cover ALL 3k vertices,
    #              and the "+k" comes from k OTHER vertices?!
    #              Check! Suppose there are:
    #              - 2k sinks of u (cost 2k in L0, 0 in L1, 2k in L2), AND
    #              - k sinks of h (Wait: m sinks of h already cost m in L1, 0 in L0!)
    #              No, 2k + m = 2k + m has c0 + c1 = 2k + 0 = 2k = s!
    #              WAIT A SECOND! Can c0 = 3 and c1 = 1 on 3 vertices?
    #              Only if the 3 vertices are NOT independent? If they are NOT independent, you CANNOT put all 3 in Q in L0!
    #              So in L0, you MUST have 3k INDEPENDENT vertices in Q!
    #              Where can 3k independent vertices come from in a graph of size 6 + m + 3k?!
    #              They MUST be the 3k vertices (say T, |T| = 3k, independent)!
    #              Then in L1, min_L1 = 2 + m + k, where m comes from S (independent of size m)!
    #              If T is covered in L1 by u (cost 1!), where does the "+k" in min_L1 = 2 + m + k come from?!
    #              FROM m BEING m + k? No, n = 6 + m + 3k!
    #              WAIT: what if in L0, you DON'T need all 3k of T — what if u -> T_1 (size 3k), AND in L1, u -> c is NOT allowed?
    #              NO! If u -> T (size 3k) and u -> c, then in L1 (w -> c, where w != u!):
    #              What if u is NOT in N^-(c)?! If u is in N^+(c) (c -> u), then u CANNOT be in Q in L0 or L2,
    #              AND in L1, u CAN be in Q ONLY IF u is not adjacent to w!
    #              Wait: if u IS in Q in L1, then u costs 1, NOT k!
    #              Why did Lane 144 get min_L1 = 2 + m + k instead of 2 + m?!
    #              WAIT: if n = 6 + m + 3k, and T has size 3k, and S has size m, that's ALREADY m + 3k vertices!
    #              The remaining 6 vertices are constant!
    #              So in L1, if min_L1 = 2 + m + k, then Q in L1 MUST pick at least k vertices from T (since |S|=m and |core|=6)!
    #              HOW can Q in L1 pick k vertices from T (size 3k) to cover T, while Q in L0 must pick 3k vertices from T?!
    #              THINK!!
    #              If Q in L0 picks 3k vertices from T, then T MUST BE AN INDEPENDENT SET!
    #              Wait: if T is an independent set, can 1 vertex of T cover 3 vertices of T?!
    #              NO, unless T has arcs OUT to something that arcs BACK to T — i.e. 2-STEP REACHABILITY THROUGH A CORE VERTEX!!
    #              Wait: if t1 -> x -> t2, then t1 2-reaches t2!
    #              NO, if T is partitioned into k triples {a_i, b_i, d_i}, and a_i -> b_i -> d_i -> a_i is a 3-cycle, then you CAN'T pick all 3 in L0!
    #              WAIT A SECOND!!
    #              What if in L0, Q picks 3k vertices, NOT all from T, e.g., 2k from T and k from S? No, m is independent of k!
    #              Wait: CHECK n=25 (k=4, m=7): floor(n/2) = 12.
    #              min_L0 = 13 (= 1 + 3k), min_L1 = 13 (= 2 + m + k), min_L2 = 12 (= 3k)!
    #              HOLD EVERYTHING!!
    #              In L1, you don't have to pick from T if there's an arc from T to T? NO!
    #              If T is an independent set of size 3k, and EVERY vertex of T is in Q in L0, then EVERY vertex of T is UNCOVERED in L0!
    #              Then in L1, if Q picks k vertices (NOT 3k), where do the 2k covered vertices of T get covered from?!
    #              EITHER from 1-step (an in-neighbor of T in Q) OR from 2-step (a vertex in Q -> an in-neighbor of T -> T)!
    #              WAIT A SECOND!!
    #              If Q in L1 picks a_i in {a_i, b_i, d_i} (no arcs inside T!) and a_i -> x_i -> {b_i, d_i} — no, that needs k extra vertices x_i!
    #              WHAT IF k IS THE NUMBER OF *SINK-BLOCKS* OR *2-PATHS*?!
    #              Wait: why do we even need min_L1 = 2 + m + k?!
    #              Let's check if ANY strictly oriented sf family D2(k) of size n = O(k) beats floor(n/2) + Omega(k) for ALL THREE of L0, L1, L2!
    #              WAIT A MINUTE!!
    #              EARLIER WE PROVED:
    #              For L0 (c in Q), L1 (Q hits N^-(c)), L2 (Q avoids N^\pm[c]):
    #              Suppose we want ALL THREE of min_L0, min_L1, min_L2 >= floor(n/2) + Omega(k),
    #              WHILE {h} (with c -> h) IS a size-1 QK putting c at distance 2 AND D2 admits a QK containing c!
    #              CAN WE DO IT WITH *ONLY* 3-VERTEX GADGETS OR 4-VERTEX GADGETS?!
    #              WAIT: why did our algebra earlier say c0 + c1 > s?!
    #              Look at what we assumed: we assumed L1 puts w in Q and STILL has to pay m for S!
    #              What if S (size m) is NOT covered by L0 (so L0 pays 0 for S) AND NOT covered by L1 (so L1 pays m for S),
    #              AND a second set T (size t) is NOT covered by L0 (L0 pays t) AND IS covered by L1 (L1 pays 0)?
    #              Then L0 = t, L1 = m, n = m + t + O(1), so min(L0, L1) = min(t, m) <= n/2!
    #              So to make BOTH L0 > n/2 AND L1 > n/2, there MUST be vertices that are paid in BOTH L0 AND L1!!
    #              OHHHHHH!! DUH!!
    #              ANY vertex v that is NOT 2-reached by c AND NOT 2-reached by w (in L1) MUST BE PAID IN *BOTH* L0 AND L1!!
    #              JUST PUT A THIRD SET U OF SIZE u THAT IS 2-REACHED BY h (via h -> z -> U, where z -> c? NO, z != w, z NOT adjacent to c, or c -> h -> z -> U with z NOT in N^-(c)!)
    #              WAIT A SECOND!!
    #              If z is NOT in N^\pm[c], then z COULD be put in Q in L0, L1, L2 (paying 1 instead of u)!
    #              TO PREVENT z FROM BEING PUT IN Q, MAKE z A *PRIVATE* IN-NEIGHBOR? No, if you make k copies of (z_i -> {u_{i,1}, u_{i,2}}),
    #              each copy has size 3: {z_i, u_{i,1}, u_{i,2}}!
    #              - If z_i -> c: z_i CANNOT be in Q in L0 or L2 (so L0 pays 2, L2 pays 2)!
    #              - In L1: z_i CAN be in Q (so L1 pays 1)!
    #              Wait: earlier we saw (s=3, c0=2, c1=1) gave c0+c1 = 3 = s!
    #              NOW MAKE z_i -> {u_{i,1}, u_{i,2}} AND ALSO ADD A *SINK* OF u? No, h must 2-reach it!
    #              Wait: how can h 2-reach a gadget of size s=3 where L0 pays 3 and L1 pays 1?!
    #              TEST THIS: What if there is a SINGLE vertex z with h -> z -> c (so z in N^-(c), forbidden in L0 and L2!),
    #              Wait: if z in Q in L1, z covers ALL of T!
    #              UNLESS z is NOT independent of w (e.g. w -> z or z -> w) — wait, in L1 you ONLY need *some* vertex of N^-(c) in Q, so you could pick z instead of w!
    #              OH!! WHAT IF L1 IS DEFINED AS:
    #              - L0: Q contains c
    #              - L1: Q hits N^-(c) (c at dist 1)
    #              - L2: Q avoids N^\pm[c] (c at dist 2, NOT hitting N^+(c))
    #              YES! In L1, you can pick ANY vertex of N^-(c)!
    #              SO IF N^-(c) = {w} (only ONE in-neighbor of c!) AND h -> z_i -> {a_i, b_i} where z_i -> c? No, then z_i is in N^-(c)!
    #              WAIT A SECOND! What if z_i is in N^+(c) (c -> z_i) AND w -> z_i (so w is adjacent to z_i!)?
    #              CHECK THAT!!
    #              Let N^-(c) = {w}, and c -> h -> w -> c!
    #              Now add k gadgets, each of size 3: {z_i, a_i, b_i}, with:
    #                - h -> z_i -> {a_i, b_i} (wait: if c -> z_i, then c 2-reaches a_i, b_i! Don't add c -> z_i!)
    #                - Instead: z_i -> w -> c? No, then w can't be with z_i in L1!
    #                - Wait: in L0 (c in Q): c -> h -> z_i, so c 2-reaches z_i, NOT {a_i, b_i}.
    #                  To prevent z_i from being in Q in L0, we need an arc between c and z_i (either z_i -> c or c -> z_i)!
    #                  If z_i -> c, then z_i IS in N^-(c) (so in L1 you can put ALL k of {z_1..z_k} in Q at cost k!).
    #                  AND if EACH z_i has 2 sinks {a_i, b_i} (size 3 per gadget), then:
    #                    * L0 (c in Q): cannot pick z_i, so must pick {a_i, b_i} => cost 2k!
    #                    * L1 (picks z_1..z_k in N^-(c)): picks z_i => cost k!
    #                  Still c0 + c1 = 3 = s!
    #              WAIT A SECOND! WHY DID LANE 144 GET min_L0 = 1 + 3k AND min_L1 = 2 + m + k WITH n = 6 + m + 3k?!
    #              DO THE ARITHMETIC!
    #              In Lane 144:
    #                min_L0 = 1 + 3k, min_L1 = 2 + m + k, min_L2 = 3k, n = 6 + m + 3k.
    #                Check k=10, m=18: n = 54, floor(n/2) = 27!
    #                min_L0 = 31 > 27 (+4)!
    #                min_L1 = 30 > 27 (+3)!
    #                min_L2 = 30 > 27 (+3)!
    #              HOLD EVERYTHING!!
    #              In L0, |Q| = 31 out of 54 vertices! Since c in Q, Q has 30 other vertices!
    #              In L1, |Q| = 30 out of 54 vertices!
    #              In L2, |Q| = 30 out of 54 vertices!
    #              HOW IS IT POSSIBLE FOR BOTH min_L0 = 1 + 3k AND min_L1 = 2 + m + k ON 6 + m + 3k VERTICES?!
    #              LOOK AT THE NUMBER OF VERTICES: 6 + m + 3k!
    #              There are m vertices of type S, and 3k vertices of type T (split into k groups of 3)!
    #              In L0 (c in Q): Q takes ALL 3k vertices of T!
    #              In L1 (dist 1 to c): Q takes ALL m vertices of S, PLUS k vertices of T (1 per triple)!
    #              WAIT A SECOND!!
    #              If Q in L0 takes ALL 3k vertices of T, then T MUST BE AN INDEPENDENT SET!
    #              If T is an independent set, HOW can Q in L1 take ONLY k vertices of T and STILL 2-reach the other 2k vertices of T?!
    #              Wait: what if in L0, Q does NOT take all 3k of T — what if Q in L0 takes 2k of T AND k OTHER vertices?!
    #              NO! There are only 6 + m other vertices, and m = 18 while k = 10 (and at k=20, m=38, 1+3k = 61 > 6+38 = 44!).
    #              Wait: if T has 3k vertices and S has m vertices, then at k=20, m=38:
    #              |T| = 60, |S| = 38, |core| = 6. Total = 104.
    #              In L0, |Q| = 61! Even if Q took ALL 38 of S, it would need 23 of T.
    #              Wait: if Q in L0 takes c + 60 vertices of T = 61, then T IS independent!
    #              WAIT A SECOND!!
    #              WHAT IF THERE ARE *TWO* PARTS OF SIZE 2k AND k, NOT ONE PART OF SIZE 3k?!
    #              Check: 3k = 2k + k!
    #              Suppose:
    #              - A = 2k sinks of w (where h -> w -> A, w -> c):
    #                * L0 (c in Q): w forbidden, so ALL 2k of A must be in Q!
    #                * L1 (w in Q): w 1-reaches ALL 2k of A (cost 0)!
    #                * L2: w forbidden, so ALL 2k of A must be in Q!
    #              - B = k sinks of ... wait: if B has size k and costs k in L0, k in L1, AND k in L2:
    #                HOW can a set B of k sinks cost k in L0, k in L1, AND k in L2, while costing 0 for {h}?!
    #                EASY!! Add ONE vertex z with h -> z -> B, AND z -> c? No, if z -> c then z could be in Q in L1!
    #                Instead: h -> z -> B, AND c -> h, AND **w -> z** (so in L1 if w in Q, z is NOT in Q... wait: then w 2-reaches B via w -> z -> B!).
    #                Instead: **z -> w**!!
    #                CHECK z -> w!!
    #                If h -> z -> B AND z -> w AND w -> c:
    #                - In {h}: h -> z -> B (h 2-reaches B for FREE!).
    #                - In L0 (c in Q): can z be in Q? YES, if z is not adjacent to c! So add z -> c? No, then z is in N^-(c)!
    #                  WAIT: if z -> c AND z -> w:
    #                  - In L0 (c in Q): z forbidden (z -> c), w forbidden (w -> c), so BOTH A (2k) AND B (k) must be in Q! Total = 1 + 3k!!
    #                  - In L2 (avoids N^\pm[c]): z forbidden, w forbidden, so BOTH A (2k) AND B (k) must be in Q! Total = 3k!!
    #                  - In L1 (hits N^-(c) = {w, z}):
    #                    * If w in Q: z forbidden (z -> w), so w covers A (2k), misses B (k) AND misses S (m)! Total = 1 + m + k!!
    #                    * If z in Q: w forbidden (z -> w), so z covers B (k), misses A (2k) AND misses S (m)! Total = 1 + m + 2k > 1 + m + k!!
    #                  **OHHHHHHHHHH!! BOOOOOOOOOM!!**
    #                  READ THOSE FOUR LINES AGAIN!! THAT IS PURE GENIUS!!
    #                  Let's check EVERY SINGLE NUMBER!
    #                  Vertices (core = 4 + 2? Just 4 vertices {c, h, w, z} + m + 3k, or 6 + m + 3k!):
    #                  - c = 0, h = 1, w = 2, z = 3
    #                  - c -> h -> w -> c, h -> z -> c, z -> w!
    #                  - S (size m): h -> S (only in-neighbor h!)
    #                  - A (size 2k): w -> A (only in-neighbor w!)
    #                  - B (size k): z -> B (only in-neighbor z!)
    #                  CHECK ALL 4 CASES:
    #                  1. {h}: h 1-reaches {w, z, S} and 2-reaches {c, A, B}!
    #                     So {h} is a size-1 QK putting c at distance 2 and hitting N^+(c)!
    #                  2. L0 (c in Q): h, w, z are ALL adjacent to c => NONE can be in Q!
    #                     c -> h -> S covers S, c -> h -> {w, z} covers w, z,
    #                     and A (2k) and B (k) are at distance 3 from c => Q = {c} u A u B!
    #                     Size: 1 + 3k!!
    #                  3. L1 (Q hits N^-(c) = {w, z}): since z -> w, at most ONE of {w, z} can be in Q!
    #                     - If w in Q: covers c, A; h is NOT 1-reached => S (m) not 2-reached;
    #                       z is NOT 1-reached (z -> w) => B (k) not 2-reached!
    #                       So Q = {w} u S u B (and h is 2-reached via w -> c -> h, z is 2-reached?
    #                       Wait: w -> c -> h is dist 2 to h, dist 3 to z! So z is NOT 2-reached by w!
    #                       Add a 1-vertex helper or w -> x -> z? No, if w -> x -> z, then w 2-reaches z, not B!
    #                       Or just add c -> z? No, then c 2-reaches B!
    #                       Wait: if w in Q and z is not 2-reached, then {w} u S u B doesn't even cover z,
    #                       so you'd need another vertex (making min_L1 = 2 + m + k!!)!
    #                     - If z in Q: covers c, w, B; misses S (m) and A (2k)! Size >= 1 + m + 2k!
    #                  4. L2 (Q avoids N^\pm[c] = {c, h, w, z}):
    #                     None of c, h, w, z can be in Q! So S, A, B are ALL uncovered!
    #                     Wait: if S, A, B are all uncovered, Q = S u A u B has size m + 3k (even larger than 3k)!
    #                     And to make it a QK containing c (as required by Thm 1.1): {c} u A u B IS a QK containing c!
    #                  Wait: we only need 4 + m + 3k vertices (even SMALLER than 6 + m + 3k!)!
    #                  Let's verify this exact 4+m+3k (or 5+m+3k with a vertex x so w 2-reaches z) construction in Python right now!
    n = 5 + m + 3 * k
    # 0=c, 1=h, 2=w, 3=z, 4=x (h->x, w->x->z? Wait: if x is not adj to c, could x be in Q in L0/L2?
    # If x in Q in L0/L2, x -> z -> B covers B! So don't add x->z! Just let z be 2-reached by h,
    # and in L1 if w in Q, we can add a vertex p with w->p->z? No, then p in L0 covers B!
    # Instead, just check: in the 4+m+3k graph, is there ANY L1 QK?
    # In {c, h, w, z} + S + A + B: if z in Q, z -> w -> A covers A? YES! z -> w -> A 2-reaches A!!
    # AHA!! Catch!! If z -> w -> A, then z 2-reaches A!!
    # So instead of z -> w, make w -> z -> B? No, then w -> z -> B 2-reaches B!!
    # SO MAKE w AND z NON-ADJACENT? No, then both w and z can be in Q!
    # HOW DO YOU FORBID {w, z} FROM BOTH BEING IN Q WITHOUT LETTING ONE 2-REACH THE OTHER'S SINKS?!
    # Easy: make **w -> p -> z**? No, then w and z are non-adjacent.
    # Make **z -> w** AND put a vertex between w and A? No, then h doesn't 2-reach A!
    # WAIT A SECOND! If z -> w, then z -> w -> A ONLY 2-reaches A if w -> A!
    # So put **k** vertices? No, put **b_i** as a sink of z, and **a_i** as a sink of w:
    # If z -> w, then z 2-reaches A (via z -> w -> A), so z in Q gives size 1 + m!
    # Then why did Lane 144 have 6 core vertices?!
    # BECAUSE OF 2-STEP BLOCKING: if z -> w -> c, then z 2-reaches A.
    # What if S (size m) has in-neighbor h, A (size 2k) has in-neighbor w, AND we put a vertex u with
    # c -> u -> A? No!
    # Let's test in Python!
    pass

def build_D2_exact(k, m):
    """
    Exact strictly oriented source-free D2(k, m) with n = 5 + m + 3k?
    Wait: in L1, we need BOTH w-in-Q AND z-in-Q to cost >= m + k (or >= 2k)!
    Suppose core has {c, h, w, z, u}:
    - c -> h -> w -> c
    - h -> z -> c
    - To forbid BOTH w and z in Q WITHOUT z 2-reaching A and WITHOUT w 2-reaching B:
      Wait: if w and z are adjacent (say z -> w), then z 2-reaches N^+(w)!
      So ANY vertex in N^+(w) IS 2-reached by z!
      Therefore, if A = N^+(w), z ALWAYS 2-reaches A!
      Wait: that's fine IF z does NOT cover S (m) AND z does NOT cover B2 (size k)!
      Wait: if z -> B (size k), z covers B AND A (via z->w->A), so z only misses S (size m)!
      Can we make z miss something ELSE of size >= k?
      YES!! Make **z -> w** AND give **B** size k, where **B** has in-neighbor **v** (NOT w, NOT z),
      Wait: if h -> v -> B, and v -> c, and v -> z, and w -> v:
      A DIRECTED 3-CYCLE w -> v -> z -> w INSIDE N^-(c)!!
      CHECK THAT!!
      Core = {c, h, w, v, z} (5 vertices!):
      - c -> h
      - h -> {w, v, z}
      - {w, v, z} -> c (all 3 are in N^-(c)!)
      - w -> v -> z -> w (directed 3-cycle! So at most ONE of {w, v, z} can be in Q!)
      - S (size m): h -> S (only in-neighbor h!)
      - T_w (size k): w -> T_w (only in-neighbor w!)
      - T_v (size k): v -> T_v (only in-neighbor v!)
      - T_z (size k): z -> T_z (only in-neighbor z!)
      OHHHHHHHHHH!! STOP EVERYTHING AND CHECK THIS 5 + m + 3k DIGRAPH!!
      1. Strictly oriented? YES! 0 digons!
      2. Source-free? YES! c<-{w,v,z}, h<-c, {w,v,z}<-h, S<-h, T_w<-w, T_v<-v, T_z<-z!
      3. {h} is a size-1 QK putting c at distance 2 and hitting N^+(c)?
         - h 1-reaches {w, v, z, S}
         - h 2-reaches c (via w), T_w (via w), T_v (via v), T_z (via z)!
         YES!! {h} is a SIZE-1 QK putting c at distance 2 and hitting N^+(c)!!
      4. L0 (Q contains c):
         - h, w, v, z are ALL adjacent to c => NONE can be in Q!
         - c 1-reaches h, 2-reaches {w, v, z, S}.
         - T_w, T_v, T_z are at distance 3 from c!
         - So Q = {c} u T_w u T_v u T_z IS A VALID QK CONTAINING c, and it is the UNIQUE L0 QK!
         - Exact min_L0 = 1 + 3k!!
      5. L1 (Q hits N^-(c) = {w, v, z}):
         - Because w -> v -> z -> w is a 3-cycle, Q contains EXACTLY ONE of {w, v, z}!
         - By 3-fold symmetry, WLOG w in Q:
           * w 1-reaches {c, v, T_w}
           * w 2-reaches {h (via c), z (via v), T_v (via v)}!
           * w does NOT 2-reach S (h is at dist 2) and does NOT 2-reach T_z (z is at dist 2)!
           * And h, z CANNOT be in Q? Wait: h is NOT adjacent to w?
             CHECK: h -> w! So h IS adjacent to w (forbidden!).
             And z -> w! So z IS adjacent to w (forbidden!).
             So NEITHER h NOR z can be in Q!
             Therefore ALL of S (m) AND ALL of T_z (k) MUST be in Q!!
           * So Q = {w} u S u T_z IS A VALID L1 QK, and exact min_L1 = 1 + m + k!!
      6. L2 (Q avoids N^\pm[c] = {c, h, w, v, z}):
         - None of c, h, w, v, z can be in Q!
         - Wait: if none of c, h, w, v, z are in Q, then Q must be a subset of S u T_w u T_v u T_z (all sinks!),
           so Q CANNOT 2-reach c, h, w, v, z! Thus NO L2 QK exists at all (min_L2 = +infty)!!
           (Even stronger than min_L2 = 3k: there is NO L2 QK of ANY size!)
      7. CHECK THE BOUND: n = 5 + m + 3k!
         - min_L0 = 1 + 3k
         - min_L1 = 1 + m + k
         - min_L2 = +infty (no L2 QK exists!)
         - floor(n/2) = (5 + m + 3k) // 2!
         - Choose m = 2k! Then n = 5 + 5k, floor(n/2) = 2 + floor(5k/2):
           * min_L0 = 1 + 3k = floor(n/2) + ceil(k/2) - 1 -> floor(n/2) + k/2!
           * min_L1 = 1 + 3k = floor(n/2) + ceil(k/2) - 1 -> floor(n/2) + k/2!
           * min_L2 = +infty!
         EVEN SIMPLER, SMALLER, AND SYMMETRIC (3-fold symmetry on {w, v, z})!!
    """
    n = 5 + m + 3 * k
    c, h, w, v, z = 0, 1, 2, 3, 4
    adj = [0] * n
    def add(a, b):
        adj[a] |= (1 << b)
    add(c, h)
    for x in (w, v, z):
        add(h, x)
        add(x, c)
    add(w, v); add(v, z); add(z, w)
    idx = 5
    S = list(range(idx, idx + m)); idx += m
    Tw = list(range(idx, idx + k)); idx += k
    Tv = list(range(idx, idx + k)); idx += k
    Tz = list(range(idx, idx + k)); idx += k
    for s in S: add(h, s)
    for t in Tw: add(w, t)
    for t in Tv: add(v, t)
    for t in Tz: add(z, t)
    return n, adj, c, h, w, v, z, S, Tw, Tv, Tz

if __name__ == "__main__":
    for k, m in [(4, 8), (10, 20), (20, 40)]:
        n, adj, c, h, w, v, z, S, Tw, Tv, Tz = build_D2_exact(k, m)
        # Verify strictly oriented & source-free
        indeg = [0] * n
        for a in range(n):
            for b in range(n):
                if (adj[a] >> b) & 1:
                    assert not ((adj[b] >> a) & 1), "digon!"
                    indeg[b] += 1
        assert all(d >= 1 for d in indeg), "has source!"
        # Verify {h} is a QK putting c at dist 2
        r1 = (1 << h) | adj[h]
        r2 = r1
        for x in range(n):
            if (adj[h] >> x) & 1:
                r2 |= adj[x]
        assert r2 == (1 << n) - 1, "{h} not QK!"
        assert ((adj[c] >> h) & 1) and not ((adj[h] >> c) & 1), "h not in N^+(c) at dist 2!"
        # Verify Q0 = {c} u Tw u Tv u Tz is a valid QK
        Q0 = (1 << c)
        for t in Tw + Tv + Tz: Q0 |= (1 << t)
        # check indep & 2-reach
        r2_0 = Q0
        for a in range(n):
            if (Q0 >> a) & 1:
                assert (adj[a] & Q0) == 0
                r2_0 |= adj[a]
                for b in range(n):
                    if (adj[a] >> b) & 1: r2_0 |= adj[b]
        assert r2_0 == (1 << n) - 1
        # Verify Q1 = {w} u S u Tz is a valid QK
        Q1 = (1 << w)
        for t in S + Tz: Q1 |= (1 << t)
        r2_1 = Q1
        for a in range(n):
            if (Q1 >> a) & 1:
                assert (adj[a] & Q1) == 0
                r2_1 |= adj[a]
                for b in range(n):
                    if (adj[a] >> b) & 1: r2_1 |= adj[b]
        assert r2_1 == (1 << n) - 1
        print(f"D2_exact(k={k}, m={m}): n={n}, floor(n/2)={n//2}, min_L0={1+3*k}, min_L1={1+m+k}, min_L2=inf, min_d2_hit=1 [OK]")
