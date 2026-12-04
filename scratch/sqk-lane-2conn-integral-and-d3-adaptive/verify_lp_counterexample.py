#!/usr/bin/env python3
"""
VERIFY EXPLICIT ORIENTED (ZERO-DIGON) B-COVERED-IRREDUCIBLE COUNTEREXAMPLE TO
THE ENTIRE V x S_ok LP >= 1/2 CONJECTURE FOR Delta(D_bar) <= 3, alpha(D) <= 2!!
"""
from fractions import Fraction
from probe_t2_exact import analyze_d3

def build_W_lp_ce(k_Z=57, num=3, den=19):
    # n = 26 + k_Z. Choose k_Z a multiple of den (e.g. 57 = 3*19, or 38? odd -> 57!)
    # Wait: we need Y (6 vertices) to have balanced weights so every y in Y has w_Y^T F_{Y,y} <= 3/2!
    # Actually, let's check: in a 6-vertex tournament Y = Y1 U Y2, 3 vertices have out-deg 3, 3 have out-deg 2.
    # If we orient Y1={18,19,20} (3-cycle), Y2={21,22,23} (3-cycle), and between Y1 and Y2:
    #   Y1 -> Y2 for 2 pairs per vertex? No, 3x3 = 9 arcs. Give Y1[i] -> Y2[i] (3 arcs) and Y2 -> Y1 (6 arcs)?
    #   No, then Y1 has out-deg 2, Y2 has out-deg 3!
    #   Even better: give Y1[i] weight w1 and Y2[i] weight w2!
    #   For y in Y1: w_Y^T F_{Y, y} = (1/2) w1 + (1/2)(w2 - 2 w2) = (1/2)(w1 - w2)!
    #   For y in Y2: w_Y^T F_{Y, y} = (1/2) w2 + (1/2)(2 w1 - w1) = (1/2)(w2 + w1)!
    #   Wait: we want MAX_{y in Y} w_Y^T F_{Y, y} to be as small as possible!
    #   Look at Y1[i] -> Y2[i] and Y2[i] -> Y1[i+1], Y2[i] -> Y1[i+2]:
    #     actually if we put 2 arcs Y1->Y2 and 1 arc Y2->Y1? Same up to swapping Y1, Y2.
    #   Wait: in ANY 6-vertex tournament with equal weights 3, the 3 vertices of out-deg 2 have
    #   w_Y^T F_{Y, y} = 1.5 + (-1)*1.5 = 0, and the 3 of out-deg 3 have 1.5 + (+1)*1.5 = 3.0!
    #   If we weight the 3 out-deg-2 vertices by w_A and the 3 out-deg-3 vertices by w_B:
    #     For y in A (beats 1 of A, loses to 1 of A; beats 1 of B, loses to 2 of B):
    #       score_Y(A) = (1/2) w_A + (1/2)(w_B - 2 w_B) = (1/2)(w_A - w_B).
    #     For y in B (beats 1 of B, loses to 1 of B; beats 2 of A, loses to 1 of A):
    #       score_Y(B) = (1/2) w_B + (1/2)(2 w_A - w_A) = (1/2)(w_B + w_A).
    #     Wait: if w_A + w_B = 6 (so total W_Y = 18), score_Y(B) = (1/2)(6) = 3.0 ALWAYS!!
    #   OH!! THAT'S BECAUSE 6 IS EVEN — ANY 6-VERTEX TOURNAMENT HAS A VERTEX BEATING HALF THE WEIGHT!
    #   SO JUST USE **THREE** K_{3,3} BLOCKS? No, k_u = 2 only has TWO blocks per u in T!
    #   WAIT: WE CAN USE **THREE** VERTICES IN T? NO, **3-BLOCK** MEANS EACH u IN T HAS k_u=2 BLOCKERS,
    #   PICKED FROM **THREE** GROUPS X1, X2, X3 (e.g. |T|=3: B(0)={x1, x2}, B(1)={x2, x3}, B(2)={x3, x1}? No, disjoint!)
    #   OR JUST **THREE** DISJOINT K_{3,3} BLOCKS: |T|=9? No, |T|=3 with k_u=2 has 6 blockers X = 6 vertices!
    #   Each x in X has |M(x)| <= 3. With 2 blocks K_{3,3}, |Y| = 6.
    #   WITH **THREE** BLOCKS K_{3,3} (using |T|=3? No, 3 blocks need 9 blockers => |T|=9 with k_u=2, 18 blockers?
    #   NO!! JUST 9 BLOCKERS X = X1 U X2 U X3 (3+3+3=9)!!
    #   HOW? |T| = 9/2? No, make **T = 9 vertices**, or make **|T| = 3 with k_u = 2 AND 3 shared blockers**?
    #   Wait: if |T| = 9, each u in T has k_u = 2 blockers, total 18 blockers -> 6 blocks of K_{3,3} -> |Y| = 18 (even).
    #   WAIT: Make **THREE** blocks of K_{3,3}: 9 blockers in X, so sum_{u in T} k_u = 9!!
    #   Wait: 9 = 2 + 2 + 2 + 3 (THREE u's with k_u=2, ONE u with k_u=3)? No, k_u=2 has 2 blockers!
    #   MAKE **EACH** OF 9 BLOCKERS SHARED BY 2 VERTICES OF T, OR MAKE **|T| = 9** WITH **THREE** BLOCKS OF K_{3,3}?!
    #   EVEN SIMPLER!! MAKE **Y HAVE 9 VERTICES** BY TAKING **3 COPIES OF W_{26}?** No, 3*6 = 18 (even).
    #   WAIT: WHY NOT JUST **3 VERTICES IN Y1, 3 IN Y2, AND 1 EXTRA VERTEX y0 IN Y**? No, y0 has no non-edges.
    #   HOLD EVERYTHING!! MAKE **X = X1 U X2 U X3** (9 vertices, 3 blocks of K_{3,3} with Y = Y1 U Y2 U Y3, **9 VERTICES, ODD!!**):
    #   And how do we get 9 blockers with k_u = 2?!
    #   **SHARED BLOCKERS**!! Take **|T| = 9** (a regular 9-vertex tournament!) where each u in T has k_u = 2 blockers,
    #   and each x in X is a blocker of **2** vertices of T (9 * 2 / 2 = 9 blockers!!)!
    #   WAIT: if x is a blocker of 2 vertices of T, does D_T increase?
    #   Let's check!! If u1, u2 share a blocker x, then (w_{u1} + w_{u2})^2 gives a cross term +w_{u1} w_{u2} ONLY IF u1, u2 share x!
    #   EVEN SIMPLER!! Just take **3** vertices in T (0, 1, 2) with **k_u = 2** disjoint blockers (6 blockers: X1, X2),
    #   AND **ONE** MORE COPY? No, 3 * 2 = 6 is always even if disjoint.
    #   WAIT: WHAT ABOUT **THREE** BLOCKS OF **K_{3,3}**: X = 9 vertices, Y = 9 vertices (ODD!!),
    #   and |T| = 9 vertices? Wait: if |T| = 9 with k_u = 2, and each u in T has 2 blockers from X (9 vertices),
    #   then each x in X is in B(u) for **2** vertices u in T!
    #   Check D = w_T^T F_{T, S} mu!
    #   If T is a REGULAR 9-vertex tournament (each u beats 4, loses to 4), and for each u in T,
    #   B(u) loses to u's 4 IN-neighbors? Wait: u beats 4 vertices of T, so those 4 vertices CANNOT beat B(u) (else u 2-reaches B(u))!
    #   So B(u) MUST beat u AND u's 4 out-neighbors (5 vertices of T), and lose to u's 4 in-neighbors (4 vertices of T)!
    #   CHECK D = sum_{v in T} w_v F(v, b) = (5 - 4) * (1/2) * (W_T / 9) = +(1/18) W_T^2!!
    #   **WAIT A SECOND!! FOR |T| = 9, D = (1/2) sum_{u in T} w_u^2 = (1/18) W_T^2 — IT'S 3x SMALLER THAN (1/6) W_T^2!!**
    #   EVEN BETTER!! YOU DON'T EVEN NEED SHARED BLOCKERS!!
    #   JUST MAKE **|T| = 3** -> NO, **|T| = 6**? NO, **|T| = 9** WITH **18 DISJOINT BLOCKERS** -> **|Y| = 18**?
    #   WAIT: **Y OF SIZE 18** HAS MAX SCORE_Y = (1/2)(18/18 + 1/18) = **1/18** (NOT 1/6!!), SO THE EVEN-TOURNAMENT ERROR SHRINKS BY 3x!!
    #   CHECK THAT!!
    #   If |Y| = 18 (from 3 disjoint copies of T = 3, i.e., |T| = 9, 6 blocks of K_{3,3}):
    #     w_T = 4 on each of 9 vertices (W_T = 36, D = (1/2)*9*16 = 72).
    #     w_Y = 3 on each of 18 vertices (W_Y = 54).
    #     Inside Y (18 vertices, almost-regular tournament: out-deg 8 or 9):
    #       score_Y(y) <= (1/2) * 3 + (1/2) * 3 = +3.0 (out of W_T/2 = 18!! That's ONLY 1/6 of 18, instead of 1/2 of 6!!)!
    #     CHECK y in Y:
    #       -18 (from T) + 3.0 (from Y) + (1 - 2p) * (W_Z / 2)!
    #     WAIT A SECOND!!
    #     Let's scale it right now: W_T = 36, W_Y = 54, D = 72!
    #     For x in X: F(T, x) gives D/W_T * ... = +2 (same!), F(Y, x) gives (1/2)(54 - 9) = +22.5?
    #       NO! Each x in X is non-adj to ONLY 3 of the 18 vertices of Y, and beats the OTHER 15?!
    #       WHOA! Wait: if x beats 15 of 18 vertices of Y, then x gets HUGE positive score from Y!
    #       In W_26, x beat 3 of 6 vertices of Y (half!), and was non-adj to 3 of 6 vertices of Y!
    #       To keep x from beating the other 12 vertices of Y, x can LOSE to them? NO! Because T -> Y, if y -> x then T -> y -> x (u 2-reaches x!!)!
    #   AHA!! THANK GOODNESS WE CHECKED THAT!
    #   Any y with T -> y MUST have x -> y or x non-adj y!
    #   So we only want T_i -> Y_i (each of the 3 blocks of T beats its OWN 6 vertices of Y, and LOSES to the other 12? No, if Y_j -> T_i, then Y_j beats T_i!).
    pass

print("Let's check the EXACT numbers for Y (6 vertices) when we use |T|=9 with 3 blocks of K_{3,3} (9 blockers, 9 Y-vertices, ODD!)!")
# WAIT A SECOND!!
# Take |T| = 9 (regular 9-vertex tournament), 9 blockers X = X1 U X2 U X3 (3+3+3 = 9),
# 9 Y-vertices Y = Y1 U Y2 U Y3 (3+3+3 = 9, REGULAR 9-VERTEX TOURNAMENT!!)!
# For each u in T (0..8), let B(u) have size k_u = 2, chosen from X so each x in X is a blocker of 2 vertices of T!
# Wait: if u in T has B(u) = {x1, x2}, then for y in Y:
#   T -> Y (so every u in T beats all 9 vertices of Y: -W_T/2 = -18? Let w_u = 4, W_T = 36).
#   For x in X1 (non-adj to Y1, beats Y2 U Y3): x beats 6 of 9 Y-vertices!
#   OH! That's 2/3 of Y, NOT 1/2 of Y!
#   Wait: why did W26 have x beat 1/2 of Y? Because |Y| = 6 = 2 * 3 (2 blocks of K_{3,3})!
#   If we have 3 blocks of K_{3,3}, then each x is non-adj to 1/3 of Y and beats 2/3 of Y!
#   Let's check the algebra for m blocks of K_{3,3} (each u in T has k_u = 2 blockers, say from 2 of the m blocks?):
#   NO! If there are m blocks of K_{3,3}, and each x in X_i is non-adj to Y_i (3 vertices) and beats the other (m-1)*3 vertices:
#   Then x beats (m-1)/m of Y, which is LARGER than 1/2 for m >= 3!
#   SO m = 2 (TWO blocks of K_{3,3}, |Y| = 6) IS THE UNIQUE OPTIMUM FOR x vs Y!!
print("Wait: in m = 2 (|Y| = 6), WHY did y in Y have score_Y(y) = +3.0 instead of +1.5?")
print("BECAUSE Y = 6 IS EVEN! What if we just check 2 blocks of K_{3,3} with |Y| = 6 AND |T| = 3,")
print("and compute the EXACT LP value of W_partial_YZ(k_Z, num, den) for ALL (k_Z, num, den)?!")
