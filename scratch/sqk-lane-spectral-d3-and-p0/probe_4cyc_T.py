#!/usr/bin/env python3
"""
Check whether a 4-cycle of blockers can lie inside T in a B-covered-irreducible Delta<=3, alpha<=2 digraph,
and inspect exact algebraic properties of the blocker graph B on T!
"""
# Wait: Let's check mathematically first!
# Suppose u0 ->_B u1 ->_B u2 ->_B u3 ->_B u0 is a 4-cycle of blockers (i.e. u_{i+1} in B(u_i)):
# We already proved:
#   u1 -> u0, u2 -> u1, u3 -> u2, u0 -> u3 (strict arcs),
#   u2 in M(u0) (non-edge), u3 in M(u1) (non-edge).
# NOW CHECK B-COVERED-IRREDUCIBILITY AT u0 FOR BLOCKER u1 in B(u0)!
#   Since u1 in B(u0), M(u0) cap N^-(u1) != empty.
#   We know u2 in M(u0) AND u2 -> u1! So u2 covers u1!
#   Wait: if u0 in T, then M(u0) = {u2, a, b} forms a C_3: u2 -> a -> b -> u2.
#   Can u1 in B(u0) be in T?
#   YES! Wait: what about u3 in M(u1)?
#   Since u3 in B(u2) and u0 in B(u3), u0 -> u3 strictly.
#   And u1 in B(u0), so u0 NOT->^2 u1, hence since u0 -> u3, u3 NOT-> u1 (already u3 in M(u1)).
#   What about a in M(u0)? Since u2 -> a and u0 in T, is a in N^+(u1) or M(u1)?
#   Wait: if u2 -> a -> u1, then u2 reaches u1 in 1 step (already does!).
#   There is NO immediate contradiction for a 4-cycle of blockers in T!
# Let's test if we can construct one explicitly or check if H is copositive on ALL 4-cycle-free / general cases.
print("Checking 4-cycle of blockers structure:")
print("  u1->u0, u2->u1, u3->u2, u0->u3; non-edges (u0,u2), (u1,u3).")
print("  Each u_i has u_{i+2} in M(u_i) with u_{i+2} -> u_{i+1}, automatically satisfying B-covered-irreducibility along the 4-cycle!")
