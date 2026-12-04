from fractions import Fraction

# Exact Lane 146 out-arc discharging:
# Initial charge: c(v) = mu(v) - d^-(v) - 2 - e - is_V1(v)
# where mu(v) = min_{w in N^-(v)} d^-(w) <= Delta^-.
# Note: Sum_v c(v) >= Sum_v (|S_v| - d^+(v) - 2 - e - is_V1(v)) >= 0.
#
# Check exact Lane 146 rules for Delta^- <= 5 + e:
# - v in W_1 (d^- = 1): sends +1 along EACH out-arc v -> b.
#   Wait: if v in V_1: d^+(v) >= 1, c(v) <= (5+e) - 1 - 2 - e - 1 = 1 -> c'(v) <= 1 - 1 = 0!
#   If v in V_0: d^+(v) >= 2 (repaired lemma!), c(v) <= (5+e) - 1 - 2 - e = 2 -> c'(v) <= 2 - 2 = 0!
# - v in W_2 cap V_0 (d^- = 2, is_V1 = 0): d^+(v) >= 2 (repaired lemma!),
#   c(v) <= (5+e) - 2 - 2 - e = 1 -> sends +1/2 along EACH out-arc v -> b -> c'(v) <= 1 - 2*(1/2) = 0!
# - v in W_2 cap V_1: c(v) <= (5+e) - 2 - 2 - e - 1 = 0 (sends 0!).
# - v in W_{>=3}: c(v) <= (5+e) - 3 - 2 - e = 0 (sends 0!).
#
# Now check RECEIVERS b with a_1 in-arcs from W_1 and a_2 in-arcs from W_2 cap V_0 (a_1 + a_2 <= d^-(b)):
# - If a_1 >= 1: mu(b) = 1! So c(b) <= 1 - d^-(b) - 2 - e = -1 - d^-(b) - e.
#   Received: a_1 * 1 + a_2 * (1/2) <= d^-(b).
#   So c'(b) <= -1 - d^-(b) - e + d^-(b) = -1 - e <= -1 < 0!!
# - If a_1 == 0 and a_2 >= 1: mu(b) <= 2! So c(b) <= 2 - d^-(b) - 2 - e = -d^-(b) - e.
#   Received: a_2 * (1/2) <= d^-(b) / 2.
#   So c'(b) <= -d^-(b)/2 - e < 0!!
#
# OH!! THAT 10-LINE PROOF IS SO INSANELY CLEAN!!
# NOW TEST DELTA^- <= 6, e = 0 (ODD ORDER)!!

print("=== ODD ORIENTED SF Delta^- <= 6 (e = 0) OUT-ARC DISCHARGING ===")
# Initial charge: c(v) = mu(v) - d^-(v) - 2 - is_V1(v)  (with mu(v) <= 6).
# Look at every vertex with c(v) > 0:
# 1. v in W_1 cap V_1 (d^-=1, d^+>=1): c(v) = mu(v) - 4 <= 2 (positive if mu in {5, 6})
# 2. v in W_1 cap V_0 (d^-=1, d^+>=2): c(v) = mu(v) - 3 <= 3 (positive if mu in {4, 5, 6})
# 3. v in W_2 cap V_1 (d^-=2, d^+>=1): c(v) = mu(v) - 5 <= 1 (positive if mu == 6)
# 4. v in W_2 cap V_0 (d^-=2, d^+>=2): c(v) = mu(v) - 4 <= 2 (positive if mu in {5, 6})
# 5. v in W_3 cap V_0 (d^-=3, d^+>=1): c(v) = mu(v) - 5 <= 1 (positive if mu == 6)
# 6. v in W_3 cap V_1 or W_{>=4}: c(v) <= 0!
#
# NOW TRY SENDING:
#   - W_1 cap V_1: sends +2 along each out-arc? Wait: if a_1 >= 2, receiver b has mu(b)=1,
#     c(b) = -1 - d^-(b) - is_V1(b), receives 2*a_1 -> -1 - d^-(b) + 2*a_1 can be POSITIVE if 2*a_1 > d^-(b) + 1!
#   - Look at C5_2_hub_4leaves_prev:
#     Every hub h has d^-(h) = 6, a_1 = 4 (4 leaves pointing to h), 2 hub in-neighbors!
#     And c_exact(h) = 0 (NOT mu(h) = 1!).
#     So c_exact(h) - d^-(h) - 2 = -8, and 4 leaves each have +2 -> -8 + 8 = 0!
#     In fact, for ANY vertex b with a_1 >= 2 leaves pointing to b:
#       - If two leaves pointing to b have DIFFERENT parents: c_exact(b) = 0!
#       - If ALL a_1 leaves pointing to b have the SAME parent p: c_exact(b) <= 1!
#         (AND by Clean-Source Sibling-Leaf Lemma, if a_1 >= 2 leaves have the same parent p AND d^+(u)=1,
#          then p NOT in R_0(u)!)
#
# Check with c_exact(b) vs mu(b):
# Even with c_exact(h) = 0, if b has a_1 = 5 leaves (d^-(b) = 6) each sending +2,
# then c_exact(b) - 6 - 2 + 5*2 = -8 + 10 = +2 > 0!
# WAIT A SECOND!
# Why CAN'T a hub h with d^-(h) = 6 have 5 leaves pointing to it AND still satisfy V_0/V_1?!
# Let's check! On C5_2_hub_4leaves_prev, each hub has 4 leaves pointing OUT and 4 leaves pointing IN!
# If a hub h has 5 leaves pointing IN, then each of those 5 leaves has parent p_i (with d^-(p_i) = 6)
# and each leaf has d^+(u) = 1, N^+(u) = {h}, so |S_u| = ell(h) (number of leaves of h)!
# Wait: u in V_1 requires |S_u| >= d^+(u) + 3 = 4!
# So h MUST have ell(h) >= 4 leaves pointing OUT of h!
# AND h has d^+(h) >= ell(h) + (non-leaf out-neighbors)!
#
# WAIT A SECOND!! CHECK THE EXACT SUM FOR C5_2_hub_4leaves_prev:
# If every hub had 5 leaves pointing in (and 5 leaves pointing out, and 1 hub out-neighbor):
#   Hub h: d^-(h) = 6 (5 leaves + 1 hub), d^+(h) = 6 (5 leaves + 1 hub).
#   Then |S_h| = ell(next_hub) = 5 < d^+(h) + 2 = 8!! FAILS!!
#   OH!! MY!! GOD!!
#   IN ANY GRAPH, A HUB WITH 5 LEAVES POINTING IN ONLY HAS 1 NON-LEAF IN-NEIGHBOR!
#   AND A HUB WITH 5 LEAVES POINTING OUT ONLY HAS 1 NON-LEAF OUT-NEIGHBOR (if d^+ = 6)!
#   WHAT IF d^+(h) = 7 (5 leaves + 2 hubs)?
#   Then |S_h| = 5 + 5 = 10 >= 7 + 2 = 9!! PASSES V0/V1 WITH SLACK +1!!
#   WAIT A SECOND!! CHECK THAT GRAPH!!
#   5 hubs in C5^2 (2 hub-in, 2 hub-out), wait: if 5 leaves point IN to h AND 2 hubs point IN to h,
#   then d^-(h) = 5 + 2 = 7 > 6!!
#   What if 5 leaves point IN to h AND 1 hub points IN to h (d^-(h) = 6),
#   while 5 leaves point OUT of h AND 1 hub points OUT of h (d^+(h) = 6)?
#   Then |S_h| = 5 < 8!
#   What if 5 leaves point IN to h, 1 hub points IN (d^-(h) = 6), and 5 leaves point OUT + 2 hubs point OUT (d^+(h) = 7)?
#   IMPOSSIBLE on average! Sum d^-(hubs) = Sum d^+(hubs) (Wait: sum of hub->hub arcs has avg hub-in = avg hub-out)!
#   CHECK THAT IDENTITY!!
#   Let H = non-leaves, L = leaves (W_1)!
#   Number of arcs H -> L is |L| (since every leaf has d^- = 1, assuming leaves come from H).
#   Number of arcs L -> H is >= |L| (since every leaf has d^+ >= 1).
#   Therefore:
#     Sum_{h in H} (d^+(h) - d^-(h)) = (|H->L| - |L->H|) <= 0!!
#   SO ON AVERAGE OVER HUBS, d^+(h) <= d^-(h) <= 6!!
#   WHOA!! STOP EVERYTHING!!
#   Let's check if ANY hub-leaf graph with Delta^- <= 6 can have a_1 >= 5!
#   If h has d^-(h) = 6 and a_1(h) = 5 (5 in-leaves), then h has ONLY 1 non-leaf in-neighbor!
#   So average non-leaf in-degree = average non-leaf out-degree = 1!
#   Wait: if h has 1 non-leaf out-neighbor h', then |S_h| = ell(h') = 5, while d^+(h) = 5 + 1 = 6,
#   so |S_h| - d^+(h) - 2 = 5 - 6 - 2 = -3 < 0!!

print("Checking hub-leaf balance for k_hub_deg in {1,2,3}, L leaves per hub, Delta^- <= 6:")
for k_h in range(1, 6):
    L = 6 - k_h  # max leaves pointing into each hub so d^-(h) = k_h + L = 6
    # Suppose every hub has d^+(h) = k_h + L = 6, |S_h| = k_h * L
    # Suppose every leaf has d^+(u) = 1, |S_u| = L
    hub_margin = k_h * L - (k_h + L) - 2
    leaf_margin = L - 1 - 3  # leaf in V_1
    print(f"  k_h={k_h}, L={L} (d^-=6): hub |S_h|-d^+-2 = {hub_margin}, leaf |S_u|-d^+-3 = {leaf_margin}")
