from fractions import Fraction

# Recall Lane 146 Thm 1.1 {1, 1/2}-discharging for oriented SF digraphs:
# For every v in V: |S_v| >= d^+(v) + 2 + e + 1[v in V1].
# Note: |S_v| = sum_{s in S_v} 1.
# Each s in S_v has N^-(s) subseteq N^+(v), so every w in N^-(s) is in N^+(v).
# In particular:
#   - If s in W1 (d^-(s) = 1, N^-(s) = {w}): s is in S_v iff w in N^+(v) (since oriented => s not in N^+[v]).
#     So s appears in S_v for EXACTLY d^-(w) vertices v!
#   - Wait: let's check the EXACT pair-counting of Lane 146 Thm 1.1!
#     Sum_{v in V} |S_v| >= sum_{v in V} (d^+(v) + 2 + e + 1[v in V1]) = |A| + (2+e)n + |V1|.
#     On the other hand, how many v can have s in S_v?
#     If s in S_v, then N^-(s) subseteq N^+(v), so v is a COMMON IN-NEIGHBOR of N^-(s)!
#     For each s in V, let c(s) = |{v in V : s in S_v}| = |cap_{w in N^-(s)} N^-(w)| (excluding s itself?
#     Actually v not in N^-[s] automatically if oriented when d^-(s)=1, and in general v != s and v not in N^-(s) if s not in N^+(v)).
#     Even better: c(s) <= min_{w in N^-(s)} d^-(w)!
#     Wait: if d^-(s) = 1 (s in W1, N^-(s) = {w}): c(s) = d^-(w) (if oriented, no digons!).
#     If d^-(s) >= 2: c(s) <= min_{w in N^-(s)} d^-(w) <= Delta^-, AND wait:
#     In Lane 146 Thm 1.1, how did {1, 1/2}-discharging work?!
#     Each arc w -> s sends charge:
#       - If s in W1 (d^-(s)=1): w sends 1 to s? No, each v gives charge to N^+(v) or S_v!
#     Let's reconstruct the exact 10-line {1, 1/2}-discharging from Lane 146:
#       Sum_v (|S_v| - d^+(v) - 2 - e - 1[v in V1]) >= 0.
#       Equivalently, initial charge ch0(v) = d^-(v) - 2 - e - 1[v in V1] ???
#       Wait: sum_v d^+(v) = sum_v d^-(v), and for each s in S_v:
#         - if s in W1 (N^-(s) = {w}): we charge 1 to w (so w pays 1 for each v -> w, total d^-(w) for each s in N^+(w) cap W1!)
#         - wait: let mu(w) = |N^+(w) cap W1| = ell(w) (number of leaves of w), and a2(w) = |N^+(w) cap W2|?
#       Let's check on C5_2_hub_4leaves_prev (n=25 odd, e=0, Delta^-=6):
#         5 hubs: d^- = 6, d^+ = 6, ell(h) = 4, non-leaf out-deg = 2, h in V0!
#         20 leaves: d^- = 1, d^+ = 1, ell(l) = 0, l in V1!
#         Check sum_v (|S_v| - d^+(v) - 2 - 1[v in V1]) on C5_2_hub_4leaves_prev:
#           - Hub h: d^+ = 6, N^+(h) = 2 hubs + 4 leaves.
#             Leaves of the 2 out-hubs: 2 * 4 = 8 leaves in S_h! So |S_h| = 8 = 6 + 2 + 0 => margin 0!
#           - Leaf l: d^+ = 1 (N^+(l) = {prev_hub}), prev_hub has 4 leaves => |S_l| = 4 = 1 + 2 + 1 => margin 0!
#       WHOA! On C5_2_hub_4leaves_prev, EVERY SINGLE VERTEX HAS |S_v| = d^+(v) + 2 + 1[v in V1] (EXACT ZERO)!!
#       AND look at sum_v |S_v| = 5*8 + 20*4 = 120.
#       Count each s in W1 (20 leaves): its parent hub h has d^-(h) = 6, so each leaf appears in 6 sets S_v => 20 * 6 = 120!!
#       Now check the {1, 1/2}-discharging on C5_2_hub_4leaves_prev:
#         For each s in V:
#           - if s in W1: s appears in S_v for d^-(parent(s)) vertices v (at most Delta^- = 6).
#           - if s in W2 (d^-(s)=2): s appears in S_v for at most Delta^- = 6 vertices v,
#             AND we split s's contribution (1/2 each) to its 2 in-neighbors? No, s sends 1/2 to each w in N^-(s)!
#         Wait: let's check the exact formula for each vertex v:
#           Start with ch(v) = c(v) - d^-(v) - 2 - e - 1[v in V1], where c(v) = |{u : v in S_u}|!
#           Wait: sum_v ch(v) = sum_v (|S_v| - d^+(v) - 2 - e - 1[v in V1]) >= 0!
#           Check ch(v) on C5_2_hub_4leaves_prev:
#             - Hub h: c(h) = 0 (since d^-(h)=6, no vertex beats all 6 in-neighbors of h!), d^-(h)=6, V0 => ch(h) = 0 - 6 - 2 = -8!
#             - Leaf l: c(l) = 6 (parent has d^-=6), d^-(l)=1, V1 => ch(l) = 6 - 1 - 2 - 1 = +2!
#             - Each leaf sends +2 to its parent hub! Hub has 4 leaves => receives 4 * 2 = +8 => final charge -8 + 8 = 0!!
#         BINGO!! THAT'S THE EXACT 10-LINE {1, 1/2}-DISCHARGING OF LANE 146!!

# Let's check ALL states (d^-, c, is_v1) for Delta^- = 6, e = 0!
# Initial charge of v: ch0(v) = c(v) - d^-(v) - 2 - e - 1[v in V1].
# Discharging rule:
#   - Every s in W1 (d^-(s)=1, parent w): c(s) = d^-(w) <= Delta^-.
#     - If s in V1: ch0(s) = d^-(w) - 4 - e. Sends max(0, d^-(w) - 4 - e) to w!
#       At Delta^- = 6, e = 0: if d^-(w) = 6, leaf sends +2 to w; if d^-(w) = 5, leaf sends +1; if d^-(w) <= 4, sends 0.
#     - If s in V0: ch0(s) = d^-(w) - 3 - e!
#       WAIT: by Lane 149's repaired lemma, if s in W1 cap V0, then d^+(s) >= 2!
#       Wait: at Delta^- = 6, e = 0, if s in W1 cap V0, ch0(s) = d^-(w) - 3 <= 3 (sends up to +3 to w!).
#       Wait: why couldn't s in W1 cap V0 break Delta^- <= 5 in Lane 146?
#       Because if s in W1 cap V0 has d^+(s) >= 2, then s sends charge 1 to EACH of its out-neighbors? No:
#       Wait: how did Lane 146 handle s in W1 cap V0 (which has ch0 = d^-(w) - 3, = +2 when d^-(w)=5, e=0)?!
#       Let's check! If w has d^-(w) = 5 and mu leaves in W1:
#         Each leaf in V0 has d^+(s) >= 2, so in the initial charge, we had sum_v d^+(v) = sum_v d^-(v) —
#         instead of replacing d^+(v) by d^-(v), KEEP d^+(v) on v!!
#         ch0(v) = c(v) - d^+(v) - 2 - e - 1[v in V1]!!
#         CHECK THAT!!
#         Sum_v ch0(v) = sum_v (|S_v| - d^+(v) - 2 - e - 1[v in V1]) >= 0!!
#         NOW CHECK ch0(s) FOR s in W1:
#           - If s in W1 cap V1: d^+(s) >= 1 => ch0(s) <= d^-(w) - 1 - 2 - e - 1 = d^-(w) - 4 - e!
#           - If s in W1 cap V0: d^+(s) >= 2 (by Lane 149 repaired lemma!) => ch0(s) <= d^-(w) - 2 - 2 - e - 0 = d^-(w) - 4 - e!!
#         OH!! MY!! GOD!! BOTH V1 AND V0 GIVE THE EXACT SAME BOUND d^-(w) - 4 - e!!
#         AND WHAT ABOUT w (with d^-(w) >= 2)?!
#           w has d^+(w) >= mu(w) (its leaves in W1) + a2(w) (its out-neighbors in W2)!
#           So ch0(w) = c(w) - d^+(w) - 2 - e - 1[w in V1].
#           - If w in W2 (d^-(w)=2): c(w) <= Delta^- = 6 (actually <= min d^- of its 2 in-neighbors).
#             If w in W2 cap V1: d^+(w) >= 1 => ch0(w) <= 6 - 4 - e = 2 - e, split 1/2 to each of its 2 in-neighbors!
#             If w in W2 cap V0: d^+(w) >= 2 => ch0(w) <= 6 - 4 - e = 2 - e, split 1/2 to each of its 2 in-neighbors!
#           - If d^-(w) >= 3: c(w) <= Delta^- = 6, wait: does w with d^-(w) >= 3 send charge?
#             No, for d^-(w) >= 3, w RECEIVES at most (d^-(w) - 4 - e) from each leaf in W1,
#             and at most (Delta^- - 4 - e)/2 from each out-neighbor in W2!

Delta = 6
e = 0
print(f"=== Exact Final Charge Table for Odd Oriented SF Delta^- <= {Delta} (e={e}) ===")
# For a vertex w with d^- = din >= 3, mu leaves in W1, a2 out-neighbors in W2,
# d^+(w) >= mu + a2 (and d^+(w) >= 1), c(w) <= Delta if din >= 3 (Wait: can c(w) > 0 if din >= 3?
# If c(w) > 0, then there is v with N^-(w) subseteq N^+(v), so d^+(v) >= din, and each u in N^-(w) has v -> u;
# actually c(w) <= Delta - ... wait: for ANY w with din >= 3, ch0(w) = c(w) - d^+(w) - 2 - e - 1[w in V1].
# Wait: in Lane 146, how did they bound c(w) for d^-(w) >= 3?!
# For EVERY vertex s, s sends (1/d^-(s)) of its c(s)?? No:
# In Lane 146: each s with c(s) > 0 has N^-(s) subseteq N^+(v) for c(s) vertices v;
# if d^-(s) >= 3, then s's positive charge c(s) - d^+(s) - 2 - e - 1[s in V1] is <= Delta - 4 - e = 2,
# split among its d^-(s) >= 3 in-neighbors: at most 2/3 each!!
# Wait: on C5_2_hub_4leaves_prev, c(hub) = 0, d^+(hub) = 6, mu = 4, a2 = 0:
#   ch0(hub) = 0 - 6 - 2 = -8, receives 4 * 2 = +8 => final = 0!
# What if c(hub) > 0? Wait: if hub has d^-(w) = 6 and mu = 6 (all 6 out-neighbors are leaves):
#   ch_final(w) = c(w) - d^+(w) - 2 + 2*mu <= c(w) + mu - 2!
#   WHOA! If mu = 6 and d^+(w) = 6, then ch_final(w) = c(w) - 6 - 2 + 12 = c(w) + 4 > 0!!
#   WAIT A SECOND! Why wasn't mu = 5 or 6 possible in Lane 146 for Delta^- <= 5?!
#   Check Delta^- = 5, e = 0:
#     Leaf s sends d^-(w) - 4 = 5 - 4 = +1 to w!
#     So w's net gain per leaf is (+1 from leaf) - (1 from d^+(w)) = 0!!
#     AT Delta^- = 5, EVERY LEAF HAS NET GAIN 0!!
#     AT Delta^- = 6, EVERY LEAF HAS NET GAIN (+2 from leaf) - (1 from d^+(w)) = +1!!
print("At Delta^- = 5 (e=0): leaf sends 5-4 = +1, costs -1 in d^+(w) => NET 0 per leaf!")
print("At Delta^- = 6 (e=0): leaf sends 6-4 = +2, costs -1 in d^+(w) => NET +1 per leaf!")
