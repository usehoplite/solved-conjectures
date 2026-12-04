from fractions import Fraction

# 1. Test oriented SF Delta^+ <= 3:
# Recall: delta^+ >= 2 (proved), Delta^+ <= 3, so d^+(v) in {2, 3} for all v.
# For EVERY vertex v:
#   |S_v| >= d^+(v) + 2 + is_V1(v)
# Also by Lane 149 Prop 3:
#   |S_v| <= floor( (1/2) * sum_{w in N^+(v)} (d^+(w) + ell(w)) )
#
# Check what happens to a vertex v of type (d^-(v), d^+(v), ell(v)):
# Notice:
#   sum_v |S_v| <= sum_v (1/2) * sum_{w in N^+(v)} (d^+(w) + ell(w))
#                = sum_w (1/2) * d^-(w) * (d^+(w) + ell(w)).
# Wait: that doesn't directly bound d^-(w) when Delta^- is unbounded!
# HOWEVER, look at the EXACT leaf-only vs non-leaf-only count for Delta^+ <= 3:
# Suppose we have a k-regular-like layered graph where:
#   Layer H (hubs): d^+(h) = 3, ell(h) = L in {0, 1, 2, 3}, d^-(h) = D_h
#   Layer L (leaves, W_1): d^-(u) = 1, d^+(u) = D_l in {2, 3}, ell(u) = 0
# Check if ANY (L, D_l) works for |S_h| >= 5 and |S_u| >= D_l + 2!
print("=== Testing 2-layer (Hubs + Leaves) for oriented SF Delta^+ <= 3 ===")
for L in range(0, 4):
    for D_l in (2, 3):
        # Hubs have L out-leaves and (3 - L) out-hubs.
        # Leaves have D_l out-hubs and 0 out-leaves (ell(u)=0).
        # Max |S_h| <= floor((L * D_l + (3 - L) * (3 + L)) / 2)
        max_Sh = (L * D_l + (3 - L) * (3 + L)) // 2
        # Max |S_u| <= floor((D_l * (3 + L)) / 2)
        max_Su = (D_l * (3 + L)) // 2
        # Handshaking: |L| = L * |H|; in-arcs to H = (3 - L)*|H| + D_l * |L| = (3 - L + D_l*L)*|H|
        # So average d^-(h) = 3 - L + D_l * L!
        avg_din_h = 3 - L + D_l * L
        # WAIT: if avg_din_h >= 4, then hubs are in W_{>=4}, so NO hub can be in S_h (since |N^+(h)| = 3 < 4)!
        # Only leaves (and W_2/W_3 vertices) can be in S_h!
        # If ALL hubs have d^-(h) >= 4, then S_h contains ONLY leaves of the (3-L) out-hubs!
        # So |S_h| = (3 - L) * L!!
        exact_Sh_if_din4 = (3 - L) * L
        print(f"  L={L}, D_l={D_l}: avg_din_h={avg_din_h}, max_Sh_prop3={max_Sh} (need>=5), "
              f"exact_Sh_if_hubs_W>=4={exact_Sh_if_din4} (need>=5), max_Su={max_Su} (need>={D_l+2})")

# WHOA!! LOOK AT THAT:
# When L = 0: max_Sh = 4 < 5!
# When L = 1, D_l = 2: avg_din_h = 4 -> exact_Sh = (3-1)*1 = 2 < 5!
# When L = 1, D_l = 3: avg_din_h = 5 -> exact_Sh = 2 < 5!
# When L = 2, D_l = 2: avg_din_h = 5 -> exact_Sh = (3-2)*2 = 2 < 5!
# When L = 2, D_l = 3: avg_din_h = 7 -> exact_Sh = 2 < 5!
# When L = 3, D_l = 2: avg_din_h = 6 -> exact_Sh = 0 < 5!
# When L = 3, D_l = 3: avg_din_h = 9 -> exact_Sh = 0 < 5!

# WAIT A SECOND!! CHECK THE SAME FOR Delta^+ <= 4, 5, 6!!
print("\n=== Testing 2-layer (Hubs + Leaves) for oriented SF Delta^+ <= Dp (Dp = 3..7) ===")
for Dp in range(3, 8):
    found = []
    for L in range(1, Dp):
        for D_l in range(1, Dp + 1):
            # Hubs have d^+ = Dp: L leaves + (Dp - L) hubs
            # Leaves have d^+ = D_l (all to hubs)
            # If hubs have d^- >= Dp + 1 (or > Dp), S_h = (Dp - L)*L leaves, S_u = D_l * L leaves
            Sh = (Dp - L) * L
            Su = D_l * L
            # Need Sh >= Dp + 2 and Su >= D_l + 2 (Weak 2.1), or Su >= D_l + 3 (if leaf in V_1)
            if Sh >= Dp + 2 and Su >= D_l + 2:
                found.append((L, D_l, Sh - (Dp + 2), Su - (D_l + 2), Su - (D_l + 3)))
    print(f"  Dp={Dp}: feasible (L, D_l, hub_m, leaf_weak_m, leaf_V1_m) = {found}")
