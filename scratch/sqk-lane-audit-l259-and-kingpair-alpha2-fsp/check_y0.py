from audit_l259 import bits, n_plus_closed, n_pp_closed

W9 = [16, 384, 16, 320, 296, 15, 273, 16, 33]
print("=== W_9^noOK ===")
for i, m in enumerate(W9):
    print(f"  {i} -> {bits(m, 9)}")

# In W_11^both: recall W = {0..7}, R = {8,9,10}
# Wait: in Lane 252/255 Bridge-with-Drop:
#   Given Q_W, U = V \ N^++_D[Q_W] subset R, Q_R = QK of D[U].
#   Wait: is B = {q in Q_W : q in N^+_D(Q_R) U N^-_D(Q_R)}?
#   And is M = {w in W : w in N^-_D(Q_R)}?
#   In Bridge-with-Drop: Y^(0) = {w in W : w in N^+_W(B) \ (N^+_W[Q_W \ B] U N^+_D(Q_R) U N^-_D(Q_R))} ??
# Let's test THAT exact formula on W_11^both!
W11 = [240, 512, 304, 0, 165, 139, 0, 262, 1544, 1, 80]
W = list(range(8))
W_mask = sum(1 << v for v in W)
print("\n=== Testing Y^(0) formulas on W_11^both ===")
for idx, (Q, U) in enumerate([((0, 3), [9, 10]), ((1, 4), [10])]):
    out_QR = 0
    in_QR = 0
    for r in U:
        out_QR |= (W11[r] & W_mask)
        for v in W:
            if (W11[v] >> r) & 1:
                in_QR |= (1 << v)
    B = [q for q in Q if ((out_QR >> q) & 1) or ((in_QR >> q) & 1)]
    Q_keep = [q for q in Q if q not in B]
    # Formula 1: N^+_W(B) \ (N^+_W[Q_keep] U N^+_W(Q_R) U N^-_W(Q_R))
    n1_B = 0
    for b in B: n1_B |= (W11[b] & W_mask)
    n1_keep = 0
    for q in Q_keep: n1_keep |= (1 << q) | (W11[q] & W_mask)
    Y_f1 = n1_B & ~(n1_keep | out_QR | in_QR)
    # Formula 2: N^+_W(B) \ (N^+_D[Q_keep U Q_R] U N^-_D(Q_R))
    Y_f2 = n1_B & ~(n_plus_closed(W11, list(Q_keep) + list(U)) | in_QR)
    # Formula 3: N^+_W(B) \ (N^+_W[Q_keep] U N^+_D(Q_R) U N^-_D(Q_R) U N^++_D[Q_keep])
    Y_f3 = n1_B & ~(n_pp_closed(W11, list(Q_keep)) | out_QR | in_QR)
    print(f"  Side {idx} Q={Q}, U={U}, B={B}, Q_keep={Q_keep}:")
    print(f"    N^+_W(B) = {bits(n1_B, 11)}")
    print(f"    Y_f1 = {bits(Y_f1, 11)}, Y_f2 = {bits(Y_f2, 11)}, Y_f3 = {bits(Y_f3, 11)}")
