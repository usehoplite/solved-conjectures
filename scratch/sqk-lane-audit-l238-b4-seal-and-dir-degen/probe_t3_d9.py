from probe_t3_lifts import has_strong_p

def build_H8():
    # T7 on 0..6, vertex 7 with 0->7 and 7->{3,5,6}
    qr = {1, 2, 4}
    adj = [set() for _ in range(8)]
    for i in range(7):
        for d in qr:
            adj[i].add((i + d) % 7)
    adj[0].add(7)
    adj[7].update([3, 5, 6])
    return 8, adj

def main():
    nH, H = build_H8()
    okH, pairH = has_strong_p(nH, H)
    print(f"H8 = T7 + 7: Strong-P={okH}, pair={pairH}")

    # Test D9 with d+(8)=1: 8 -> 7, N-(8) = {1, 2, 4} (no digon!)
    adj = [set(s) for s in H] + [{7}]
    for u in [1, 2, 4]:
        adj[u].add(8)
    ok, pair = has_strong_p(9, adj)
    print(f"D9 (8->7, N-(8)={{1,2,4}}): Strong-P={ok}, pair={pair}")

    # Exhaustively test ALL d+(8)=1 (no digon) with 8->7 and N-(8) <= {0..6}
    ce_dp1_nd = []
    for mask in range(1, 1 << 7):
        a = [set(s) for s in H] + [{7}]
        for u in range(7):
            if (mask >> u) & 1:
                a[u].add(8)
        ok, _ = has_strong_p(9, a)
        if not ok:
            ce_dp1_nd.append([u for u in range(7) if (mask >> u) & 1])
    print(f"H8 + (8->7, no digon): {len(ce_dp1_nd)}/127 FAIL Strong-P! First 3: {ce_dp1_nd[:3]}")

    # Exhaustively test ALL d-(8)=1 (no digon and digon) with u->8 (u in {1,2,4}) and N+(8) <= {0..7}
    ce_dm1_nd = []
    ce_dm1_d = []
    for u0 in [1, 2, 4, 7]:
        for mask in range(1 << 8):
            a = [set(s) for s in H] + [set()]
            a[u0].add(8)
            for w in range(8):
                if (mask >> w) & 1:
                    a[8].add(w)
            ok, _ = has_strong_p(9, a)
            if not ok:
                if u0 in a[8]:
                    ce_dm1_d.append((u0, sorted(a[8])))
                else:
                    ce_dm1_nd.append((u0, sorted(a[8])))
    print(f"H8 + d-(8)=1: no-digon fails={len(ce_dm1_nd)}, digon fails={len(ce_dm1_d)}")
    if ce_dm1_nd: print(f"  First dm1_nodig CE: u0={ce_dm1_nd[0][0]}, N+(8)={ce_dm1_nd[0][1]}")
    if ce_dm1_d: print(f"  First dm1_dig CE:   u0={ce_dm1_d[0][0]}, N+(8)={ce_dm1_d[0][1]}")

if __name__ == "__main__":
    main()
