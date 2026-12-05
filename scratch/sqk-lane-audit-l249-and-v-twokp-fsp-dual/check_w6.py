from itertools import product
from probe_structure import is_okp_mask, is_two_kp

W = [14, 20, 24, 18, 1]
req_pairs = []
for a in range(5):
    for b in range(a + 1, 5):
        tmask = 31 ^ (1 << a) ^ (1 << b)
        if is_okp_mask(5, W, tmask):
            if (W[a] >> b) & 1:
                req_pairs.append((a, b))
            else:
                req_pairs.append((b, a))
print("W[6] out-degrees:", [bin(x).count("1") for x in W])
print("req_pairs (complements of OKP triples in W[6]):", req_pairs)

m = len(req_pairs)
non_twokp = 0
total_checked = 0
for mask in range(1 << m):
    st = [[0] * 5, [0] * 5]
    ok = True
    for i, (a, b) in enumerate(req_pairs):
        who = (mask >> i) & 1
        if st[who][a] == 2 or st[who][b] == 1:
            ok = False
            break
        st[who][a] = 1
        st[who][b] = 2
    if not ok:
        continue
    free = [(who, x) for who in range(2) for x in range(5) if st[who][x] == 0]
    print(f"  Blocking mask {mask}: st[5]={st[0]}, st[6]={st[1]}, free={free}")
    for vals in product(range(4), repeat=len(free)):
        adj7 = list(W) + [0, 0]
        for who in range(2):
            vtx = 5 + who
            for x in range(5):
                if st[who][x] == 1:
                    adj7[vtx] |= (1 << x)
                elif st[who][x] == 2:
                    adj7[x] |= (1 << vtx)
        for (who, x), val in zip(free, vals):
            vtx = 5 + who
            if val & 1:
                adj7[vtx] |= (1 << x)
            if val & 2:
                adj7[x] |= (1 << vtx)
        total_checked += 1
        tkp, part = is_two_kp(7, adj7)
        if not tkp:
            non_twokp += 1
            print("  FOUND non-Two-KP!", adj7)
print(f"Total W[6] completions checked: {total_checked}, non_Two-KP: {non_twokp}")
