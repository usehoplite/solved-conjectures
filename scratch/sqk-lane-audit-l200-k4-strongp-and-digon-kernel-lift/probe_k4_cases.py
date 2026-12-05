import itertools

def get_qks(n, adj):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        indep = True
        n1 = mask
        for u in range(n):
            if mask & (1 << u):
                if adj[u] & mask:
                    indep = False
                    break
                n1 |= adj[u]
        if not indep:
            continue
        n2 = n1
        for u in range(n):
            if n1 & (1 << u):
                n2 |= adj[u]
        if n2 == full:
            qks.append((mask, n1))
    return qks

def mask_to_list(n, m):
    return [u for u in range(n) if m & (1 << u)]

def inspect_witness(name, n, adj, kmask):
    qks = get_qks(n, adj)
    full = (1 << n) - 1
    print(f"=== {name} ===")
    print("All QKs:")
    for m, c in qks:
        print(f"  Q={mask_to_list(n, m)}  Q&K={mask_to_list(n, m & kmask)}  uncov={mask_to_list(n, full ^ c)}")
    print("All SP pairs:")
    for i in range(len(qks)):
        m1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            m2, c2 = qks[j]
            if (m1 & m2) == 0 and (c1 | c2) == full:
                print(f"  ({mask_to_list(n, m1)}, {mask_to_list(n, m2)})  K-parts=({mask_to_list(n, m1&kmask)}, {mask_to_list(n, m2&kmask)})")

w8 = [16, 32, 64, 128, 41, 202, 28, 8]
inspect_witness("n=8 general", 8, w8, 0b1111)

w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
inspect_witness("n=12 oriented", 12, w12, 0b1111)
