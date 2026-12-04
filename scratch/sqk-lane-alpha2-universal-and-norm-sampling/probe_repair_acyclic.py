import random
from probe_universal_a2_and_a3 import get_B, get_non_adj, all_qks_alpha2, gen_alpha2

def check_repair_graph(n, adj, w):
    # Build the directed graph of transitions among independent sets I of size 1 or 2!
    B = get_B(n, adj)
    M, _ = get_non_adj(n, adj)
    # For any invalid I (B(I) != 0), look at ALL 1-QKs z of D[B(I)].
    # Print the first cycle we find!
    def get_K(I):
        return B[I[0]] if len(I) == 1 else (B[I[0]] & B[I[1]])
    def get_1qks_of_K(K):
        kv = [x for x in range(n) if (K >> x) & 1]
        B_K = {}
        for x in kv:
            r = (1 << x) | (adj[x] & K)
            m = adj[x] & K
            while m:
                y = (m & -m).bit_length() - 1
                r |= (adj[y] & K)
                m &= m - 1
            B_K[x] = K ^ r
        # check 2-QK first
        for i in range(len(kv)):
            for j in range(i + 1, len(kv)):
                x, y = kv[i], kv[j]
                if ((M[x] >> y) & 1) and (B_K[x] & B_K[y]) == 0:
                    return None, (x, y)
        return [x for x in kv if B_K[x] == 0], None

    # Find any invalid I that can cycle under z -> (z, u)
    for u in range(n):
        m = M[u] & ~((1 << (u + 1)) - 1)
        while m:
            v = (m & -m).bit_length() - 1
            I = (u, v)
            K = get_K(I)
            if K != 0:
                zs, q2 = get_1qks_of_K(K)
                if zs is not None:
                    # check if for every z in zs, some u2 in M(z) has I in B(z, u2) or cycles back
                    for z in zs:
                        mz = M[z]
                        while mz:
                            u2 = (mz & -mz).bit_length() - 1
                            K2 = B[z] & B[u2]
                            if K2 != 0:
                                zs2, q2_2 = get_1qks_of_K(K2)
                                if zs2 is not None and (u in zs2 or v in zs2):
                                    return (I, z, (z, u2), zs2)
                            mz &= mz - 1
            m &= m - 1
    return None

random.seed(101)
found = 0
for n in [5, 6, 7]:
    for _ in range(300):
        adj = gen_alpha2(n, random.uniform(0.15, 0.45), 0.0)
        res = check_repair_graph(n, adj, [1]*n)
        if res is not None:
            I, z, I2, zs2 = res
            print(f"Found 2-cycle at n={n}: I={I} -> z={z} -> I2={I2} -> zs2={zs2}")
            found += 1
            if found >= 3: break
    if found >= 3: break
