from fractions import Fraction

def analyze(adj):
    n = len(adj)
    print(f"n = {n}")
    for i, m in enumerate(adj):
        outs = [j for j in range(n) if (m >> j) & 1]
        ins = [j for j in range(n) if (adj[j] >> i) & 1]
        print(f"v={i}: d-={len(ins)} {ins} | d+={len(outs)} {outs}")

    digons = []
    for i in range(n):
        for j in range(i + 1, n):
            if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                digons.append((i, j))
    print("digons:", digons)

    indep = []
    qks = []
    full = (1 << n) - 1
    for mask in range(1, 1 << n):
        ok = True
        for i in range(n):
            if (mask >> i) & 1:
                if adj[i] & mask:
                    ok = False
                    break
        if not ok:
            continue
        indep.append(mask)
        cov1 = mask
        for i in range(n):
            if (mask >> i) & 1:
                cov1 |= adj[i]
        cov2 = cov1
        for i in range(n):
            if (cov1 >> i) & 1:
                cov2 |= adj[i]
        if cov2 == full:
            qks.append((mask, cov1))

    alpha = max(bin(m).count("1") for m in indep)
    print(f"alpha = {alpha}, num out-QKs = {len(qks)}")
    for m, c1 in qks:
        vs = [i for i in range(n) if (m >> i) & 1]
        c1s = [i for i in range(n) if (c1 >> i) & 1]
        print(f"  QK {vs} -> 1-cov {c1s} (|Q|={len(vs)}, |N+[Q]|={len(c1s)})")

if __name__ == "__main__":
    adj = [0, 0, 336, 197, 105, 270, 417, 53, 152]
    analyze(adj)
