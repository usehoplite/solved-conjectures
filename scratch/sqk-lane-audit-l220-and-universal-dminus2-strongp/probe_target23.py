import random
from fractions import Fraction

# Part A: Check if a min-|R_0| QK in Delta^- <= 2 SF can EVER have an odd cycle in R_0,
# and inspect a Delta^- <= 2 SF graph where NO Q_0 has a kernel in D - Q_0.
def nplus_closed(out, S):
    r = S
    t = S
    while t:
        lb = t & -t
        u = lb.bit_length() - 1
        t ^= lb
        r |= out[u]
    return r

def all_qks(n, out, inn):
    full = (1 << n) - 1
    res = []
    def dfs(i, cur, forb):
        if i == n:
            n1 = nplus_closed(out, cur)
            if nplus_closed(out, n1) == full:
                res.append(cur)
            return
        dfs(i + 1, cur, forb)
        if not (forb & (1 << i)):
            dfs(i + 1, cur | (1 << i), forb | out[i] | inn[i])
    dfs(0, 0, 0)
    return res

def has_odd_cycle_d1(n, inn, M):
    # For Delta^- <= 1 induced subdigraph M, follow unique in-edge
    state = [0] * n
    depth = [0] * n
    for v in range(n):
        if not (M & (1 << v)) or state[v] != 0:
            continue
        path = []
        cur = v
        while cur != -1 and state[cur] == 0:
            state[cur] = 1
            depth[cur] = len(path)
            path.append(cur)
            in_m = inn[cur] & M
            cur = (in_m & -in_m).bit_length() - 1 if in_m else -1
        if cur != -1 and state[cur] == 1:
            cyc_len = len(path) - depth[cur]
            if cyc_len % 2 == 1:
                return True
        for x in path:
            state[x] = 2
    return False

def has_kernel(n, out, inn, M):
    verts = [v for v in range(n) if M & (1 << v)]
    m = len(verts)
    def dfs(i, cur, forb):
        if i == m:
            return (nplus_closed(out, cur) & M) == M
        v = verts[i]
        if not (forb & (1 << v)):
            if dfs(i + 1, cur | (1 << v), forb | out[v] | inn[v]):
                return True
        return dfs(i + 1, cur, forb)
    return dfs(0, 0, 0)

rng = random.Random(20261205)
every_minR_ocf_fails = 0
no_h_kernel_ex = None
for n in range(7, 11):
    for t in range(300):
        out = [0] * n
        inn = [0] * n
        for v in range(n):
            din = 2 if (t % 2 == 0) else rng.choice([1, 2])
            cand = [u for u in range(n) if u != v]
            rng.shuffle(cand)
            for u in cand[:din]:
                out[u] |= (1 << v)
                inn[v] |= (1 << u)
        qks = all_qks(n, out, inn)
        full = (1 << n) - 1
        minR = min((full & ~nplus_closed(out, q)).bit_count() for q in qks)
        for q in qks:
            R0 = full & ~nplus_closed(out, q)
            if R0.bit_count() == minR and has_odd_cycle_d1(n, inn, R0):
                every_minR_ocf_fails += 1
                break
        if no_h_kernel_ex is None:
            if not any(has_kernel(n, out, inn, full & ~q) for q in qks):
                no_h_kernel_ex = (n, out, inn, qks)

print("every_minR_ocf_fails (out of 1200):", every_minR_ocf_fails)
if no_h_kernel_ex:
    n, out, inn, qks = no_h_kernel_ex
    print(f"Found NO_H_KERNEL example n={n}, #QKs={len(qks)}")
    for v in range(n):
        ins = [u for u in range(n) if inn[v] & (1 << u)]
        print(f"  v={v}: in={ins}")
    # Check Strong-P pairs in this graph
    full = (1 << n) - 1
    sp = []
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (nplus_closed(out, qks[i]) | nplus_closed(out, qks[j])) == full:
                sp.append((qks[i], qks[j]))
    print(f"  Strong-P pairs: {len(sp)}, sample={sp[0]}")
    q0, q1 = sp[0]
    r0 = full & ~nplus_closed(out, q0)
    r1 = full & ~nplus_closed(out, q1)
    print(f"  q0={bin(q0)}, r0={bin(r0)}, r0_odd={has_odd_cycle_d1(n, inn, r0)}")
    print(f"  q1={bin(q1)}, r1={bin(r1)}, r1_odd={has_odd_cycle_d1(n, inn, r1)}")

# Part B: Can we construct a Delta^- <= 2 SF digraph where a min-|R_0| QK DOES have an odd cycle in R_0?
# Try: C3 = (0->1->2->0), Q0 = {3, 4}, N+(Q0) = {5, 6, 7}, with 5->0, 6->1, 7->2, and 0->3, 1->3, 2->4.
# Make 3, 4 have in-neighbors from C3, and 5,6,7 from Q0.
n = 8
out = [0]*n; inn = [0]*n
arcs = [(0,1),(1,2),(2,0), (5,0),(6,1),(7,2), (0,3),(1,3),(2,4),(5,4), (3,5),(3,6),(4,7)]
for u, v in arcs:
    out[u] |= 1<<v; inn[v] |= 1<<u
qks = all_qks(n, out, inn)
full = (1<<n)-1
minR = min((full & ~nplus_closed(out, q)).bit_count() for q in qks)
print(f"Constructed 8v C3-in-R0 test: minR={minR}, Q0={{3,4}} is QK? {(1<<3)|(1<<4) in qks}, R0={{0,1,2}} size={(full & ~nplus_closed(out, (1<<3)|(1<<4))).bit_count()}")
for q in qks:
    r = full & ~nplus_closed(out, q)
    if r.bit_count() == minR:
        print(f"  minR QK: {[v for v in range(n) if q&(1<<v)]}, R0={[v for v in range(n) if r&(1<<v)]}, odd={has_odd_cycle_d1(n, inn, r)}")

# Part C: Quick test on |B|=4 with C4 proxy cycle (0=>1=>2=>3=>0, so 1->0, 2->1, 3->2, 0->3)
# Generate 50 random alpha(D)<=2 SF digraphs with B={0,1,2,3} a C4 proxy cycle and |K|=1..4
c4_graphs = 0
both_qk = 0
one_qk = 0
neither_qk = 0
for trial in range(500):
    k_sz = rng.randint(1, 4)
    n = 4 + k_sz
    out = [0]*n; inn = [0]*n
    # C4 on 0,1,2,3: 1->0, 2->1, 3->2, 0->3
    for u, v in [(1,0),(2,1),(3,2),(0,3)]:
        out[u] |= 1<<v; inn[v] |= 1<<u
    # K on 4..n-1: random tournament + occasional digons
    for i in range(4, n):
        for j in range(i+1, n):
            r = rng.randint(0, 2)
            if r == 0: out[i]|=1<<j; inn[j]|=1<<i
            elif r == 1: out[j]|=1<<i; inn[i]|=1<<j
            else:
                out[i]|=1<<j; inn[j]|=1<<i
                out[j]|=1<<i; inn[i]|=1<<j
    # Between K and B: respect proxy C4 (N+(b_i) cap N-(b_{i+1}) = empty)
    # For each k in K, choose arcs to/from B
    for k in range(4, n):
        for b in range(4):
            r = rng.randint(0, 3)
            if r == 1: out[k]|=1<<b; inn[b]|=1<<k
            elif r == 2: out[b]|=1<<k; inn[k]|=1<<b
            elif r == 3:
                out[k]|=1<<b; inn[b]|=1<<k
                out[b]|=1<<k; inn[k]|=1<<b
    # Check SF, alpha<=2, exact K={4..n-1}, and proxy C4 0=>1=>2=>3=>0
    if any(inn[v] == 0 for v in range(n)): continue
    # check alpha<=2
    alpha_ok = True
    for a in range(n):
        for b in range(a+1, n):
            if (out[a]&(1<<b)) or (out[b]&(1<<a)): continue
            for c in range(b+1, n):
                if not ((out[a]&(1<<c)) or (out[c]&(1<<a)) or (out[b]&(1<<c)) or (out[c]&(1<<b))):
                    alpha_ok = False; break
            if not alpha_ok: break
        if not alpha_ok: break
    if not alpha_ok: continue
    full = (1<<n)-1
    kings = [v for v in range(n) if nplus_closed(out, nplus_closed(out, 1<<v)) == full]
    if kings != list(range(4, n)): continue
    # check proxy C4: for (b, z) in [(0,1),(1,2),(2,3),(3,0)]: z->b, not b->z, N+(b)&N-(z)==0
    p_ok = True
    for b, z in [(0,1),(1,2),(2,3),(3,0)]:
        if not (out[z]&(1<<b)) or (out[b]&(1<<z)) or (out[b]&inn[z]):
            p_ok = False; break
    if not p_ok: continue
    c4_graphs += 1
    q02 = (nplus_closed(out, nplus_closed(out, (1<<0)|(1<<2))) == full)
    q13 = (nplus_closed(out, nplus_closed(out, (1<<1)|(1<<3))) == full)
    if q02 and q13: both_qk += 1
    elif q02 or q13: one_qk += 1
    else: neither_qk += 1

print(f"|B|=4 C4 proxy-cycle sample: found={c4_graphs}, both_qk={both_qk}, one_qk={one_qk}, neither_qk={neither_qk}")
