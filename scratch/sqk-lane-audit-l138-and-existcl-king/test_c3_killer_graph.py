import itertools

def make_paley(p):
    qr = set((i * i) % p for i in range(1, p))
    adj = [0] * p
    for i in range(p):
        for j in range(p):
            if i != j and (j - i) % p in qr:
                adj[i] |= (1 << j)
    return adj

def has_source(adj, mask, n):
    for u in range(n):
        if (mask >> u) & 1:
            # u is source in mask if u beats all other vertices in mask
            if (adj[u] & mask) == (mask ^ (1 << u)):
                return True
    return False

p = 7
adjG = make_paley(p)
allG = (1 << p) - 1

# Valid 3-subsets S of P_7: complement allG ^ S has NO source
valid = []
for comb in itertools.combinations(range(p), 3):
    m = sum(1 << x for x in comb)
    if not has_source(adjG, allG ^ m, p):
        valid.append(m)

print(f"P_7: {len(valid)} valid 3-subsets")

# Check for each valid S0, which ordered triples (S1, S2, S3) of valid 3-subsets
# forming a 3-cycle S1 -> S2 -> S3 -> S1 kill ALL g in G \ S0!
# Condition for S_i (with predecessor S_{i-1} in 3-cycle) to kill g in G_v = G \ S0:
# 1. g in S_i
# 2. (adjG[g] & G_v) subseteq S_i
# 3. g in S_{i-1}  (so g does not beat S_{i-1}, the unique in-neighbor of S_i in the 3-cycle)
def kills_all(S0, S1, S2, S3):
    Gv = allG ^ S0
    cyc = [S1, S2, S3]
    for g in range(p):
        if not ((Gv >> g) & 1):
            continue
        req = (1 << g) | (adjG[g] & Gv)
        killed = False
        for i in range(3):
            Si = cyc[i]
            Sprev = cyc[(i - 1) % 3]
            if (req & Si) == req and ((Sprev >> g) & 1):
                killed = True
                break
        if not killed:
            return False
    return True

# For each S0, find all killing 3-cycles (S1, S2, S3)
kill_triples = {S0: [] for S0 in valid}
for S0 in valid:
    # Pre-filter candidates for S_i: must contain at least one g in Gv
    for S1 in valid:
        for S2 in valid:
            for S3 in valid:
                if kills_all(S0, S1, S2, S3):
                    kill_triples[S0].append((S1, S2, S3))

counts = [len(kill_triples[S0]) for S0 in valid]
print(f"Killing 3-cycles per S0: min={min(counts)}, max={max(counts)}")

# Check if a SINGLE 3-cycle (T1, T2, T3) can simultaneously kill ALL 3 members of another 3-cycle (U1, U2, U3)!
# Wait: in C_L[C_3], layer B_{i-1} = (T1, T2, T3) must simultaneously kill ALL 3 vertices of layer B_i = (U1, U2, U3)!
# Let's check which triples (T1, T2, T3) kill AT LEAST 3 distinct valid S0's, and build the directed graph on triples!
triple_kills = {}
for S0 in valid:
    for tr in kill_triples[S0]:
        triple_kills.setdefault(tr, set()).add(S0)

print(f"Total distinct killing triples: {len(triple_kills)}")
max_k = max(len(v) for v in triple_kills.values())
print(f"Max number of S0 killed by a single 3-cycle triple: {max_k}")
for k in range(1, max_k + 1):
    cnt = sum(1 for v in triple_kills.values() if len(v) == k)
    if cnt:
        print(f"  triples killing exactly {k} S0's: {cnt}")

# Now check if a 3-cycle B_2 = (T1, T2, T3) can kill (U1, U2, U3):
# i.e., U1, U2, U3 in triple_kills[(T1, T2, T3)]!
# Wait: what if we allow B_2 to have size > 3 (e.g. a general tournament on m vertices)?!
# First check if ANY triple (T1,T2,T3) has a triple (U1,U2,U3) subset of triple_kills[(T1,T2,T3)]!
can_chain = 0
for tr, ks in triple_kills.items():
    # check if any 3-tuple from ks is itself a key in triple_kills
    for u1 in ks:
        for u2 in ks:
            for u3 in ks:
                if (u1, u2, u3) in triple_kills:
                    can_chain += 1
print(f"Number of chainable triple->triple edges in C_L[C_3]: {can_chain}")
