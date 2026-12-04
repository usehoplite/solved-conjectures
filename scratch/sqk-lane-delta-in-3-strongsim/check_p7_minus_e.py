P7 = {i: {(i+1)%7, (i+2)%7, (i+4)%7} for i in range(7)}

def is_acyc(adj, S):
    rem = set(S)
    while rem:
        srcs = [u for u in rem if not any(u in adj[v] for v in rem)]
        if not srcs:
            return False
        for u in srcs:
            rem.remove(u)
    return True

def is_2acyc(adj, n):
    for mask in range(1 << (n-1)):
        A1 = {0} | {i for i in range(1, n) if (mask >> (i-1)) & 1}
        A2 = set(range(n)) - A1
        if is_acyc(adj, A1) and is_acyc(adj, A2):
            return (A1, A2)
    return None

print("P7 2-acyclic?", is_2acyc(P7, 7))
P7m = {i: set(P7[i]) for i in range(7)}
P7m[0].remove(1)
print("P7 - (0->1) 2-acyclic?", is_2acyc(P7m, 7))

# Also check P7 minus 2 arcs!
for u in range(7):
    for v in list(P7m[u]):
        P7m2 = {i: set(P7m[i]) for i in range(7)}
        P7m2[u].remove(v)
        if is_2acyc(P7m2, 7) is None:
            print(f"P7 - (0->1) - ({u}->{v}) STILL non-2-acyclic!")

arcs = [(0,2),(0,3),(0,5),(2,3),(2,6),(2,7),(3,4),(3,6),(4,0),(4,2),(4,7),(5,2),(5,3),(5,4),(6,0),(6,4),(6,5),(7,0),(7,5),(7,6)]
verts = [0,2,3,4,5,6,7]
idx = {v: i for i, v in enumerate(verts)}
adj = {i: set() for i in range(7)}
for u, v in arcs:
    adj[idx[u]].add(idx[v])
print("C - 1 (20 arcs) 2-acyclic?", is_2acyc(adj, 7))
