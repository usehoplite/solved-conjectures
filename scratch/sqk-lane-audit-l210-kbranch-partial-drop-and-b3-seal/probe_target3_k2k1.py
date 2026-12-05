r"""
Probe for auditing Lane 210 Theorem 3.B and closing Target 3 (mixed (W, A_1^(2)) corner case of |V\K(D)| <= 3).
"""
import random
from fractions import Fraction

def is_source_free(n, adj):
    for v in range(n):
        if not any(v in adj[u] for u in range(n)):
            return False
    return True

def alpha_le_2(n, adj):
    for i in range(n):
        for j in range(i+1, n):
            if j in adj[i] or i in adj[j]:
                continue
            for k in range(j+1, n):
                if k not in adj[i] and i not in adj[k] and k not in adj[j] and j not in adj[k]:
                    return False
    return True

def reach2(n, adj, s):
    r = {s} | set(adj[s])
    for u in list(adj[s]):
        r |= set(adj[u])
    return r

def get_kings_and_U(n, adj):
    K = []
    B = []
    U = {}
    all_v = set(range(n))
    for v in range(n):
        r = reach2(n, adj, v)
        if len(r) == n:
            K.append(v)
        else:
            B.append(v)
            U[v] = all_v - r
    return K, B, U

def is_k2_plus_k1(B, adj):
    if len(B) != 3:
        return None
    for i in range(3):
        b0 = B[i]
        others = [B[j] for j in range(3) if j != i]
        b1, b2 = others
        def sim(u, v): return (v in adj[u]) or (u in adj[v])
        if (not sim(b0, b1)) and (not sim(b0, b2)) and sim(b1, b2):
            return (b0, b1, b2)
    return None

def random_k2k1_digraph(n, rng, digon_prob=0.15):
    for _ in range(2000):
        adj = [set() for _ in range(n)]
        z1 = 3
        if rng.random() < 0.5:
            adj[1].add(2)
            if rng.random() < digon_prob: adj[2].add(1)
        else:
            adj[2].add(1)
            if rng.random() < digon_prob: adj[1].add(2)
        if rng.random() < 0.7: adj[z1].add(0)
        if rng.random() < 0.7 or 0 not in adj[z1]: adj[z1].add(1)
        r = rng.random()
        if r < 0.6: adj[z1].add(2)
        elif r < 0.85: adj[2].add(z1)
        for x in range(4, n):
            role = rng.choice(['A1_2', 'A1_0', 'W', 'N1'])
            if role in ('A1_2', 'A1_0'):
                adj[x].add(z1)
                if rng.random() < 0.6: adj[x].add(0)
                if rng.random() < 0.6 or 0 not in adj[x]: adj[x].add(1)
                if role == 'A1_2':
                    adj[2].add(x)
                    if rng.random() < 0.1: adj[x].add(2)
                else:
                    if rng.random() < 0.6: adj[x].add(2)
            elif role == 'W':
                adj[z1].add(x)
                for b in (0, 1, 2):
                    if rng.random() < 0.5: adj[x].add(b)
                    else: adj[b].add(x)
            else:
                for b in (0, 1, 2):
                    if rng.random() < 0.5: adj[x].add(b)
                    else: adj[b].add(x)
        for i in range(4, n):
            for j in range(i+1, n):
                r = rng.random()
                if r < 0.45: adj[i].add(j)
                elif r < 0.90: adj[j].add(i)
                if r < digon_prob * 0.3:
                    adj[i].add(j); adj[j].add(i)
        if not is_source_free(n, adj): continue
        if not alpha_le_2(n, adj): continue
        K, B, U = get_kings_and_U(n, adj)
        shape = is_k2_plus_k1(B, adj)
        if shape is not None and set(B) == {0, 1, 2} and shape[0] == 0 and z1 in U[0] and z1 in U[1]:
            return n, adj, K, B, U, z1
    return None

def audit_z2_duality():
    rng = random.Random(123)
    found = 0
    u0_u2_empty = 0
    z2_nonadj_2 = 0
    z2_eq_1 = 0
    z2_eq_z1 = 0
    z2_in_K_covers_2 = 0
    for _ in range(300):
        res = random_k2k1_digraph(rng.randint(7, 10), rng)
        if res is None: continue
        n, adj, K, B, U, z1 = res
        found += 1
        Kset = set(K)
        A1_2 = [x for x in K if z1 in adj[x] and x not in adj[z1] and x in adj[2]]
        u02 = U[0] & U[2]
        if not u02:
            u0_u2_empty += 1
        else:
            has_good = False
            for z2 in u02:
                if z2 == 1:
                    z2_eq_1 += 1; has_good = True
                elif z2 == z1:
                    z2_eq_z1 += 1
                elif z2 in Kset and 2 in adj[z2]:
                    z2_in_K_covers_2 += 1; has_good = True
            if not has_good and A1_2:
                z2_nonadj_2 += 1
                if z2_nonadj_2 <= 2:
                    print(f"  [EDGE CASE!] z2 in U(0)&U(2) has z2 not-> 2! n={n}, z1={z1}, U[0]={U[0]}, U[1]={U[1]}, U[2]={U[2]}, A1_2={A1_2}")
                    for z2 in u02:
                        print(f"    z2={z2}, adj[z2]={sorted(adj[z2])}, 2 in adj[z2]={2 in adj[z2]}, z2 in adj[2]={z2 in adj[2]}")
    print(f"Sampled {found} K2+K1 digraphs: U(0)&U(2)=empty: {u0_u2_empty}, z2=1: {z2_eq_1}, z2=z1: {z2_eq_z1}, z2 in K & z2->2: {z2_in_K_covers_2}, ALL z2 in U(0)&U(2) fail z2->2 & !=1 (with A1_2!=empty): {z2_nonadj_2}")

if __name__ == "__main__":
    audit_z2_duality()
