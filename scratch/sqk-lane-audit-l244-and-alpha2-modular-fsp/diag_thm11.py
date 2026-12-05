import random

def check_digraph(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    if any(len(radj[u]) == 0 for u in range(n)):
        return None

    def get_SU(v):
        Av = {v} | adj[v]
        Sv = {s for s in range(n) if s not in Av and radj[s].issubset(Av)}
        Uv = set()
        for s in Sv:
            Uv |= (adj[s] - Av)
        return Av, Sv, Uv

    def peel(Vset):
        R = set(Vset)
        J, NJ, I = set(), set(), set()
        while True:
            srcs = [u for u in R if not (radj[u] & R)]
            if not srcs:
                break
            non_iso = [u for u in srcs if (adj[u] & R)]
            if non_iso:
                u = non_iso[0]
                J.add(u)
                out = adj[u] & R
                NJ |= out
                R -= ({u} | out)
            else:
                u = srcs[0]
                I.add(u)
                R.remove(u)
        return J, NJ, I, R

    def is_indep(S):
        for u in S:
            if adj[u] & S:
                return False
        return True

    def reaches_in_2(Q, target_set):
        r1 = set(Q)
        for u in Q:
            r1 |= adj[u]
        r2 = set(r1)
        for u in r1:
            r2 |= adj[u]
        return target_set.issubset(r2)

    for v in range(n):
        if len(adj[v]) == 0:
            continue
        Av, Sv, Uv = get_SU(v)
        for s1 in Sv:
            if len(adj[s1]) == 0:
                continue
            As1, Ss1, Us1 = get_SU(s1)
            Sboth = Sv & Ss1
            Sonly = Sv - {s1} - Sboth
            Uonly = set()
            for s in Sonly:
                Uonly |= (adj[s] - Av - As1)
            B2pp = Av | As1 | Sonly | Uonly
            Hpp = set(range(n)) - B2pp
            J, NJ, I, R = peel(Hpp)
            S1p = Ss1 - Av
            if not S1p.issubset(Hpp):
                return ("FAIL_S1p_not_in_Hpp", v, s1, S1p - Hpp)
            for s in S1p:
                if radj[s] & Hpp:
                    return ("FAIL_S1p_not_source_of_Hpp", v, s1, s, radj[s] & Hpp)
            for s in S1p:
                if not (adj[s] & Hpp).issubset(Us1 & Hpp):
                    return ("FAIL_out_S1p", v, s1, s)
            if len(I) < len(S1p) - len(Us1 & Hpp):
                return ("FAIL_I_bound", v, s1, len(I), len(S1p), len(Us1 & Hpp))
            Qpart = J | {s1} | Sonly
            if not is_indep(Qpart):
                return ("FAIL_Qpart_indep", v, s1)
            for u in Qpart:
                if (adj[u] & R) or (radj[u] & R):
                    return ("FAIL_Qpart_R_arc", v, s1, u)
            if not reaches_in_2(Qpart, I):
                return ("FAIL_I_not_2reached", v, s1, I)
            Urem = (Uv - adj[s1]) - Uonly
            if not Urem.issubset(Us1 & Uv):
                return ("FAIL_Urem_not_in_Us1", v, s1, Urem - (Us1 & Uv))
            if not (Qpart & radj[v]):
                if not is_indep(Qpart | {v}):
                    return ("FAIL_Q1_indep", v, s1)
                if not reaches_in_2(Qpart | {v}, set(range(n)) - R):
                    return ("FAIL_Q1_2reach", v, s1)
    return "OK"

random.seed(42)
tested = 0
fails = []
for trial in range(1000):
    n = random.randint(5, 16)
    p = random.uniform(0.1, 0.5)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                adj[u].add(v)
    res = check_digraph(n, adj)
    if res is None:
        continue
    tested += 1
    if res != "OK":
        fails.append((trial, n, res))
        if len(fails) <= 5:
            print("FAIL:", res)
print(f"Tested {tested} SF digraphs, fails: {len(fails)}")
