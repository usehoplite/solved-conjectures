from itertools import product
from explore_v2 import min_U_from_packing

def get_surviving_assigns(S, ls, cs, m2, U_lb, e, delta_min, s1_type, s1_in_set):
    d = len(ls)
    res = []
    for c_sv in (0, 1):
        choices = []
        for i in range(d):
            st = ['free']
            if i not in s1_in_set:
                st.append('hit')
            if c_sv == 1:
                st.append('in')
            choices.append(st)
        for assign in product(*choices):
            W_free = [i for i in range(d) if assign[i] == 'free']
            W_hit = [i for i in range(d) if assign[i] == 'hit']
            W_in = [i for i in range(d) if assign[i] == 'in']
            K_lb = sum(ls[i] for i in W_hit)
            U_s1_B2_lb = 0
            max_M_contrib = 0
            for i in W_in:
                if s1_type == 'leaf' and i in s1_in_set:
                    U_s1_B2_lb += ls[i] - 1
                    max_M_contrib = max(max_M_contrib, cs[i])
                elif s1_type == 'multi' and i in s1_in_set:
                    U_s1_B2_lb += ls[i]
                    max_M_contrib = max(max_M_contrib, cs[i] - 1)
                else:
                    U_s1_B2_lb += ls[i]
                    max_M_contrib = max(max_M_contrib, cs[i])
            U_s1_B2_lb += max_M_contrib
            Delta_free = len(W_free) + (1 - c_sv)
            rhs_pure = 2 * delta_min + 3 + 2 * e + Delta_free + K_lb + U_s1_B2_lb
            if S < rhs_pure:
                continue
            U_max = S - (d + 2 + e)
            if len(W_hit) == 0:
                U_max = min(U_max, S - (delta_min + 4 + 2 * e + len(W_free) + U_s1_B2_lb))
            if U_lb > U_max:
                continue
            res.append((c_sv, W_hit, W_in, W_free, rhs_pure, U_max))
    return res

def inspect(name, d, e, delta_min, Delta=6):
    print(f"=== {name} ===")
    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for v in range(max_val + 1):
            yield from gen_ls(idx + 1, v, cur + [v])
    min_S = 2 * delta_min + 3 + 2 * e
    idx = 0
    for ls in gen_ls(0, Delta, []):
        max_m2 = (d * Delta - sum(ls)) // 2
        for m2 in range(max_m2 + 1):
            S = sum(ls) + m2
            if S < min_S: continue
            def gen_cs(i, cur):
                if i == d:
                    if 2*m2 <= sum(cur) <= d*m2: yield tuple(cur)
                    return
                hi = min(m2, Delta - ls[i])
                if i > 0 and ls[i] == ls[i-1]: hi = min(hi, cur[-1])
                for v in range(hi + 1): yield from gen_cs(i+1, cur+[v])
            for cs in gen_cs(0, []):
                U_lb = min_U_from_packing(ls, cs, m2, e, Delta)
                if U_lb > S - (d + 2 + e): continue
                # Collect assigns for each guaranteed s1
                ok = True
                info = []
                for k in range(d):
                    if ls[k] >= 1:
                        a = get_surviving_assigns(S, ls, cs, m2, U_lb, e, delta_min, 'leaf', {k})
                        if not a:
                            ok = False; break
                        info.append((f"L{k}", len(a), max(x[5] for x in a), any(len(x[1])>0 for x in a), a[:2]))
                if not ok: continue
                if m2 > 0:
                    for i in range(d):
                        for j in range(i+1, d):
                            if cs[i] + cs[j] > m2:
                                a = get_surviving_assigns(S, ls, cs, m2, U_lb, e, delta_min, 'multi', {i, j})
                                if not a:
                                    ok = False; break
                                info.append((f"M{i}{j}", len(a), max(x[5] for x in a), any(len(x[1])>0 for x in a), a[:2]))
                        if not ok: break
                if not ok: continue
                idx += 1
                U_max_global = min(x[2] for x in info)
                print(f"#{idx:2d}: S={S}, ls={ls}, m2={m2}, cs={cs}, l+c={[ls[i]+cs[i] for i in range(d)]}, U in [{U_lb}, {U_max_global}]")
                for tag, cnt, umax, has_hit, sample in info:
                    print(f"      {tag}: {cnt} assigns, umax={umax}, has_hit={has_hit}, sample={sample}")

inspect("Even-n Ori Delta+<=6, d+(v)=4", d=4, e=1, delta_min=4)
inspect("Odd-n Ori SF Delta+<=6, d+(v)=3", d=3, e=0, delta_min=3)
