def parse_arcs(n, s):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for tok in s.split():
        u, v = map(int, tok.split("->"))
        out[u].add(v)
        inn[v].add(u)
    return out, inn

def r2_sets(n, out):
    r2 = []
    for u in range(n):
        s = {u} | out[u]
        for w in out[u]:
            s |= out[w]
        r2.append(s)
    return r2

def find_all_min_qks(n, out, inn):
    r2 = r2_sets(n, out)
    all_v = set(range(n))
    for k in range(1, n + 1):
        sols = set()
        def dfs(k_rem, cov, avail, cur):
            if cov == all_v:
                sols.add(frozenset(cur))
                return
            if k_rem == 0:
                return
            uncov = all_v - cov
            best_u = min(uncov, key=lambda u: sum(1 for v in avail if u in r2[v]))
            cands = [v for v in avail if best_u in r2[v]]
            for v in cands:
                navail = avail - ({v} | out[v] | inn[v])
                dfs(k_rem - 1, cov | r2[v], navail, cur + [v])
        dfs(k, set(), all_v, [])
        if sols:
            return k, sorted(sols, key=lambda s: sorted(s))
    return n + 1, []

def check_graph(name, n, arc_str):
    out, inn = parse_arcs(n, arc_str)
    sf = all(len(inn[v]) >= 1 for v in range(n))
    gam, qks = find_all_min_qks(n, out, inn)
    dels = [(u, v) for v in range(n) if len(inn[v]) >= 2 for u in sorted(inn[v])]
    crit_res = []
    for u, v in dels:
        out2 = [set(s) for s in out]
        inn2 = [set(s) for s in inn]
        out2[u].remove(v)
        inn2[v].remove(u)
        g2, q2 = find_all_min_qks(n, out2, inn2)
        crit_res.append(((u, v), g2, sorted(q2[0])))
    non_crit = [x for x in crit_res if x[1] >= gam]
    out1_in2 = [v for v in range(n) if len(out[v]) == 1 and len(inn[v]) >= 2]
    print(f"=== {name} (n={n}, h={n//2}, sf={sf}, gamma={gam}, del={len(dels)}, non_crit={len(non_crit)}, out1_in2={out1_in2}) ===")
    print(f"  Min QKs ({len(qks)}): {[sorted(q) for q in qks[:6]]}")
    for (u, v), g2, q in crit_res:
        Pe = set(q) - {v}
        r2 = r2_sets(n, out)
        cov = set()
        for x in Pe:
            cov |= r2[x]
        Le = sorted(set(range(n)) - cov)
        print(f"  del {u}->{v}: gamma(D-e)={g2}, Q_e={q}, P_e={sorted(Pe)}, L_e={Le}")

if __name__ == "__main__":
    check_graph("G8_single_out1", 8, "0->1 1->2 2->0 2->3 3->0 3->1 0->4 4->5 0->6 6->7")
    check_graph("G13_full_crit_out1", 13,
                "0->2 1->2 2->3 3->4 3->0 3->1 4->0 4->1 0->5 5->6 0->7 7->8 1->9 9->10 1->11 11->12")
    check_graph("T7_tight", 7, "0->1 0->2 1->0 1->2 2->3 2->4 3->5 4->6")
    check_graph("T9_tight_conn", 9, "0->1 0->4 1->6 3->0 3->5 4->2 5->7 7->8 8->0 8->3")
