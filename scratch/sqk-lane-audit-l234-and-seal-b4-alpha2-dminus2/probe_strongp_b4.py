import random
from probe_seal_t2 import build_adversarial_remaining, all_qks, n_plus_closed, n_plus2_closed, has_alpha_le_2

def has_strong_p(n, adj, qks=None):
    if qks is None:
        qks = all_qks(n, adj)
    V = set(range(n))
    covs = [n_plus_closed(adj, Q) for Q in qks]
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]) and (covs[i] | covs[j]) == V:
                return (qks[i], qks[j])
    return None

def build_l234_hostile_9v():
    adj = {i: set() for i in range(9)}
    adj[0].add(1); adj[1].add(2); adj[2].add(3); adj[3].add(0)
    adj[4] |= {1, 2, 3, 5}
    adj[5] |= {0, 1}
    adj[6] |= {7, 4, 0, 2}
    adj[7] |= {8, 4, 0, 2}
    adj[8] |= {6, 4, 0, 2}
    adj[1] |= {6, 7, 8}
    adj[3] |= {6, 7, 8}
    V = set(range(9))
    print("9v hostile alpha<=2:", has_alpha_le_2(9, adj))
    kings = {u for u in range(9) if n_plus2_closed(adj, {u}) == V}
    print("9v hostile kings:", kings)
    print("I0 in QK?", n_plus2_closed(adj, {0,2}) == V, "I1 in QK?", n_plus2_closed(adj, {1,3}) == V)
    qks = all_qks(9, adj)
    qks_av = [Q for Q in qks if 4 not in Q]
    qks_hit = [Q for Q in qks if 4 in Q]
    p = {3: 4, 6: 2, 7: 2, 8: 2}
    best_av = max((sum(p.get(v, 0) for v in n_plus_closed(adj, Q)), Q) for Q in qks_av)
    best_hit = max((sum(p.get(v, 0) for v in n_plus_closed(adj, Q)), Q) for Q in qks_hit)
    print("9v hostile best_av:", best_av, "best_hit:", best_hit)
    print("9v hostile Strong-P:", has_strong_p(9, adj, qks))
    return adj

build_l234_hostile_9v()

rng = random.Random(777)
sp_ok = 0
sp_fail = 0
for trial in range(400):
    n = rng.choice([7, 8, 9, 10])
    z0_eq_z1 = (trial % 3 == 0)
    adj = build_adversarial_remaining(n, rng, z0_eq_z1=z0_eq_z1)
    if adj is None: continue
    res = has_strong_p(n, adj)
    if res is not None:
        sp_ok += 1
    else:
        sp_fail += 1
print(f"Strong-P on hostile B4-C4: {sp_ok} pass, {sp_fail} fail")
