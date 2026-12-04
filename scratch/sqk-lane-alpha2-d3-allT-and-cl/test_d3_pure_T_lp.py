import random

# Test if there exists a tournament on T (size t) + weights w (sum=1) +
# for each u in T, 3 blockers b_{u,0}, b_{u,1}, b_{u,2}, each assigned a subset M_{u,i} <= N^+(u) of size <= 3,
# such that EVERY y in T appears in at most 3 sets M_{u,i} TOTAL (since deg_{D_bar}(y) <= 3!),
# AND for every u,i: w(u) + w(N^+(u)) - 0.5 * w(M_{u,i}) < 0.5!
#
# WAIT A SECOND!
# Notice that w(u) + w(N^+(u)) - 0.5 * w(M_{u,i}) < 0.5
# <=> w(M_{u,i}) > 2 * (w(u) + w(N^+(u)) - 0.5) = 2 * w(u) + w(N^+(u)) - w(N^-(u))!
# Sum this over all u in T and i = 0, 1, 2!!
#Wait: sum_{u in T} sum_{i=0}^2 w(M_{u,i}) = sum_{y in T} w(y) * deg_B(y) <= 3 * sum_{y in T} w(y) = 3!!
# On the other hand, summing 2*w(u) + w(N^+(u)) - w(N^-(u)) over i=0,1,2 and u in T:
# = 3 * sum_{u in T} (2*w(u) + w(N^+(u)) - w(N^-(u)))!
# WAIT A SECOND!!
# What if we weight each u by w(u)?!
# sum_{u} w(u) * (2*w(u) + w(N^+(u)) - w(N^-(u))) = 2 * sum w(u)^2!
# Wait: WITHOUT weighting by w(u) (JUST UNWEIGHTED SUM OVER u in T!!):
# No, unweighted sum of (w(N^+(u)) - w(N^-(u))) is NOT 0!
# What if we test with random/SA tournaments and weights?!

def test_t(t, trials=200):
    rng = random.Random(42 + t)
    best_max = 1.0
    for tr in range(trials):
        # Random tournament on t vertices (or regular if tr==0)
        adj = [[0]*t for _ in range(t)]
        if tr == 0 and t % 2 == 1:
            for i in range(t):
                for d in range(1, (t+1)//2):
                    adj[i][(i+d)%t] = 1
        else:
            for i in range(t):
                for j in range(i+1, t):
                    if rng.random() < 0.5: adj[i][j] = 1
                    else: adj[j][i] = 1
        # Try several weight vectors
        for wmode in range(5):
            if wmode == 0:
                w = [1.0/t]*t
            elif wmode == 1:
                # Heavy on one vertex, small on others
                w = [0.5] + [0.5/(t-1)]*(t-1)
            else:
                raw = [rng.expovariate(1.0) for _ in range(t)]
                s = sum(raw)
                w = [x/s for x in raw]
            # For each u in T, compute need[u] = 2 * (w[u] + sum_{v: u->v} w[v] - 0.5)
            # We need to assign 3 subsets M_{u,0..2} <= N^+(u), |M_{u,i}| <= 3,
            # each y used at most 3 times globally, such that w(M_{u,i}) > need[u] for all u,i!
            # Necessary condition: sum_{u} 3 * max(0, need[u]) < sum_{y in T} 3 * w[y] = 3!
            # Wait: check sum_{u} max(0, need[u]) vs 1.0!
            needs = []
            for u in range(t):
                nout = sum(w[v] for v in range(t) if adj[u][v])
                need = 2.0 * (w[u] + nout - 0.5)
                needs.append(need)
            # Even better: check if sum_{u: need[u]>0} need[u] < 1.0!
            tot_need = sum(max(0.0, x) for x in needs)
            if tot_need < best_max:
                best_max = tot_need
                if tot_need < 1.0:
                    print(f"t={t} tr={tr} wmode={wmode}: tot_need={tot_need:.6f} < 1.0! max_need={max(needs):.4f}")
    print(f"t={t}: min sum max(0, need[u]) = {best_max:.6f}")

for t in [5, 7, 9, 11, 15]:
    test_t(t)
