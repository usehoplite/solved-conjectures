#include <bits/stdc++.h>
using namespace std;

// Fast C++17 SA to search for any counterexample to WCSC(H) on n = 6, 7, 8, 9
// WCSC(H): for all w >= 0, exists independent T 2-reaching V \ B0 with w(T) <= 1/2 w(V).
// We test random + SA-mutated digraphs H with adversarial weights w!

int n;
uint32_t out_m[12], in_m[12];
double w_v[12];

double min_T_weight_ratio() {
    uint32_t all = (1u << n) - 1;
    uint32_t B0 = 0;
    for (int i = 0; i < n; i++) if (in_m[i] == 0) B0 |= (1u << i);
    uint32_t target = all ^ B0;
    if (target == 0) return 0.0;

    uint32_t r2[12];
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | out_m[i];
        uint32_t m = out_m[i];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= out_m[v]; }
        r2[i] = r;
    }

    double W = 0;
    for (int i = 0; i < n; i++) W += w_v[i];
    if (W <= 0) return 0.0;

    double best = 1e9;
    // Branch and bound over independent sets
    function<void(int, uint32_t, uint32_t, uint32_t, double)> dfs =
        [&](int idx, uint32_t cur, uint32_t forbid, uint32_t reach, double cur_w) {
            if (cur_w >= best) return;
            if ((reach & target) == target) {
                best = cur_w;
                return;
            }
            if (idx == n) return;
            // Option 1: include idx if not forbidden
            if (!((forbid >> idx) & 1)) {
                dfs(idx + 1, cur | (1u << idx), forbid | out_m[idx] | in_m[idx], reach | r2[idx], cur_w + w_v[idx]);
            }
            // Option 2: skip idx
            dfs(idx + 1, cur, forbid, reach, cur_w);
        };
    dfs(0, 0, 0, 0, 0.0);
    return best / W;
}

int main() {
    mt19937_64 rng(179);
    for (int nn : {6, 7, 8, 9}) {
        n = nn;
        double worst = 0.0;
        int evals = 0;
        int restarts = (n <= 7) ? 300 : (n == 8 ? 150 : 60);
        for (int r = 0; r < restarts; r++) {
            memset(out_m, 0, sizeof(out_m));
            memset(in_m, 0, sizeof(in_m));
            double p = (r % 3 == 0) ? 0.25 : ((r % 3 == 1) ? 0.45 : 0.65);
            for (int i = 0; i < n; i++) {
                w_v[i] = 1.0 + (rng() % 50) / 10.0;
                for (int j = 0; j < n; j++) {
                    if (i != j && ((double)(rng() % 1000) / 1000.0) < p) {
                        out_m[i] |= (1u << j);
                        in_m[j] |= (1u << i);
                    }
                }
            }
            double cur = min_T_weight_ratio();
            evals++;
            if (cur > worst) worst = cur;
            int steps = (n <= 7) ? 300 : (n == 8 ? 200 : 120);
            for (int s = 0; s < steps; s++) {
                double temp = 0.05 * pow(0.02, (double)s / steps);
                if (rng() % 2 == 0) {
                    int u = rng() % n;
                    double old_w = w_v[u];
                    w_v[u] = max(0.0, old_w * exp(((double)(rng() % 1000) / 1000.0 - 0.5) * 1.2));
                    if (rng() % 10 == 0) w_v[u] = 0.0;
                    double nxt = min_T_weight_ratio();
                    evals++;
                    if (nxt > worst) worst = nxt;
                    if (nxt >= cur || ((double)(rng() % 1000000) / 1e6) < exp((nxt - cur) / temp)) {
                        cur = nxt;
                    } else {
                        w_v[u] = old_w;
                    }
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    out_m[u] ^= (1u << v);
                    in_m[v] ^= (1u << u);
                    double nxt = min_T_weight_ratio();
                    evals++;
                    if (nxt > worst) worst = nxt;
                    if (nxt >= cur || ((double)(rng() % 1000000) / 1e6) < exp((nxt - cur) / temp)) {
                        cur = nxt;
                    } else {
                        out_m[u] ^= (1u << v);
                        in_m[v] ^= (1u << u);
                    }
                }
            }
        }
        cout << "WCSC SA n=" << n << " evals=" << evals << " max(min_T w(T)/W)=" << fixed << setprecision(6) << worst << "\n";
    }
    return 0;
}
