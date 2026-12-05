#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
    vector<uint32_t> nonadj;
    uint32_t full;
};

Digraph make_digraph(int n, const vector<uint32_t>& adj) {
    Digraph D;
    D.n = n;
    D.out = adj;
    D.in.assign(n, 0);
    D.nonadj.assign(n, 0);
    D.full = (1u << n) - 1;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            if (i == j) continue;
            if ((adj[i] >> j) & 1) D.in[j] |= (1u << i);
        }
    }
    for (int i = 0; i < n; i++) {
        D.nonadj[i] = D.full & ~(D.out[i] | D.in[i] | (1u << i));
    }
    return D;
}

bool is_sc(const Digraph& D) {
    auto reach = [&](const vector<uint32_t>& g) {
        uint32_t vis = 1u;
        queue<int> q;
        q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t m = g[u] & ~vis;
            while (m) {
                int v = __builtin_ctz(m);
                vis |= (1u << v);
                q.push(v);
                m &= m - 1;
            }
        }
        return vis == D.full;
    };
    return reach(D.out) && reach(D.in);
}

uint32_t N1_closed(const Digraph& D, uint32_t S) {
    uint32_t res = S;
    uint32_t m = S;
    while (m) {
        int u = __builtin_ctz(m);
        res |= D.out[u];
        m &= m - 1;
    }
    return res;
}

uint32_t N2_closed(const Digraph& D, uint32_t S) {
    uint32_t n1 = N1_closed(D, S);
    return N1_closed(D, n1);
}

uint32_t Q_w(const Digraph& D, int x, const vector<int>& w) {
    uint32_t tx = D.nonadj[x];
    if (tx == 0) return (1u << x);
    int best_k = -1;
    long long best_cov = -1;
    int best_deg = -1;
    uint32_t m = tx;
    while (m) {
        int k = __builtin_ctz(m);
        uint32_t cov_mask = (D.out[k] & tx) | (1u << k);
        long long cov = 0;
        int deg = __builtin_popcount(D.out[k] & tx);
        uint32_t cm = cov_mask;
        while (cm) {
            int u = __builtin_ctz(cm);
            cov += w[u];
            cm &= cm - 1;
        }
        if (cov > best_cov || (cov == best_cov && deg > best_deg)) {
            best_cov = cov;
            best_deg = deg;
            best_k = k;
        }
        m &= m - 1;
    }
    return (1u << x) | (1u << best_k);
}

tuple<bool, int, uint32_t> repair_qw(const Digraph& D, int x, const vector<int>& w) {
    int cur = x;
    uint32_t visited = (1u << cur);
    int steps = 0;
    while (true) {
        uint32_t Q = Q_w(D, cur, w);
        uint32_t Z = D.full & ~N2_closed(D, Q);
        if (Z == 0) return {false, steps, Q};
        int best_z = -1;
        long long best_cov = -1;
        int best_deg = -1;
        uint32_t m = Z;
        while (m) {
            int z = __builtin_ctz(m);
            uint32_t cov_mask = (D.out[z] & Z) | (1u << z);
            long long cov = 0;
            int deg = __builtin_popcount(D.out[z] & Z);
            uint32_t cm = cov_mask;
            while (cm) {
                int u = __builtin_ctz(cm);
                cov += w[u];
                cm &= cm - 1;
            }
            if (cov > best_cov || (cov == best_cov && deg > best_deg)) {
                best_cov = cov;
                best_deg = deg;
                best_z = z;
            }
            m &= m - 1;
        }
        cur = best_z;
        steps++;
        if ((visited >> cur) & 1) {
            return {true, steps, 0};
        }
        visited |= (1u << cur);
    }
}

int main() {
    mt19937_64 rng(20261205ULL);
    int total_graphs = 0;
    int total_trials = 0;
    int total_non_qk = 0;
    int total_cycles = 0;
    int total_below_half = 0;
    int max_steps = 0;
    double min_avg = 1e9;
    vector<uint32_t> worst_adj;
    vector<int> worst_w;

    for (int n = 6; n <= 15; n++) {
        int target_for_n = 800;
        int found = 0;
        int attempts = 0;
        while (found < target_for_n && attempts < 200000) {
            attempts++;
            vector<uint32_t> adj(n, 0);
            vector<uint32_t> gbar(n, 0);
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            double edge_prob = (attempts % 4 == 0) ? 1.0 : (attempts % 4 == 1 ? 0.6 : (attempts % 4 == 2 ? 0.35 : 0.2));
            for (auto [u, v] : pairs) {
                if ((gbar[u] & gbar[v]) == 0 && (double)(rng() % 10000) / 10000.0 < edge_prob) {
                    gbar[u] |= (1u << v);
                    gbar[v] |= (1u << u);
                }
            }
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if ((gbar[i] >> j) & 1) continue;
                    if (rng() & 1) adj[i] |= (1u << j);
                    else adj[j] |= (1u << i);
                }
            }
            Digraph D = make_digraph(n, adj);
            if (!is_sc(D)) continue;
            found++;
            total_graphs++;

            for (int wt = 0; wt < 3; wt++) {
                vector<int> w(n, 1);
                if (wt == 1) {
                    int s = 0;
                    for (int i = 0; i < n; i++) {
                        w[i] = (rng() % 3 == 0) ? (int)(rng() % 20 + 1) : 0;
                        s += w[i];
                    }
                    if (s == 0) w[0] = 1;
                } else if (wt == 2) {
                    for (int i = 0; i < n; i++) w[i] = (int)(rng() % 100 + 1);
                }
                long long W = 0;
                for (int x : w) W += x;
                total_trials++;

                long long weighted_sum = 0;
                bool any_cycle = false;
                for (int x = 0; x < n; x++) {
                    if (w[x] == 0) continue;
                    auto [cyc, steps, Q] = repair_qw(D, x, w);
                    if (steps > 0) total_non_qk++;
                    if (steps > max_steps) max_steps = steps;
                    if (cyc) {
                        total_cycles++;
                        any_cycle = true;
                        if (total_cycles <= 5) {
                            cout << "CYCLE FOUND! n=" << n << " x=" << x << " steps=" << steps << "\n";
                            cout << "  adj = [";
                            for (int i = 0; i < n; i++) cout << adj[i] << (i+1<n?", ":"");
                            cout << "]\n  w = [";
                            for (int i = 0; i < n; i++) cout << w[i] << (i+1<n?", ":"");
                            cout << "]\n";
                        }
                        break;
                    }
                    uint32_t cov_mask = N1_closed(D, Q);
                    long long cov = 0;
                    for (int i = 0; i < n; i++) if ((cov_mask >> i) & 1) cov += w[i];
                    weighted_sum += (long long)w[x] * cov;
                }
                if (!any_cycle) {
                    double avg = (double)weighted_sum / ((double)W * (double)W);
                    if (avg < min_avg) {
                        min_avg = avg;
                        worst_adj = adj;
                        worst_w = w;
                    }
                    if (2 * weighted_sum < W * W) {
                        total_below_half++;
                        if (total_below_half <= 5) {
                            cout << "BELOW 1/2 FOUND! n=" << n << " avg=" << avg
                                 << " (" << weighted_sum << "/" << (W*W) << ")\n";
                            cout << "  adj = [";
                            for (int i = 0; i < n; i++) cout << adj[i] << (i+1<n?", ":"");
                            cout << "]\n  w = [";
                            for (int i = 0; i < n; i++) cout << w[i] << (i+1<n?", ":"");
                            cout << "]\n";
                        }
                    }
                }
            }
        }
    }
    cout << "SUMMARY:\n";
    cout << "  total_graphs = " << total_graphs << "\n";
    cout << "  total_trials = " << total_trials << "\n";
    cout << "  total_non_qk = " << total_non_qk << "\n";
    cout << "  max_steps    = " << max_steps << "\n";
    cout << "  total_cycles = " << total_cycles << "\n";
    cout << "  below_half   = " << total_below_half << "\n";
    cout << "  min_avg      = " << fixed << setprecision(6) << min_avg << "\n";
    if (!worst_adj.empty()) {
        cout << "  worst_adj (n=" << worst_adj.size() << ") = [";
        for (size_t i = 0; i < worst_adj.size(); i++) cout << worst_adj[i] << (i+1<worst_adj.size()?", ":"");
        cout << "]\n  worst_w = [";
        for (size_t i = 0; i < worst_w.size(); i++) cout << worst_w[i] << (i+1<worst_w.size()?", ":"");
        cout << "]\n";
    }
    return 0;
}
