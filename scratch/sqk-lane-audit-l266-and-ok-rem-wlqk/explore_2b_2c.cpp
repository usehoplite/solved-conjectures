#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, nonadj;
    uint32_t full;
    int max_nonadj_deg;
};

Digraph make_digraph(int n, const vector<uint32_t>& adj) {
    Digraph D;
    D.n = n;
    D.out = adj;
    D.in.assign(n, 0);
    D.nonadj.assign(n, 0);
    D.full = (1u << n) - 1;
    D.max_nonadj_deg = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (i != j && ((adj[i] >> j) & 1)) D.in[j] |= (1u << i);
    for (int i = 0; i < n; i++) {
        D.nonadj[i] = D.full & ~(D.out[i] | D.in[i] | (1u << i));
        D.max_nonadj_deg = max(D.max_nonadj_deg, __builtin_popcount(D.nonadj[i]));
    }
    return D;
}

bool is_sc(const Digraph& D) {
    auto reach = [&](const vector<uint32_t>& g) {
        uint32_t vis = 1u;
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t m = g[u] & ~vis;
            while (m) {
                int v = __builtin_ctz(m);
                vis |= (1u << v); q.push(v); m &= m - 1;
            }
        }
        return vis == D.full;
    };
    return reach(D.out) && reach(D.in);
}

uint32_t N1_closed(const Digraph& D, uint32_t S) {
    uint32_t res = S, m = S;
    while (m) { res |= D.out[__builtin_ctz(m)]; m &= m - 1; }
    return res;
}

uint32_t N2_closed(const Digraph& D, uint32_t S) {
    return N1_closed(D, N1_closed(D, S));
}

uint32_t Q_w(const Digraph& D, int x, const vector<int>& w) {
    uint32_t tx = D.nonadj[x];
    if (tx == 0) return (1u << x);
    int best_k = -1, best_deg = -1;
    long long best_cov = -1;
    uint32_t m = tx;
    while (m) {
        int k = __builtin_ctz(m);
        uint32_t cov_mask = (D.out[k] & tx) | (1u << k);
        long long cov = 0;
        int deg = __builtin_popcount(D.out[k] & tx);
        uint32_t cm = cov_mask;
        while (cm) { cov += w[__builtin_ctz(cm)]; cm &= cm - 1; }
        if (cov > best_cov || (cov == best_cov && deg > best_deg)) {
            best_cov = cov; best_deg = deg; best_k = k;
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
        int best_z = -1, best_deg = -1;
        long long best_cov = -1;
        uint32_t m = Z;
        while (m) {
            int z = __builtin_ctz(m);
            uint32_t cov_mask = (D.out[z] & Z) | (1u << z);
            long long cov = 0;
            int deg = __builtin_popcount(D.out[z] & Z);
            uint32_t cm = cov_mask;
            while (cm) { cov += w[__builtin_ctz(cm)]; cm &= cm - 1; }
            if (cov > best_cov || (cov == best_cov && deg > best_deg)) {
                best_cov = cov; best_deg = deg; best_z = z;
            }
            m &= m - 1;
        }
        cur = best_z;
        steps++;
        if ((visited >> cur) & 1) return {true, steps, 0};
        visited |= (1u << cur);
    }
}

// Build triangle-free undirected graph complement -> random SC orientation
Digraph orient_complement(int n, const vector<pair<int,int>>& nonedges, mt19937_64& rng) {
    vector<uint32_t> gbar(n, 0);
    for (auto [u, v] : nonedges) {
        gbar[u] |= (1u << v);
        gbar[v] |= (1u << u);
    }
    while (true) {
        vector<uint32_t> adj(n, 0);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if ((gbar[i] >> j) & 1) continue;
                if (rng() & 1) adj[i] |= (1u << j);
                else adj[j] |= (1u << i);
            }
        Digraph D = make_digraph(n, adj);
        if (is_sc(D)) return D;
    }
}

vector<pair<int,int>> petersen_edges() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; i++) {
        e.push_back({i, (i + 1) % 5});
        e.push_back({i, i + 5});
        e.push_back({5 + i, 5 + (i + 2) % 5});
    }
    return e;
}

vector<pair<int,int>> grotzsch_edges() {
    // Mycielskian of C5: 0..4 is C5, 5..9 are shadows, 10 is apex
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; i++) {
        int j = (i + 1) % 5;
        e.push_back({i, j});
        e.push_back({i, 5 + j});
        e.push_back({j, 5 + i});
        e.push_back({5 + i, 10});
    }
    return e;
}

vector<pair<int,int>> clebsch_edges() {
    // 16 vertices: binary 4-tuples, adjacent if Hamming dist 1 or 4
    vector<pair<int,int>> e;
    for (int i = 0; i < 16; i++)
        for (int j = i + 1; j < 16; j++) {
            int d = __builtin_popcount(i ^ j);
            if (d == 1 || d == 4) e.push_back({i, j});
        }
    return e;
}

int main() {
    mt19937_64 rng(777777ULL);
    long long total_graphs = 0, total_trials = 0, total_non_qk = 0;
    long long total_cycles = 0, total_below_half = 0;
    int max_steps = 0;
    double min_avg = 1e9;
    vector<uint32_t> worst_adj;
    vector<int> worst_w;
    string worst_name;

    auto eval_graph = [&](const Digraph& D, const string& name, int nweights) {
        total_graphs++;
        int n = D.n;
        for (int wt = 0; wt < nweights; wt++) {
            vector<int> w(n, 0);
            if (wt == 0) {
                w.assign(n, 1);
            } else if (wt == 1) {
                // support on a triangle-free high-degree star / neighborhood of max nonadj deg vertex
                int best_u = 0;
                for (int i = 1; i < n; i++)
                    if (__builtin_popcount(D.nonadj[i]) > __builtin_popcount(D.nonadj[best_u])) best_u = i;
                uint32_t m = D.nonadj[best_u];
                if (m == 0) w.assign(n, 1);
                else {
                    while (m) { w[__builtin_ctz(m)] = 1; m &= m - 1; }
                }
            } else if (wt % 3 == 2) {
                // sparse random support (size 2..5)
                int k = 2 + (rng() % min(5, n - 1));
                for (int t = 0; t < k; t++) w[rng() % n] += (int)(rng() % 10 + 1);
            } else {
                for (int i = 0; i < n; i++) w[i] = (int)(rng() % 50 + 1);
            }
            long long W = 0; for (int v : w) W += v;
            if (W == 0) continue;
            total_trials++;
            long long wsum = 0;
            bool cyc_any = false;
            for (int x = 0; x < n; x++) {
                if (w[x] == 0) continue;
                auto [cyc, steps, Q] = repair_qw(D, x, w);
                if (steps > 0) total_non_qk++;
                max_steps = max(max_steps, steps);
                if (cyc) {
                    total_cycles++;
                    cyc_any = true;
                    if (total_cycles <= 5) {
                        cout << "CYCLE! name=" << name << " n=" << n << " x=" << x << " steps=" << steps << "\n";
                        cout << "  adj=["; for (int i=0;i<n;i++) cout << D.out[i] << (i+1<n?", ":""); cout << "]\n";
                        cout << "  w=["; for (int i=0;i<n;i++) cout << w[i] << (i+1<n?", ":""); cout << "]\n";
                    }
                    break;
                }
                uint32_t cm = N1_closed(D, Q);
                long long cov = 0;
                for (int i = 0; i < n; i++) if ((cm >> i) & 1) cov += w[i];
                wsum += (long long)w[x] * cov;
            }
            if (!cyc_any) {
                double avg = (double)wsum / ((double)W * (double)W);
                if (avg < min_avg) {
                    min_avg = avg;
                    worst_adj = D.out;
                    worst_w = w;
                    worst_name = name;
                }
                if (2 * wsum < W * W) {
                    total_below_half++;
                    if (total_below_half <= 5) {
                        cout << "BELOW 1/2! name=" << name << " n=" << n << " avg=" << avg << " (" << wsum << "/" << (W*W) << ")\n";
                        cout << "  adj=["; for (int i=0;i<n;i++) cout << D.out[i] << (i+1<n?", ":""); cout << "]\n";
                        cout << "  w=["; for (int i=0;i<n;i++) cout << w[i] << (i+1<n?", ":""); cout << "]\n";
                    }
                }
            }
        }
    };

    // Named graphs
    // 1. D6* = C_6(1,2)
    {
        vector<uint32_t> adj(6, 0);
        for (int i = 0; i < 6; i++) adj[i] = (1u << ((i+1)%6)) | (1u << ((i+2)%6));
        eval_graph(make_digraph(6, adj), "D6*=C6(1,2)", 30);
    }
    // 2. G_8^{noKR}
    {
        vector<uint32_t> adj = {16, 68, 136, 34, 14, 87, 157, 59};
        eval_graph(make_digraph(8, adj), "G_8^noKR", 30);
    }
    // 2b. G_9^KR
    {
        vector<uint32_t> adj = {384, 260, 264, 258, 161, 193, 145, 270, 112};
        eval_graph(make_digraph(9, adj), "G_9^KR", 30);
    }
    // 3. Petersen (200 random SC orientations)
    auto pet = petersen_edges();
    for (int t = 0; t < 200; t++) eval_graph(orient_complement(10, pet, rng), "Petersen", 10);
    // 4. Grotzsch (200 random SC orientations)
    auto gro = grotzsch_edges();
    for (int t = 0; t < 200; t++) eval_graph(orient_complement(11, gro, rng), "Grotzsch", 10);
    // 5. Clebsch (200 random SC orientations)
    auto cle = clebsch_edges();
    for (int t = 0; t < 200; t++) eval_graph(orient_complement(16, cle, rng), "Clebsch", 10);
    // 6. Bipartite triangle-free complements (connected & SC)
    for (int a = 3; a <= 7; a++) {
        for (int b = a; b <= 8; b++) {
            int n = a + b;
            for (int t = 0; t < 40; t++) {
                vector<pair<int,int>> e;
                for (int i = 0; i < a; i++)
                    for (int j = 0; j < b; j++) {
                        if ((i == 0 && j == 0) || (i == 1 && j == 1)) continue;
                        if (rng() % 100 < 75) e.push_back({i, a + j});
                    }
                eval_graph(orient_complement(n, e, rng), "Bip_" + to_string(a) + "_" + to_string(b), 10);
            }
        }
    }
    // 7. K_{1,d} stars (d=3..10)
    for (int d = 3; d <= 10; d++) {
        int n = d + 3;
        vector<pair<int,int>> e;
        for (int i = 1; i <= d; i++) e.push_back({0, i});
        for (int t = 0; t < 80; t++) eval_graph(orient_complement(n, e, rng), "Star_" + to_string(d), 10);
    }

    cout << "ADVERSARIAL SUMMARY:\n";
    cout << "  total_graphs = " << total_graphs << "\n";
    cout << "  total_trials = " << total_trials << "\n";
    cout << "  total_non_qk = " << total_non_qk << "\n";
    cout << "  max_steps    = " << max_steps << "\n";
    cout << "  total_cycles = " << total_cycles << "\n";
    cout << "  below_half   = " << total_below_half << "\n";
    cout << "  min_avg      = " << fixed << setprecision(6) << min_avg << " (" << worst_name << ")\n";
    if (!worst_adj.empty()) {
        cout << "  worst_adj (n=" << worst_adj.size() << ") = [";
        for (size_t i = 0; i < worst_adj.size(); i++) cout << worst_adj[i] << (i+1<worst_adj.size()?", ":"");
        cout << "]\n  worst_w = [";
        for (size_t i = 0; i < worst_w.size(); i++) cout << worst_w[i] << (i+1<worst_w.size()?", ":"");
        cout << "]\n";
    }
    return 0;
}
