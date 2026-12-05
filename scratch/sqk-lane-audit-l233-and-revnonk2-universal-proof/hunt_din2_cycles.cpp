#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    Digraph(int n_ = 0) : n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_din2_dout1() const {
        for (int i = 0; i < n; i++) {
            if (__builtin_popcount(in[i]) < 2) return false;
            if (out[i] == 0) return false;
        }
        return true;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t srcs = 0, tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    uint32_t nplus_set(uint32_t S) const {
        uint32_t res = 0;
        while (S) { int v = __builtin_ctz(S); S &= S - 1; res |= out[v]; }
        return res;
    }
    uint32_t dag_kernel(uint32_t mask) const {
        uint32_t rem = mask, ker = 0;
        while (rem) {
            uint32_t srcs = 0, tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            ker |= srcs;
            rem &= ~(srcs | nplus_set(srcs));
        }
        return ker;
    }
    uint32_t dag_sources(uint32_t mask) const {
        uint32_t srcs = 0, tmp = mask;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((in[v] & mask) == 0) srcs |= (1u << v);
        }
        return srcs;
    }
    uint32_t project_to_cic(uint32_t V1) const {
        uint32_t all = (1u << n) - 1u;
        while (true) {
            uint32_t V2 = all ^ V1;
            uint32_t uncov = V1 & ~nplus_set(V2);
            if (!uncov) return V1;
            int v = __builtin_ctz(uncov);
            V1 &= ~(1u << v);
        }
    }
    uint32_t bad_set(uint32_t V1) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        return dag_kernel(V2) & dag_sources(V2 & ~nplus_set(V1));
    }
    int k2_dom1(uint32_t V1) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        return __builtin_popcount(dag_kernel(V2) & nplus_set(V1));
    }
    uint32_t block_swap(uint32_t V1, int s) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        uint32_t S = 0, tmp = V1;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((in[u] & V2) == (1u << s)) S |= (1u << u);
        }
        return (V1 ^ S) | (1u << s);
    }
    uint32_t batch_block_swap(uint32_t V1, uint32_t B) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        uint32_t V2_rem = V2 ^ B;
        uint32_t S = 0, tmp = V1;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((in[u] & V2_rem) == 0) S |= (1u << u);
        }
        return (V1 ^ S) | B;
    }
};

struct Res {
    bool has_cycle = false;
    bool k2_dom1_dropped = false;
    int max_depth = 0;
    int max_osc = 0;
    int max_v212_osc = 0; // specifically V2 -> V1 -> V2 oscillations!
    vector<uint32_t> path;
    vector<int> pivs;
};

Res analyze(const Digraph& D, uint32_t start_V1, int max_states = 500) {
    Res r;
    unordered_map<uint32_t, int> sid;
    vector<uint32_t> states;
    vector<vector<pair<int, int>>> adj;
    auto gid = [&](uint32_t st) {
        auto it = sid.find(st);
        if (it != sid.end()) return it->second;
        int id = (int)states.size();
        sid[st] = id; states.push_back(st); adj.emplace_back();
        return id;
    };
    int root = gid(start_V1);
    queue<int> q; q.push(root);
    while (!q.empty() && (int)states.size() < max_states) {
        int u = q.front(); q.pop();
        uint32_t V1 = states[u], B = D.bad_set(V1);
        int kd_u = D.k2_dom1(V1);
        while (B) {
            int s = __builtin_ctz(B); B &= B - 1;
            uint32_t nV1 = D.block_swap(V1, s);
            if (D.k2_dom1(nV1) < kd_u) r.k2_dom1_dropped = true;
            bool is_new = (sid.find(nV1) == sid.end());
            int v = gid(nV1);
            adj[u].push_back({s, v});
            if (is_new && (int)states.size() < max_states) q.push(v);
        }
    }
    int N = (int)states.size();
    vector<int> col(N, 0);
    function<bool(int)> dfs = [&](int u) -> bool {
        col[u] = 1;
        for (auto [s, v] : adj[u]) {
            if (col[v] == 1) return true;
            if (col[v] == 0 && dfs(v)) return true;
        }
        col[u] = 2;
        return false;
    };
    if (dfs(root)) { r.has_cycle = true; return r; }

    vector<int> dp(N, -1), nxt(N, -1), piv(N, -1);
    function<int(int)> longest = [&](int u) -> int {
        if (dp[u] != -1) return dp[u];
        int b = 0;
        for (auto [s, v] : adj[u]) {
            int d = 1 + longest(v);
            if (d > b) { b = d; nxt[u] = v; piv[u] = s; }
        }
        return dp[u] = b;
    };
    r.max_depth = longest(root);
    int cur = root;
    r.path.push_back(states[cur]);
    uint32_t w12 = 0, w21 = 0, osc = 0, osc212 = 0;
    while (nxt[cur] != -1) {
        uint32_t prev = states[cur];
        r.pivs.push_back(piv[cur]);
        cur = nxt[cur];
        uint32_t st = states[cur];
        r.path.push_back(st);
        uint32_t m12 = prev & ~st;
        uint32_t m21 = ~prev & st;
        osc |= (m12 & w21) | (m21 & w12);
        osc212 |= (m12 & w21);
        w12 |= m12; w21 |= m21;
    }
    r.max_osc = __builtin_popcount(osc);
    r.max_v212_osc = __builtin_popcount(osc212);
    return r;
}

bool test_batch_cycle(const Digraph& D, uint32_t V1, int& steps_out) {
    unordered_set<uint32_t> seen;
    steps_out = 0;
    while (true) {
        if (seen.count(V1)) return true;
        seen.insert(V1);
        uint32_t B = D.bad_set(V1);
        if (B == 0) return false;
        V1 = D.batch_block_swap(V1, B);
        steps_out++;
        if (steps_out > 200) return true;
    }
}

Digraph gen_din2(int n, int n1, bool oriented, mt19937& rng) {
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int att = 0; att < 300; att++) {
        Digraph D(n);
        for (int i = 0; i < n1; i++)
            for (int j = i + 1; j < n1; j++)
                if (U(rng) < 0.3) D.add_arc(i, j);
        for (int i = n1; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (U(rng) < 0.3) D.add_arc(i, j);
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++) {
                if (oriented) {
                    double r = U(rng);
                    if (r < 0.25) D.add_arc(i, j);
                    else if (r < 0.50) D.add_arc(j, i);
                } else {
                    if (U(rng) < 0.3) D.add_arc(i, j);
                    if (U(rng) < 0.3) D.add_arc(j, i);
                }
            }
        // Ensure din >= 2 and dout >= 1
        for (int i = 0; i < n; i++) {
            int tries = 0;
            while (__builtin_popcount(D.in[i]) < 2 && tries++ < 30) {
                int u = rng() % n;
                if (u == i || D.has_arc(u, i)) continue;
                if (oriented && D.has_arc(i, u)) continue;
                bool same = ((u < n1) == (i < n1));
                if (same && u > i) continue;
                D.add_arc(u, i);
            }
            tries = 0;
            while (D.out[i] == 0 && tries++ < 30) {
                int v = rng() % n;
                if (v == i || D.has_arc(i, v)) continue;
                if (oriented && D.has_arc(v, i)) continue;
                bool same = ((v < n1) == (i < n1));
                if (same && i > v) continue;
                D.add_arc(i, v);
            }
        }
        if (D.is_din2_dout1()) return D;
    }
    return Digraph(n);
}

int main() {
    mt19937 rng(202612053);
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    long long evals = 0, k2_drops = 0, cyc = 0, batch_cyc = 0;
    int max_osc = 0, max_v212 = 0, max_depth = 0, max_batch_steps = 0;
    Digraph best_v212_D; uint32_t best_v212_V1 = 0; Res best_v212_r;

    vector<int> ns = {6, 7, 8, 9, 10, 12, 14, 16};
    for (int round = 0; elapsed() < 12.0; round++) {
        int n = ns[round % ns.size()];
        bool oriented = (round % 2 == 0);
        int n1 = n / 2;
        Digraph D = gen_din2(n, n1, oriented, rng);
        if (!D.is_din2_dout1()) continue;
        uint32_t V1 = D.project_to_cic((1u << n1) - 1u);
        if (V1 == 0 || V1 == ((1u << n) - 1u)) continue;

        auto score = [&](const Res& r) -> int {
            if (r.has_cycle) return 10000000;
            return r.max_v212_osc * 10000 + r.max_osc * 3000 + r.max_depth * 500;
        };
        Res cur_r = analyze(D, V1);
        int cur_sc = score(cur_r);
        evals++;

        for (int iter = 0; iter < 1000 && elapsed() < 12.0; iter++) {
            Digraph D2 = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool u1 = (V1 >> u) & 1u, v1 = (V1 >> v) & 1u;
            if (u1 == v1) {
                if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                else {
                    D2.add_arc(u, v);
                    uint32_t part = u1 ? V1 : (((1u << n) - 1u) ^ V1);
                    if (!D2.is_acyclic(part)) D2.rem_arc(u, v);
                }
            } else {
                if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                else {
                    if (oriented && D2.has_arc(v, u)) D2.rem_arc(v, u);
                    D2.add_arc(u, v);
                }
            }
            if (!D2.is_din2_dout1()) continue;
            uint32_t nV1 = D2.project_to_cic(V1);
            if (nV1 == 0 || nV1 == ((1u << n) - 1u)) continue;

            Res r2 = analyze(D2, nV1);
            evals++;
            if (r2.k2_dom1_dropped) k2_drops++;
            if (r2.has_cycle) { cyc++; cout << "!!! CYCLE FOUND at n=" << n << " !!!\n"; break; }

            int bsteps = 0;
            if (test_batch_cycle(D2, nV1, bsteps)) { batch_cyc++; cout << "!!! BATCH CYCLE FOUND at n=" << n << " !!!\n"; }
            if (bsteps > max_batch_steps) max_batch_steps = bsteps;

            if (r2.max_depth > max_depth) max_depth = r2.max_depth;
            if (r2.max_osc > max_osc) max_osc = r2.max_osc;
            if (r2.max_v212_osc > max_v212) {
                max_v212 = r2.max_v212_osc;
                best_v212_D = D2; best_v212_V1 = nV1; best_v212_r = r2;
            }

            int sc2 = score(r2);
            double temp = max(100.0, 3000.0 * (1.0 - iter / 1000.0));
            if (sc2 >= cur_sc || exp((sc2 - cur_sc) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2; V1 = nV1; cur_r = r2; cur_sc = sc2;
            }
        }
    }
    cout << "=== din>=2, dout>=1 SA Summary (" << evals << " evals in " << elapsed() << "s) ===\n";
    cout << "Cycles (revNonK2): " << cyc << "\n";
    cout << "Cycles (Batch-revNonK2): " << batch_cyc << " (max batch steps=" << max_batch_steps << ")\n";
    cout << "k2_dom1 drops: " << k2_drops << "\n";
    cout << "Max DAG depth: " << max_depth << "\n";
    cout << "Max oscillating vertices (any): " << max_osc << "\n";
    cout << "Max V2->V1->V2 oscillating vertices: " << max_v212 << "\n";
    if (max_v212 > 0) {
        cout << "Best V2->V1->V2 witness: n=" << best_v212_D.n << " start_V1=" << best_v212_V1 << "\n";
        for (size_t i = 0; i < best_v212_r.path.size(); i++) {
            cout << "  t=" << i << " V1=" << best_v212_r.path[i];
            if (i < best_v212_r.pivs.size()) cout << " -> piv=" << best_v212_r.pivs[i];
            cout << "\n";
        }
    }
    return 0;
}
