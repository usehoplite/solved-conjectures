#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];

    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t srcs = 0;
            uint32_t tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    uint32_t nplus_set(uint32_t S) const {
        uint32_t res = 0;
        while (S) {
            int v = __builtin_ctz(S);
            S &= S - 1;
            res |= out[v];
        }
        return res;
    }
    uint32_t dag_kernel(uint32_t mask) const {
        uint32_t rem = mask;
        uint32_t ker = 0;
        while (rem) {
            uint32_t srcs = 0;
            uint32_t tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            ker |= srcs;
            rem &= ~(srcs | nplus_set(srcs));
        }
        return ker;
    }
    uint32_t dag_sources(uint32_t mask) const {
        uint32_t srcs = 0;
        uint32_t tmp = mask;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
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
    uint32_t maximal_grow(uint32_t V1) const {
        uint32_t all = (1u << n) - 1u;
        bool changed = true;
        while (changed) {
            changed = false;
            uint32_t V2 = all ^ V1;
            uint32_t tmp = V2;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                uint32_t nV1 = V1 | (1u << v);
                uint32_t nV2 = V2 ^ (1u << v);
                if ((nV1 & ~nplus_set(nV2)) == 0 && is_acyclic(nV1)) {
                    V1 = nV1;
                    changed = true;
                    break;
                }
            }
        }
        return V1;
    }
    uint32_t bad_set(uint32_t V1) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        uint32_t K2 = dag_kernel(V2);
        uint32_t X = V2 & ~nplus_set(V1);
        return K2 & dag_sources(X);
    }
    uint32_t block_swap(uint32_t V1, int s, uint32_t* out_S = nullptr) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        uint32_t S = 0;
        uint32_t tmp = V1;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((in[u] & V2) == (1u << s)) S |= (1u << u);
        }
        if (out_S) *out_S = S;
        return (V1 ^ S) | (1u << s);
    }
};

struct Metrics {
    bool has_cycle = false;
    int max_depth = 0;
    int max_nontriv_steps = 0; // steps with |S(s)| >= 1
    int max_oscillations = 0;  // vertices that flip V2->V1->V2 or V1->V2->V1 along a path
    int states = 0;
    vector<uint32_t> cycle_states;
    vector<int> cycle_pivots;
    vector<uint32_t> best_path;
    vector<int> best_pivots;
};

Metrics analyze(const Digraph& D, uint32_t start_V1, bool use_grow = false, int max_states = 400) {
    Metrics m;
    if (use_grow) start_V1 = D.maximal_grow(start_V1);

    unordered_map<uint32_t, int> sid;
    vector<uint32_t> states;
    vector<vector<tuple<int, int, int>>> adj; // (piv, nxt, |S|)

    auto get_id = [&](uint32_t st) -> int {
        auto it = sid.find(st);
        if (it != sid.end()) return it->second;
        int id = (int)states.size();
        sid[st] = id;
        states.push_back(st);
        adj.emplace_back();
        return id;
    };

    int root = get_id(start_V1);
    queue<int> q;
    q.push(root);
    while (!q.empty() && (int)states.size() < max_states) {
        int u = q.front(); q.pop();
        uint32_t V1 = states[u];
        uint32_t B = D.bad_set(V1);
        while (B) {
            int s = __builtin_ctz(B);
            B &= B - 1;
            uint32_t S = 0;
            uint32_t nV1 = D.block_swap(V1, s, &S);
            if (use_grow) nV1 = D.maximal_grow(nV1);
            bool is_new = (sid.find(nV1) == sid.end());
            int v = get_id(nV1);
            adj[u].push_back({s, v, __builtin_popcount(S)});
            if (is_new && (int)states.size() < max_states) q.push(v);
        }
    }
    m.states = (int)states.size();
    int N = m.states;
    vector<int> color(N, 0), par(N, -1), par_piv(N, -1);

    function<bool(int)> dfs_cyc = [&](int u) -> bool {
        color[u] = 1;
        for (auto [s, v, sc] : adj[u]) {
            if (color[v] == 1) {
                m.has_cycle = true;
                m.cycle_states.push_back(states[v]);
                m.cycle_pivots.push_back(s);
                int cur = u;
                while (cur != v) {
                    m.cycle_states.push_back(states[cur]);
                    m.cycle_pivots.push_back(par_piv[cur]);
                    cur = par[cur];
                }
                reverse(m.cycle_states.begin(), m.cycle_states.end());
                reverse(m.cycle_pivots.begin(), m.cycle_pivots.end());
                return true;
            }
            if (color[v] == 0) {
                par[v] = u; par_piv[v] = s;
                if (dfs_cyc(v)) return true;
            }
        }
        color[u] = 2;
        return false;
    };
    dfs_cyc(root);
    if (m.has_cycle) return m;

    // In DAG, track longest path weighted by nontriv steps + depth
    vector<int> dp_depth(N, -1), dp_nt(N, -1), best_nxt(N, -1), best_piv(N, -1);
    function<int(int)> solve_nt = [&](int u) -> int {
        if (dp_nt[u] != -1) return dp_nt[u];
        int best = 0;
        int bd = 0;
        for (auto [s, v, sc] : adj[u]) {
            int nt = (sc >= 1 ? 1 : 0) + solve_nt(v);
            int d = 1 + dp_depth[v];
            if (nt > best || (nt == best && d > bd)) {
                best = nt; bd = d;
                best_nxt[u] = v; best_piv[u] = s;
            }
        }
        dp_depth[u] = bd;
        return dp_nt[u] = best;
    };
    m.max_nontriv_steps = solve_nt(root);
    m.max_depth = dp_depth[root];

    // Reconstruct path and count vertex oscillations
    int cur = root;
    m.best_path.push_back(states[cur]);
    uint32_t ever_v1 = states[cur], ever_v2 = (((1u << D.n) - 1u) ^ states[cur]);
    uint32_t went_12 = 0, went_21 = 0, osc = 0;
    while (best_nxt[cur] != -1) {
        uint32_t prev = states[cur];
        m.best_pivots.push_back(best_piv[cur]);
        cur = best_nxt[cur];
        uint32_t nxt = states[cur];
        m.best_path.push_back(nxt);
        uint32_t m12 = prev & ~nxt;
        uint32_t m21 = ~prev & nxt;
        osc |= (m12 & went_21) | (m21 & went_12);
        went_12 |= m12;
        went_21 |= m21;
    }
    m.max_oscillations = __builtin_popcount(osc);
    return m;
}

Digraph gen_random_2dicol(int n, int n1, double p_in, double p_cross, bool oriented, mt19937& rng) {
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int att = 0; att < 100; att++) {
        Digraph D(n);
        for (int i = 0; i < n1; i++)
            for (int j = i + 1; j < n1; j++)
                if (U(rng) < p_in) D.add_arc(i, j);
        for (int i = n1; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (U(rng) < p_in) D.add_arc(i, j);
        for (int i = 0; i < n1; i++) {
            for (int j = n1; j < n; j++) {
                if (oriented) {
                    double r = U(rng);
                    if (r < p_cross * 0.5) D.add_arc(i, j);
                    else if (r < p_cross) D.add_arc(j, i);
                } else {
                    if (U(rng) < p_cross) D.add_arc(i, j);
                    if (U(rng) < p_cross) D.add_arc(j, i);
                }
            }
        }
        for (int i = 0; i < n1; i++) {
            if ((D.in[i] & (((1u << n) - 1u) ^ ((1u << n1) - 1u))) == 0) {
                int j = n1 + (rng() % (n - n1));
                if (oriented && D.has_arc(i, j)) D.rem_arc(i, j);
                D.add_arc(j, i);
            }
        }
        for (int j = n1; j < n; j++) {
            if (D.in[j] == 0) {
                int i = rng() % n1;
                if (oriented && D.has_arc(j, i)) D.rem_arc(j, i);
                D.add_arc(i, j);
            }
        }
        if (D.is_sf()) return D;
    }
    return Digraph(n);
}

void print_digraph(const Digraph& D, uint32_t start_V1) {
    cout << "n=" << D.n << " start_V1=" << start_V1 << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (D.has_arc(u, v)) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << u << "," << v << ")";
            }
    cout << "]\n";
}

int main() {
    mt19937 rng(202612051);
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    };

    long long evals = 0;
    int cyc_nogrow = 0, cyc_grow = 0;
    int best_nt = 0, best_osc = 0, best_depth = 0;
    Digraph best_nt_D, best_osc_D;
    uint32_t best_nt_V1 = 0, best_osc_V1 = 0;
    Metrics best_nt_m, best_osc_m;

    vector<int> ns = {6, 7, 8, 9, 10, 11, 12, 14, 16, 18};

    for (int round = 0; elapsed() < 16.0; round++) {
        int n = ns[round % ns.size()];
        bool oriented = (round % 2 == 0);
        bool test_grow = (round % 5 == 4);
        int n1 = max(2, n / 2);
        double pin = 0.15 + 0.35 * ((round % 3) / 2.0);
        double pcr = 0.15 + 0.25 * (((round / 3) % 3) / 2.0);

        Digraph D = gen_random_2dicol(n, n1, pin, pcr, oriented, rng);
        uint32_t V1 = D.project_to_cic((1u << n1) - 1u);

        auto score = [&](const Metrics& m) -> int {
            if (m.has_cycle) return 10000000;
            return m.max_oscillations * 5000 + m.max_nontriv_steps * 2000 + m.max_depth * 300 + min(m.states, 200) * 5;
        };

        Metrics cur_m = analyze(D, V1, test_grow, 400);
        int cur_sc = score(cur_m);
        evals++;

        for (int iter = 0; iter < 1500 && elapsed() < 16.0; iter++) {
            Digraph D2 = D;
            int flips = 1 + (rng() % 2);
            for (int f = 0; f < flips; f++) {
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
            }
            if (!D2.is_sf()) continue;
            uint32_t nV1 = D2.project_to_cic(V1);
            if (nV1 == 0 || nV1 == ((1u << n) - 1u)) continue;

            Metrics r2 = analyze(D2, nV1, test_grow, 400);
            evals++;
            int sc2 = score(r2);

            if (r2.has_cycle) {
                if (test_grow) {
                    cyc_grow++;
                    if (cyc_grow <= 3) {
                        cout << "!!! CYCLE FOUND (WITH GROW, oriented=" << oriented << ", n=" << n << ") !!!\n";
                        print_digraph(D2, nV1);
                        cout << "Cycle len=" << r2.cycle_states.size() << ": ";
                        for (size_t i = 0; i < r2.cycle_states.size(); i++)
                            cout << "(" << r2.cycle_states[i] << ",p=" << r2.cycle_pivots[i] << ") ";
                        cout << "\n";
                    }
                } else {
                    cyc_nogrow++;
                    if (cyc_nogrow <= 5) {
                        cout << "!!! CYCLE FOUND (NO GROW, oriented=" << oriented << ", n=" << n << ") !!!\n";
                        print_digraph(D2, nV1);
                        cout << "Cycle len=" << r2.cycle_states.size() << ": ";
                        for (size_t i = 0; i < r2.cycle_states.size(); i++)
                            cout << "(" << r2.cycle_states[i] << ",p=" << r2.cycle_pivots[i] << ") ";
                        cout << "\n";
                    }
                }
                break;
            }

            if (!test_grow) {
                if (r2.max_nontriv_steps > best_nt) {
                    best_nt = r2.max_nontriv_steps;
                    best_nt_D = D2; best_nt_V1 = nV1; best_nt_m = r2;
                }
                if (r2.max_oscillations > best_osc) {
                    best_osc = r2.max_oscillations;
                    best_osc_D = D2; best_osc_V1 = nV1; best_osc_m = r2;
                }
                if (r2.max_depth > best_depth) best_depth = r2.max_depth;
            }

            double temp = max(100.0, 4000.0 * (1.0 - iter / 1500.0));
            if (sc2 >= cur_sc || exp((sc2 - cur_sc) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2; V1 = nV1; cur_m = r2; cur_sc = sc2;
            }
        }
    }

    cout << "=== Summary after " << evals << " SA evals in " << elapsed() << "s ===\n";
    cout << "Cycles (NO GROW): " << cyc_nogrow << "\n";
    cout << "Cycles (WITH GROW): " << cyc_grow << "\n";
    cout << "Max nontriv steps (NO GROW): " << best_nt << "\n";
    cout << "Max oscillating vertices (NO GROW): " << best_osc << "\n";
    cout << "Max DAG depth (NO GROW): " << best_depth << "\n";

    if (best_osc > 0) {
        cout << "\n--- Best Oscillation Witness (NO GROW) ---\n";
        print_digraph(best_osc_D, best_osc_V1);
        for (size_t i = 0; i < best_osc_m.best_path.size(); i++) {
            uint32_t v1 = best_osc_m.best_path[i];
            cout << "  t=" << i << " V1=" << v1 << " |V1|=" << __builtin_popcount(v1);
            if (i < best_osc_m.best_pivots.size()) cout << " -> piv=" << best_osc_m.best_pivots[i];
            cout << "\n";
        }
    }
    if (best_nt > 0) {
        cout << "\n--- Best Non-Trivial Steps Witness (NO GROW) ---\n";
        print_digraph(best_nt_D, best_nt_V1);
        for (size_t i = 0; i < best_nt_m.best_path.size(); i++) {
            uint32_t v1 = best_nt_m.best_path[i];
            cout << "  t=" << i << " V1=" << v1 << " |V1|=" << __builtin_popcount(v1);
            if (i < best_nt_m.best_pivots.size()) cout << " -> piv=" << best_nt_m.best_pivots[i];
            cout << "\n";
        }
    }
    return 0;
}
