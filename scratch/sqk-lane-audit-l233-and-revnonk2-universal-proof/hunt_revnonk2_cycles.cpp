#include <bits/stdc++.h>
using namespace std;

// Bitmask digraph representation for n <= 24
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
    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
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
            uint32_t dom = nplus_set(V2);
            uint32_t uncov = V1 & ~dom;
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
        uint32_t srcX = dag_sources(X);
        return K2 & srcX;
    }
    uint32_t block_swap(uint32_t V1, int s) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        uint32_t S = 0;
        uint32_t tmp = V1;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((in[u] & V2) == (1u << s)) S |= (1u << u);
        }
        return (V1 ^ S) | (1u << s);
    }
    uint32_t batch_block_swap(uint32_t V1, uint32_t B) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        uint32_t V2_rem = V2 ^ B;
        uint32_t S = 0;
        uint32_t tmp = V1;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((in[u] & V2_rem) == 0) S |= (1u << u);
        }
        return (V1 ^ S) | B;
    }
};

struct ExploreResult {
    bool has_cycle = false;
    int max_depth = 0;
    int states_visited = 0;
    vector<uint32_t> cycle_states;
    vector<int> cycle_pivots;
    vector<uint32_t> deepest_path;
    vector<int> deepest_pivots;
};

ExploreResult explore_revnonk2(const Digraph& D, uint32_t start_V1, bool use_grow = false, int max_states = 5000) {
    ExploreResult res;
    if (use_grow) start_V1 = D.maximal_grow(start_V1);

    unordered_map<uint32_t, int> state_id;
    vector<uint32_t> id_to_state;
    vector<vector<pair<int, int>>> adj;

    auto get_id = [&](uint32_t st) -> int {
        auto it = state_id.find(st);
        if (it != state_id.end()) return it->second;
        int id = (int)id_to_state.size();
        state_id[st] = id;
        id_to_state.push_back(st);
        adj.emplace_back();
        return id;
    };

    int root = get_id(start_V1);
    queue<int> q;
    q.push(root);
    while (!q.empty() && (int)id_to_state.size() < max_states) {
        int u = q.front(); q.pop();
        uint32_t V1 = id_to_state[u];
        uint32_t B = D.bad_set(V1);
        uint32_t tmp = B;
        while (tmp) {
            int s = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t nV1 = D.block_swap(V1, s);
            if (use_grow) nV1 = D.maximal_grow(nV1);
            bool is_new = (state_id.find(nV1) == state_id.end());
            int v = get_id(nV1);
            adj[u].push_back({s, v});
            if (is_new && (int)id_to_state.size() < max_states) q.push(v);
        }
    }
    res.states_visited = (int)id_to_state.size();

    int m = (int)id_to_state.size();
    vector<int> color(m, 0);
    vector<int> par(m, -1), par_piv(m, -1);
    function<bool(int)> dfs = [&](int u) -> bool {
        color[u] = 1;
        for (auto [s, v] : adj[u]) {
            if (color[v] == 1) {
                res.has_cycle = true;
                vector<uint32_t> cyc;
                vector<int> pivs;
                cyc.push_back(id_to_state[v]);
                pivs.push_back(s);
                int cur = u;
                while (cur != v) {
                    cyc.push_back(id_to_state[cur]);
                    pivs.push_back(par_piv[cur]);
                    cur = par[cur];
                }
                reverse(cyc.begin(), cyc.end());
                reverse(pivs.begin(), pivs.end());
                res.cycle_states = cyc;
                res.cycle_pivots = pivs;
                return true;
            }
            if (color[v] == 0) {
                par[v] = u;
                par_piv[v] = s;
                if (dfs(v)) return true;
            }
        }
        color[u] = 2;
        return false;
    };
    dfs(root);

    if (!res.has_cycle) {
        vector<int> dp(m, -1), best_next(m, -1), best_piv(m, -1);
        function<int(int)> longest = [&](int u) -> int {
            if (dp[u] != -1) return dp[u];
            int best = 0;
            for (auto [s, v] : adj[u]) {
                int d = 1 + longest(v);
                if (d > best) {
                    best = d;
                    best_next[u] = v;
                    best_piv[u] = s;
                }
            }
            return dp[u] = best;
        };
        res.max_depth = longest(root);
        int cur = root;
        res.deepest_path.push_back(id_to_state[cur]);
        while (best_next[cur] != -1) {
            res.deepest_pivots.push_back(best_piv[cur]);
            cur = best_next[cur];
            res.deepest_path.push_back(id_to_state[cur]);
        }
    }
    return res;
}

Digraph gen_random_2dicol(int n, int n1, double p_in, double p_cross, bool oriented, mt19937& rng) {
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int attempt = 0; attempt < 200; attempt++) {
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
    for (int u = 0; u < D.n; u++) {
        for (int v = 0; v < D.n; v++) {
            if (D.has_arc(u, v)) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << u << "," << v << ")";
            }
        }
    }
    cout << "]\n";
}

int main() {
    mt19937 rng(20261205);

    auto start_time = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration<double>(chrono::steady_clock::now() - start_time).count();
    };

    cout << "=== Phase 1: SA Cycle-Hunter for revNonK2-Block-Swap (NO Grow) ===\n";
    int best_overall_depth = 0;
    Digraph best_D;
    uint32_t best_V1 = 0;
    ExploreResult best_res;
    bool found_cycle_nogrow = false;
    bool found_cycle_grow = false;

    vector<int> ns = {6, 7, 8, 9, 10, 11, 12, 14, 16};
    long long total_evals = 0;
    long long total_cycles_nogrow = 0;
    long long total_cycles_grow = 0;

    for (int round = 0; round < 60 && elapsed() < 16.0; round++) {
        int n = ns[round % ns.size()];
        bool oriented = (round % 2 == 0);
        int n1 = max(2, n / 2 - 1 + (int)(rng() % 3));
        if (n1 >= n - 1) n1 = n / 2;

        Digraph D = gen_random_2dicol(n, n1, 0.35, 0.35, oriented, rng);
        uint32_t V1 = (1u << n1) - 1u;
        V1 = D.project_to_cic(V1);

        auto score_of = [&](const ExploreResult& r) -> int {
            if (r.has_cycle) return 1000000;
            return r.max_depth * 1000 + min(r.states_visited, 500) * 5;
        };

        ExploreResult cur_res = explore_revnonk2(D, V1, false, 1500);
        int cur_score = score_of(cur_res);
        total_evals++;

        if (cur_res.has_cycle && !found_cycle_nogrow) {
            found_cycle_nogrow = true;
            total_cycles_nogrow++;
            cout << "!!! CYCLE FOUND (NO GROW, oriented=" << oriented << ") !!!\n";
            print_digraph(D, V1);
            cout << "Cycle length: " << cur_res.cycle_states.size() << "\n";
            for (size_t i = 0; i < cur_res.cycle_states.size(); i++)
                cout << "  step " << i << ": V1=" << cur_res.cycle_states[i] << " pivot=" << cur_res.cycle_pivots[i] << "\n";
        }

        for (int iter = 0; iter < 1200 && elapsed() < 16.0; iter++) {
            Digraph D2 = D;
            int flips = 1 + (rng() % 2);
            for (int f = 0; f < flips; f++) {
                int u = rng() % n;
                int v = rng() % n;
                if (u == v) continue;
                bool u_in_1 = (V1 >> u) & 1u;
                bool v_in_1 = (V1 >> v) & 1u;
                if (u_in_1 == v_in_1) {
                    if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                    else {
                        D2.add_arc(u, v);
                        uint32_t part = u_in_1 ? V1 : (((1u << n) - 1u) ^ V1);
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

            ExploreResult r2 = explore_revnonk2(D2, nV1, false, 1500);
            total_evals++;
            int sc2 = score_of(r2);

            if (r2.has_cycle) {
                total_cycles_nogrow++;
                if (!found_cycle_nogrow) {
                    found_cycle_nogrow = true;
                    cout << "!!! CYCLE FOUND IN SA (NO GROW, oriented=" << oriented << ") !!!\n";
                    print_digraph(D2, nV1);
                    cout << "Cycle length: " << r2.cycle_states.size() << "\n";
                    for (size_t i = 0; i < r2.cycle_states.size(); i++)
                        cout << "  step " << i << ": V1=" << r2.cycle_states[i] << " pivot=" << r2.cycle_pivots[i] << "\n";
                }
            }

            if (r2.max_depth > best_overall_depth) {
                best_overall_depth = r2.max_depth;
                best_D = D2;
                best_V1 = nV1;
                best_res = r2;
            }

            double temp = max(50.0, 1500.0 * (1.0 - iter / 1200.0));
            if (sc2 >= cur_score || exp((sc2 - cur_score) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2;
                V1 = nV1;
                cur_res = r2;
                cur_score = sc2;
            }

            if (iter % 10 == 0 && !found_cycle_grow) {
                ExploreResult rg = explore_revnonk2(D2, nV1, true, 1500);
                if (rg.has_cycle) {
                    found_cycle_grow = true;
                    total_cycles_grow++;
                    cout << "!!! CYCLE FOUND (WITH GROW, oriented=" << oriented << ") !!!\n";
                    print_digraph(D2, nV1);
                    cout << "Grow Cycle length: " << rg.cycle_states.size() << "\n";
                    for (size_t i = 0; i < rg.cycle_states.size(); i++)
                        cout << "  step " << i << ": V1=" << rg.cycle_states[i] << " pivot=" << rg.cycle_pivots[i] << "\n";
                }
            }
        }
    }

    cout << "Total SA evals (no-grow): " << total_evals << " in " << elapsed() << "s\n";
    cout << "Cycles found (no-grow): " << total_cycles_nogrow << "\n";
    cout << "Cycles found (with-grow): " << total_cycles_grow << "\n";
    cout << "Best DAG depth (no-grow): " << best_overall_depth << "\n";
    if (best_overall_depth > 0) {
        print_digraph(best_D, best_V1);
        cout << "Deepest path (" << best_res.deepest_path.size() << " states):\n";
        uint32_t all = (1u << best_D.n) - 1u;
        for (size_t i = 0; i < best_res.deepest_path.size(); i++) {
            uint32_t v1 = best_res.deepest_path[i];
            uint32_t v2 = all ^ v1;
            uint32_t k2 = best_D.dag_kernel(v2);
            uint32_t X = v2 & ~best_D.nplus_set(v1);
            uint32_t bad = best_D.bad_set(v1);
            cout << "  t=" << i << " |V1|=" << __builtin_popcount(v1)
                 << " |K2|=" << __builtin_popcount(k2)
                 << " |X|=" << __builtin_popcount(X)
                 << " |bad|=" << __builtin_popcount(bad)
                 << " V1=" << v1;
            if (i < best_res.deepest_pivots.size()) cout << " -> piv=" << best_res.deepest_pivots[i];
            cout << "\n";
        }
    }
    return 0;
}
