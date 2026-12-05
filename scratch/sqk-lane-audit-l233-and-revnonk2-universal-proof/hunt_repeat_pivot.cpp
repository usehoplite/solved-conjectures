#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    Digraph(int n_ = 0) : n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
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

struct Probe {
    bool has_repeat_pivot = false;
    bool has_cycle = false;
    int max_v212 = 0; // count of pivots that later return to V2
    int max_v212_in_X = 0; // count of pivots that later return to V2 AND enter X
    int max_v212_in_K2 = 0; // count of pivots that later return to V2 AND enter K2
    int max_depth = 0;
    vector<uint32_t> witness_states;
    vector<int> witness_pivots;
};

// DFS on transition graph tracking used_pivots along path (capped to avoid blowup)
Probe probe_walks(const Digraph& D, uint32_t start_V1) {
    Probe p;
    uint32_t all = (1u << D.n) - 1u;
    int node_budget = 400;
    vector<uint32_t> cur_states;
    vector<int> cur_pivs;
    unordered_set<uint32_t> on_stack;

    function<void(uint32_t, uint32_t, int)> dfs = [&](uint32_t V1, uint32_t used_pivs, int depth) {
        if (node_budget-- <= 0 || p.has_repeat_pivot || p.has_cycle) return;
        cur_states.push_back(V1);
        on_stack.insert(V1);
        if (depth > p.max_depth) p.max_depth = depth;

        uint32_t V2 = all ^ V1;
        uint32_t returned = used_pivs & V2;
        if (returned) {
            int c = __builtin_popcount(returned);
            if (c > p.max_v212) p.max_v212 = c;
            uint32_t X = V2 & ~D.nplus_set(V1);
            uint32_t K2 = D.dag_kernel(V2);
            int cx = __builtin_popcount(returned & X);
            int ck = __builtin_popcount(returned & K2);
            if (cx > p.max_v212_in_X) p.max_v212_in_X = cx;
            if (ck > p.max_v212_in_K2) p.max_v212_in_K2 = ck;
        }

        uint32_t B = D.bad_set(V1);
        if (B & used_pivs) {
            p.has_repeat_pivot = true;
            p.witness_states = cur_states;
            p.witness_pivots = cur_pivs;
            p.witness_pivots.push_back(__builtin_ctz(B & used_pivs));
            on_stack.erase(V1);
            cur_states.pop_back();
            return;
        }
        uint32_t tmp = B;
        while (tmp) {
            int s = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t nV1 = D.block_swap(V1, s);
            if (on_stack.count(nV1)) {
                p.has_cycle = true;
                p.witness_states = cur_states;
                p.witness_pivots = cur_pivs;
                p.witness_pivots.push_back(s);
                on_stack.erase(V1);
                cur_states.pop_back();
                return;
            }
            cur_pivs.push_back(s);
            dfs(nV1, used_pivs | (1u << s), depth + 1);
            cur_pivs.pop_back();
            if (p.has_repeat_pivot || p.has_cycle || node_budget <= 0) break;
        }
        on_stack.erase(V1);
        cur_states.pop_back();
    };
    dfs(start_V1, 0, 0);
    return p;
}

Digraph gen_rand(int n, int n1, bool oriented, mt19937& rng) {
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int att = 0; att < 100; att++) {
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
                    if (r < 0.2) D.add_arc(i, j);
                    else if (r < 0.4) D.add_arc(j, i);
                } else {
                    if (U(rng) < 0.25) D.add_arc(i, j);
                    if (U(rng) < 0.25) D.add_arc(j, i);
                }
            }
        for (int i = 0; i < n1; i++)
            if ((D.in[i] & (((1u << n) - 1u) ^ ((1u << n1) - 1u))) == 0) {
                int j = n1 + (rng() % (n - n1));
                if (oriented && D.has_arc(i, j)) D.rem_arc(i, j);
                D.add_arc(j, i);
            }
        for (int j = n1; j < n; j++)
            if (D.in[j] == 0) {
                int i = rng() % n1;
                if (oriented && D.has_arc(j, i)) D.rem_arc(j, i);
                D.add_arc(i, j);
            }
        if (D.is_sf()) return D;
    }
    return Digraph(n);
}

void print_digraph(const Digraph& D, uint32_t V1) {
    cout << "n=" << D.n << " start_V1=" << V1 << " arcs=[";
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
    mt19937 rng(202612054);
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    long long evals = 0, repeats = 0, cycs = 0;
    int max_x = 0, max_k2 = 0, max_ret = 0, max_d = 0;
    vector<int> ns = {6, 7, 8, 9, 10, 11, 12, 14, 16};

    for (int round = 0; elapsed() < 12.0; round++) {
        int n = ns[round % ns.size()];
        bool oriented = (round % 2 == 0);
        int n1 = n / 2;
        Digraph D = gen_rand(n, n1, oriented, rng);
        uint32_t V1 = D.project_to_cic((1u << n1) - 1u);
        if (V1 == 0 || V1 == ((1u << n) - 1u)) continue;

        auto score = [&](const Probe& p) -> int {
            if (p.has_cycle) return 100000000;
            if (p.has_repeat_pivot) return 10000000;
            return p.max_v212_in_X * 50000 + p.max_v212_in_K2 * 20000 + p.max_v212 * 5000 + p.max_depth * 300;
        };
        Probe cur_p = probe_walks(D, V1);
        int cur_sc = score(cur_p);
        evals++;

        for (int iter = 0; iter < 1200 && elapsed() < 12.0; iter++) {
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
            if (!D2.is_sf()) continue;
            uint32_t nV1 = D2.project_to_cic(V1);
            if (nV1 == 0 || nV1 == ((1u << n) - 1u)) continue;

            Probe r2 = probe_walks(D2, nV1);
            evals++;
            if (r2.max_v212 > max_ret) max_ret = r2.max_v212;
            if (r2.max_v212_in_X > max_x) max_x = r2.max_v212_in_X;
            if (r2.max_v212_in_K2 > max_k2) max_k2 = r2.max_v212_in_K2;
            if (r2.max_depth > max_d) max_d = r2.max_depth;

            if (r2.has_cycle) { cycs++; cout << "!!! CYCLE FOUND !!!\n"; print_digraph(D2, nV1); break; }
            if (r2.has_repeat_pivot) {
                repeats++;
                if (repeats <= 3) {
                    cout << "!!! REPEAT PIVOT FOUND (oriented=" << oriented << ", n=" << n << ") !!!\n";
                    print_digraph(D2, nV1);
                    for (size_t i = 0; i < r2.witness_states.size(); i++)
                        cout << "  t=" << i << " V1=" << r2.witness_states[i] << " -> piv=" << r2.witness_pivots[i] << "\n";
                }
                break;
            }

            int sc2 = score(r2);
            double temp = max(200.0, 10000.0 * (1.0 - iter / 1200.0));
            if (sc2 >= cur_sc || exp((sc2 - cur_sc) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2; V1 = nV1; cur_p = r2; cur_sc = sc2;
            }
        }
    }
    cout << "=== Repeat-Pivot SA Summary (" << evals << " evals in " << elapsed() << "s) ===\n";
    cout << "Cycles: " << cycs << "\n";
    cout << "Repeat pivots: " << repeats << "\n";
    cout << "Max returned pivots (V2->V1->V2): " << max_ret << "\n";
    cout << "Max returned pivots in X: " << max_x << "\n";
    cout << "Max returned pivots in K2: " << max_k2 << "\n";
    cout << "Max depth: " << max_d << "\n";
    return 0;
}
