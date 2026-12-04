#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 14;

struct Digraph {
    int n;
    uint32_t out[MAXN];
    uint32_t in[MAXN];
};

bool is_sf(const Digraph& g) {
    for (int i = 0; i < g.n; ++i) if (g.in[i] == 0) return false;
    return true;
}

void enum_qks(const Digraph& g, int idx, uint32_t cur, uint32_t forbid, vector<uint32_t>& qks) {
    if (idx == g.n) {
        if (cur == 0) return;
        uint32_t r1 = cur, t = cur;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r1 |= g.out[u]; }
        uint32_t r2 = r1; t = r1 & ~cur;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r2 |= g.out[u]; }
        if (r2 == ((1u << g.n) - 1)) qks.push_back(cur);
        return;
    }
    enum_qks(g, idx + 1, cur, forbid, qks);
    if (!((forbid >> idx) & 1)) {
        enum_qks(g, idx + 1, cur | (1u << idx), forbid | g.out[idx] | g.in[idx] | (1u << idx), qks);
    }
}

// Count disjoint QK pairs (returns {disjoint_pairs, total_qks})
pair<int,int> count_disjoint_pairs(const Digraph& g) {
    vector<uint32_t> qks;
    enum_qks(g, 0, 0, 0, qks);
    int m = qks.size();
    int dp = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0) dp++;
    return {dp, m};
}

int compute_alpha(const Digraph& g) {
    int best = 0;
    function<void(int, int, uint32_t)> dfs = [&](int idx, int sz, uint32_t forb) {
        if (sz + (g.n - idx) <= best) return;
        if (idx == g.n) { best = max(best, sz); return; }
        if (!((forb >> idx) & 1))
            dfs(idx + 1, sz + 1, forb | g.out[idx] | g.in[idx] | (1u << idx));
        dfs(idx + 1, sz, forb);
    };
    dfs(0, 0, 0);
    return best;
}

void print_graph(const string& tag, const Digraph& g, pair<int,int> res) {
    cout << tag << " n=" << g.n << " disj_pairs=" << res.first << " total_qks=" << res.second << " arcs=[";
    bool first = true;
    for (int i = 0; i < g.n; ++i)
        for (int j = 0; j < g.n; ++j)
            if ((g.out[i] >> j) & 1) { cout << (first ? "" : ",") << "(" << i << "," << j << ")"; first = false; }
    cout << "]\n";
}

void run_sa(const string& mode, int sec_budget, uint64_t seed) {
    mt19937_64 rng(seed);
    auto t0 = chrono::steady_clock::now();
    int best_dp = 1e9, restarts = 0, evals = 0;
    Digraph best_g{}; pair<int,int> best_res{1e9, 0};

    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < sec_budget) {
        restarts++;
        int n = (mode == "a3") ? (6 + (restarts % 6)) : (5 + (restarts % 8)); // a3: 6..11, d2: 5..12
        Digraph g{}; g.n = n;
        if (mode == "dminus2") {
            for (int v = 0; v < n; ++v) {
                int u1 = (v + n - 1) % n;
                g.in[v] |= 1u << u1; g.out[u1] |= 1u << v;
                if (rng() % 2) {
                    int u2 = rng() % n;
                    if (u2 != v && u2 != u1) { g.in[v] |= 1u << u2; g.out[u2] |= 1u << v; }
                }
            }
        } else if (mode == "dplus2") {
            for (int v = 0; v < n; ++v) {
                int u = (v + 1) % n;
                g.out[v] |= 1u << u; g.in[u] |= 1u << v;
            }
            for (int v = 0; v < n; ++v) {
                if (rng() % 2) {
                    int u = rng() % n;
                    if (u != v && !((g.out[v] >> u) & 1)) { g.out[v] |= 1u << u; g.in[u] |= 1u << v; }
                }
            }
        } else {
            // a3: 3 cliques
            int part[MAXN];
            for (int i = 0; i < n; ++i) part[i] = i % 3;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (part[i] == part[j] || (rng() % 100) < 35) {
                        if (rng() & 1) { g.out[i] |= 1u<<j; g.in[j] |= 1u<<i; }
                        else { g.out[j] |= 1u<<i; g.in[i] |= 1u<<j; }
                    }
            if (!is_sf(g) || compute_alpha(g) > 3) continue;
        }

        auto cur = count_disjoint_pairs(g); evals++;
        if (cur.first < best_dp) { best_dp = cur.first; best_g = g; best_res = cur; }
        if (best_dp == 0) break;

        for (int step = 0; step < 600; ++step) {
            Digraph ng = g;
            if (mode == "dminus2") {
                int v = rng() % n;
                int op = rng() % 3;
                int deg = __builtin_popcount(ng.in[v]);
                if (op == 0 && deg == 1) {
                    int u = rng() % n;
                    if (u == v || ((ng.in[v] >> u) & 1)) continue;
                    ng.in[v] |= 1u << u; ng.out[u] |= 1u << v;
                } else if (op == 1 && deg == 2) {
                    int u1 = __builtin_ctz(ng.in[v]);
                    int u2 = __builtin_ctz(ng.in[v] ^ (1u << u1));
                    int rem_u = (rng() & 1) ? u1 : u2;
                    ng.in[v] &= ~(1u << rem_u); ng.out[rem_u] &= ~(1u << v);
                } else {
                    // rewire one in-arc of v
                    int u1 = __builtin_ctz(ng.in[v]);
                    int rem_u = (deg == 2 && (rng() & 1)) ? __builtin_ctz(ng.in[v] ^ (1u << u1)) : u1;
                    int nu = rng() % n;
                    if (nu == v || ((ng.in[v] >> nu) & 1)) continue;
                    ng.in[v] &= ~(1u << rem_u); ng.out[rem_u] &= ~(1u << v);
                    ng.in[v] |= (1u << nu); ng.out[nu] |= (1u << v);
                }
            } else if (mode == "dplus2") {
                int u = rng() % n;
                int op = rng() % 3;
                int deg = __builtin_popcount(ng.out[u]);
                if (op == 0 && deg < 2) {
                    int v = rng() % n;
                    if (v == u || ((ng.out[u] >> v) & 1)) continue;
                    ng.out[u] |= 1u << v; ng.in[v] |= 1u << u;
                } else if (op == 1 && deg > 0) {
                    int v1 = __builtin_ctz(ng.out[u]);
                    int rem_v = (deg == 2 && (rng() & 1)) ? __builtin_ctz(ng.out[u] ^ (1u << v1)) : v1;
                    if (__builtin_popcount(ng.in[rem_v]) <= 1) continue;
                    ng.out[u] &= ~(1u << rem_v); ng.in[rem_v] &= ~(1u << u);
                } else if (deg > 0) {
                    int v1 = __builtin_ctz(ng.out[u]);
                    int rem_v = (deg == 2 && (rng() & 1)) ? __builtin_ctz(ng.out[u] ^ (1u << v1)) : v1;
                    if (__builtin_popcount(ng.in[rem_v]) <= 1) continue;
                    int nv = rng() % n;
                    if (nv == u || ((ng.out[u] >> nv) & 1)) continue;
                    ng.out[u] &= ~(1u << rem_v); ng.in[rem_v] &= ~(1u << u);
                    ng.out[u] |= (1u << nv); ng.in[nv] |= (1u << u);
                }
            } else {
                int i = rng() % n, j = rng() % (n - 1);
                if (j >= i) j++;
                int st = (((ng.out[i] >> j) & 1) << 1) | ((ng.out[j] >> i) & 1);
                int nst = (st + 1 + (rng() % 3)) % 4;
                ng.out[i] &= ~(1u<<j); ng.in[j] &= ~(1u<<i);
                ng.out[j] &= ~(1u<<i); ng.in[i] &= ~(1u<<j);
                if (nst & 2) { ng.out[i] |= 1u<<j; ng.in[j] |= 1u<<i; }
                if (nst & 1) { ng.out[j] |= 1u<<i; ng.in[i] |= 1u<<j; }
                if (!is_sf(ng) || compute_alpha(ng) > 3) continue;
            }
            auto nxt = count_disjoint_pairs(ng); evals++;
            double temp = 1.5 * pow(0.05, (double)step / 600.0);
            if (nxt.first <= cur.first || exp((double)(cur.first - nxt.first) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                g = ng; cur = nxt;
                if (cur.first < best_dp) { best_dp = cur.first; best_g = g; best_res = cur; }
                if (best_dp == 0) break;
            }
        }
        if (best_dp == 0) break;
    }
    cout << "[" << mode << "] restarts=" << restarts << " evals=" << evals << " min_disj_pairs=" << best_dp << "\n";
    print_graph("BEST_" + mode, best_g, best_res);
}

int main() {
    run_sa("dminus2", 8, 10001);
    run_sa("dplus2", 8, 10002);
    run_sa("a3", 8, 10003);
    return 0;
}
