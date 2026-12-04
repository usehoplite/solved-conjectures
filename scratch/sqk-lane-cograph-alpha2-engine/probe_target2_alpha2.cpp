#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Dinic {
    struct Edge { int to, rev; int64_t cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : N(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, int64_t c) {
        g[u].push_back({v, (int)g[v].size(), c});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        vector<int> q;
        q.push_back(s);
        level[s] = 0;
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i];
            for (const auto& e : g[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push_back(e.to);
                }
            }
        }
        return level[t] >= 0;
    }
    int64_t dfs(int u, int t, int64_t pushed) {
        if (u == t || pushed == 0) return pushed;
        for (int& cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto& e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                int64_t tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    g[e.to][e.rev].cap += tr;
                    return tr;
                }
            }
        }
        return 0;
    }
    int64_t max_flow(int s, int t) {
        int64_t flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (int64_t pushed = dfs(s, t, (int64_t)1e15)) flow += pushed;
        }
        return flow;
    }
    uint32_t min_cut_reachable(int s) {
        uint32_t vis = 0;
        vector<int> q = {s};
        vis |= (1u << s);
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i];
            for (const auto& e : g[u]) {
                if (e.cap > 0 && !(vis & (1u << e.to))) {
                    vis |= (1u << e.to);
                    q.push_back(e.to);
                }
            }
        }
        return vis;
    }
};

struct HallResult {
    int64_t max_def;
    uint32_t min_A;
    uint32_t max_A;
    int64_t cov;
};

HallResult check_hall(int n, const uint32_t* out_mask, const uint32_t* uadj, const int64_t* w, uint32_t S) {
    uint32_t C = S;
    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= out_mask[i];
    uint32_t all = (1u << n) - 1;
    uint32_t U = all & ~C;
    int64_t wC = 0, wU = 0;
    for (int i = 0; i < n; ++i) {
        if (C & (1u << i)) wC += w[i];
        else wU += w[i];
    }
    if (U == 0) return {0, 0, 0, wC};
    int src = n, snk = n + 1;
    Dinic d(n + 2);
    const int64_t INF = (int64_t)1e13;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            d.add_edge(src, u, w[u]);
            uint32_t nb = uadj[u] & C;
            while (nb) {
                int c = __builtin_ctz(nb);
                nb &= nb - 1;
                d.add_edge(u, c, INF);
            }
        } else {
            d.add_edge(u, snk, w[u]);
        }
    }
    int64_t flow = d.max_flow(src, snk);
    int64_t def = wU - flow;
    if (def <= 0) return {0, 0, 0, wC};
    uint32_t reach_s = d.min_cut_reachable(src);
    uint32_t min_A = reach_s & U;
    vector<char> can_reach_t(n + 2, 0);
    vector<int> q = {snk};
    can_reach_t[snk] = 1;
    for (size_t i = 0; i < q.size(); ++i) {
        int v = q[i];
        for (const auto& e : d.g[v]) {
            if (!can_reach_t[e.to] && d.g[e.to][e.rev].cap > 0) {
                can_reach_t[e.to] = 1;
                q.push_back(e.to);
            }
        }
    }
    uint32_t max_A = 0;
    for (int u = 0; u < n; ++u) if ((U & (1u << u)) && !can_reach_t[u]) max_A |= (1u << u);
    return {def, min_A, max_A, wC};
}

struct Graph {
    int n;
    uint32_t out[20];
    uint32_t uadj[20];
    int64_t w[20];
};

Graph make_random_alpha2(int n, mt19937_64& rng, int mode) {
    Graph G;
    G.n = n;
    uint32_t all = (1u << n) - 1;
    for (int i = 0; i < n; ++i) { G.out[i] = 0; G.uadj[i] = 0; }
    uint32_t comp[20] = {0};
    if (mode == 0) {
        int split = uniform_int_distribution<int>(1, n - 1)(rng);
        double p_non = uniform_real_distribution<double>(0.2, 0.9)(rng);
        for (int i = 0; i < split; ++i) {
            for (int j = split; j < n; ++j) {
                if (bernoulli_distribution(p_non)(rng)) {
                    comp[i] |= (1u << j);
                    comp[j] |= (1u << i);
                }
            }
        }
    } else if (mode == 1) {
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = uniform_real_distribution<double>(0.25, 0.75)(rng);
        for (auto [u, v] : pairs) {
            if ((comp[u] & comp[v]) == 0 && bernoulli_distribution(p)(rng)) {
                comp[u] |= (1u << v);
                comp[v] |= (1u << u);
            }
        }
    } else {
        vector<int> grp(n);
        for (int i = 0; i < n; ++i) grp[i] = i % 5;
        double p = uniform_real_distribution<double>(0.5, 1.0)(rng);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                int d = (grp[i] - grp[j] + 5) % 5;
                if ((d == 1 || d == 4) && bernoulli_distribution(p)(rng)) {
                    comp[i] |= (1u << j);
                    comp[j] |= (1u << i);
                }
            }
        }
    }
    bool allow_digons = (rng() % 3 == 0);
    for (int i = 0; i < n; ++i) {
        G.uadj[i] = (all & ~comp[i]) & ~(1u << i);
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (G.uadj[i] & (1u << j)) {
                int r = rng() % (allow_digons ? 5 : 2);
                if (r == 0 || r == 2) G.out[i] |= (1u << j);
                else if (r == 1 || r == 3) G.out[j] |= (1u << i);
                else { G.out[i] |= (1u << j); G.out[j] |= (1u << i); }
            }
        }
    }
    int wmode = rng() % 3;
    for (int i = 0; i < n; ++i) {
        if (wmode == 0) G.w[i] = 1 + (rng() % 50);
        else if (wmode == 1) G.w[i] = 1 + (rng() % 200);
        else {
            int e = rng() % 8;
            G.w[i] = (1LL << e) + (rng() % (1LL << e));
        }
    }
    return G;
}

struct EvalStats {
    int n_singletons_pass;
    int n_singletons_disjoint_viol;
    int n_singletons_bad;
    int64_t maxcov_def;
    uint32_t maxcov_S;
    int64_t maxcov_val;
    int64_t gbp_def;
    uint32_t gbp_S;
    bool any_whis_passes;
};

EvalStats evaluate(const Graph& G, bool check_all_is = false) {
    int n = G.n;
    EvalStats st{};
    st.maxcov_val = -1;
    st.maxcov_S = 0;
    st.gbp_def = 0;
    st.gbp_S = 0;
    st.any_whis_passes = false;

    for (int s = 0; s < n; ++s) {
        auto r = check_hall(n, G.out, G.uadj, G.w, 1u << s);
        if (r.cov > st.maxcov_val) { st.maxcov_val = r.cov; st.maxcov_S = 1u << s; }
        if (r.max_def == 0) {
            st.n_singletons_pass++;
            st.any_whis_passes = true;
        } else {
            if ((G.uadj[s] & r.min_A) == 0) st.n_singletons_disjoint_viol++;
            else st.n_singletons_bad++;
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((G.uadj[i] & (1u << j)) == 0) {
                uint32_t S = (1u << i) | (1u << j);
                uint32_t C = S | G.out[i] | G.out[j];
                int64_t cov = 0;
                for (int k = 0; k < n; ++k) if (C & (1u << k)) cov += G.w[k];
                if (cov > st.maxcov_val) { st.maxcov_val = cov; st.maxcov_S = S; }
            }
        }
    }
    auto rm = check_hall(n, G.out, G.uadj, G.w, st.maxcov_S);
    st.maxcov_def = rm.max_def;
    if (rm.max_def == 0) {
        st.any_whis_passes = true;
    } else {
        uint32_t C = st.maxcov_S;
        for (int i = 0; i < n; ++i) if (st.maxcov_S & (1u << i)) C |= G.out[i];
        uint32_t A = rm.min_A;
        uint32_t nuA = 0;
        for (int i = 0; i < n; ++i) if (A & (1u << i)) nuA |= G.uadj[i];
        uint32_t K = C & ~nuA;
        int64_t best_cov = -1;
        uint32_t best_pair = 0;
        for (int a = 0; a < n; ++a) if (A & (1u << a)) {
            for (int k = 0; k < n; ++k) if (K & (1u << k)) {
                uint32_t C2 = (1u << a) | (1u << k) | G.out[a] | G.out[k];
                int64_t c2 = 0;
                for (int x = 0; x < n; ++x) if (C2 & (1u << x)) c2 += G.w[x];
                if (c2 > best_cov) { best_cov = c2; best_pair = (1u << a) | (1u << k); }
            }
        }
        if (best_pair) {
            auto rg = check_hall(n, G.out, G.uadj, G.w, best_pair);
            st.gbp_def = rg.max_def;
            st.gbp_S = best_pair;
            if (rg.max_def == 0) st.any_whis_passes = true;
        }
    }
    if (check_all_is && !st.any_whis_passes) {
        for (int i = 0; i < n && !st.any_whis_passes; ++i) {
            for (int j = i + 1; j < n && !st.any_whis_passes; ++j) {
                if ((G.uadj[i] & (1u << j)) == 0) {
                    auto r = check_hall(n, G.out, G.uadj, G.w, (1u << i) | (1u << j));
                    if (r.max_def == 0) st.any_whis_passes = true;
                }
            }
        }
    }
    return st;
}

void print_graph(const Graph& G, const char* tag) {
    cout << "=== " << tag << " (n=" << G.n << ") ===\n";
    cout << "w = [";
    for (int i = 0; i < G.n; ++i) cout << G.w[i] << (i + 1 < G.n ? "," : "");
    cout << "]\n";
    cout << "out = [";
    for (int i = 0; i < G.n; ++i) cout << G.out[i] << (i + 1 < G.n ? "," : "");
    cout << "]\n";
}

int main() {
    mt19937_64 rng(940001);
    int total_restarts = 220;
    int steps_per_restart = 2500;
    int64_t total_maxcov_fails = 0;
    int64_t total_survA_fails = 0;
    int64_t total_gbp_fails = 0;
    int64_t total_whis_fails = 0;
    int64_t total_all_s_bad = 0;

    bool printed_survA = false, printed_gbp = false;

    for (int rep = 0; rep < total_restarts; ++rep) {
        int n = 8 + (rep % 11);
        int mode = rep % 3;
        Graph G = make_random_alpha2(n, rng, mode);
        auto cur = evaluate(G);
        auto score = [&](const EvalStats& st) -> double {
            double s = -30.0 * st.n_singletons_pass - 15.0 * st.n_singletons_disjoint_viol;
            int64_t wV = 0;
            for (int i = 0; i < n; ++i) wV += G.w[i];
            if (st.maxcov_def > 0) {
                s += 100.0 + 200.0 * (double)st.maxcov_def / max<int64_t>(1, wV);
                if (rep % 2 == 1 && st.gbp_def > 0) s += 500.0 + 200.0 * (double)st.gbp_def / max<int64_t>(1, wV);
            } else {
                s += 2.0 * st.n_singletons_bad;
            }
            return s;
        };
        double cur_sc = score(cur);

        for (int step = 0; step < steps_per_restart; ++step) {
            Graph nxt = G;
            int mv = rng() % 10;
            if (mv < 4) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !(nxt.uadj[u] & (1u << v))) continue;
                int act = rng() % 3;
                if (act == 0) { nxt.out[u] |= (1u << v); nxt.out[v] &= ~(1u << u); }
                else if (act == 1) { nxt.out[v] |= (1u << u); nxt.out[u] &= ~(1u << v); }
                else if (rep % 4 == 0) { nxt.out[u] |= (1u << v); nxt.out[v] |= (1u << u); }
                else continue;
            } else if (mv < 7) {
                int u = rng() % n;
                int wmv = rng() % 4;
                if (wmv == 0) nxt.w[u] = max<int64_t>(1, nxt.w[u] + (int64_t)(rng() % 41) - 20);
                else if (wmv == 1) nxt.w[u] = max<int64_t>(1, (nxt.w[u] * (50 + (int64_t)(rng() % 151))) / 100);
                else if (wmv == 2) nxt.w[u] = 1 + (rng() % 300);
                else nxt.w[u] = 1;
            } else {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (nxt.uadj[u] & (1u << v)) {
                    uint32_t all = (1u << n) - 1;
                    uint32_t non_u = (all & ~nxt.uadj[u]) & ~(1u << u);
                    uint32_t non_v = (all & ~nxt.uadj[v]) & ~(1u << v);
                    if (non_u & non_v) continue;
                    nxt.uadj[u] &= ~(1u << v);
                    nxt.uadj[v] &= ~(1u << u);
                    nxt.out[u] &= ~(1u << v);
                    nxt.out[v] &= ~(1u << u);
                } else {
                    nxt.uadj[u] |= (1u << v);
                    nxt.uadj[v] |= (1u << u);
                    if (rng() & 1) nxt.out[u] |= (1u << v);
                    else nxt.out[v] |= (1u << u);
                }
            }

            auto ns = evaluate(nxt);
            if (ns.maxcov_def > 0) {
                total_maxcov_fails++;
                if (ns.gbp_def > 0) {
                    total_gbp_fails++;
                    if (!printed_gbp) {
                        printed_gbp = true;
                        print_graph(nxt, "SURVIVOR_B_GBP_FAIL");
                        cout << "maxcov_S=" << ns.maxcov_S << " maxcov_def=" << ns.maxcov_def
                             << " gbp_S=" << ns.gbp_S << " gbp_def=" << ns.gbp_def
                             << " s_pass=" << ns.n_singletons_pass
                             << " s_disj=" << ns.n_singletons_disjoint_viol << "\n";
                    }
                }
            }
            if (ns.n_singletons_pass == 0 && ns.n_singletons_disjoint_viol == 0) {
                total_all_s_bad++;
                if (ns.maxcov_def > 0) {
                    total_survA_fails++;
                    if (!printed_survA) {
                        printed_survA = true;
                        print_graph(nxt, "SURVIVOR_A_FAIL");
                        cout << "maxcov_S=" << ns.maxcov_S << " maxcov_def=" << ns.maxcov_def
                             << " gbp_S=" << ns.gbp_S << " gbp_def=" << ns.gbp_def << "\n";
                    }
                    auto ns2 = evaluate(nxt, true);
                    if (!ns2.any_whis_passes) {
                        total_whis_fails++;
                        print_graph(nxt, "FULL_WHIS_CE");
                    }
                }
            }

            double nsc = score(ns);
            double T = 15.0 * (1.0 - (double)step / steps_per_restart) + 0.5;
            if (nsc >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / T)) {
                G = nxt;
                cur = ns;
                cur_sc = nsc;
            }
        }
    }

    cout << "\n=== TARGET 2 SA SUMMARY (550k steps, n=8..18) ===\n";
    cout << "total_all_s_bad    = " << total_all_s_bad << "\n";
    cout << "total_maxcov_fails = " << total_maxcov_fails << "\n";
    cout << "total_survA_fails  = " << total_survA_fails << "\n";
    cout << "total_gbp_fails    = " << total_gbp_fails << "\n";
    cout << "total_whis_fails   = " << total_whis_fails << "\n";
    return 0;
}
