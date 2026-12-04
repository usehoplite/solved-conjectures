#include <bits/stdc++.h>
using namespace std;

// Fast bitmask digraph (n <= 30)
struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    int col[32];
    int k;
    uint32_t all;

    void init(int N, int K) {
        n = N; k = K;
        all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) {
            out[i] = in[i] = adj[i] = 0;
            col[i] = i % k;
        }
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
        if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u)) {
            adj[u] &= ~(1u << v);
            adj[v] &= ~(1u << u);
        }
    }
    inline uint32_t N1(uint32_t S) const {
        uint32_t r = S;
        uint32_t x = S;
        while (x) {
            int u = __builtin_ctz(x);
            r |= out[u];
            x &= x - 1;
        }
        return r;
    }
    inline uint32_t N2(uint32_t S) const {
        return N1(N1(S));
    }
    inline bool is_qk(uint32_t S) const {
        return N2(S) == all;
    }
    bool is_bipartite(uint32_t M) const {
        if (__builtin_popcount(M) <= 2) return true;
        uint32_t c0 = 0, c1 = 0, vis = 0;
        uint32_t rem = M;
        while (rem) {
            int s = __builtin_ctz(rem);
            uint32_t q0 = (1u << s);
            c0 |= q0; vis |= q0;
            uint32_t frontier = q0;
            int side = 0;
            while (frontier) {
                uint32_t nxt = 0;
                uint32_t f = frontier;
                while (f) {
                    int u = __builtin_ctz(f);
                    nxt |= (adj[u] & M);
                    f &= f - 1;
                }
                if (side == 0) {
                    if (nxt & c0) return false;
                    uint32_t nw = nxt & ~vis;
                    c1 |= nw; vis |= nw;
                    frontier = nw;
                } else {
                    if (nxt & c1) return false;
                    uint32_t nw = nxt & ~vis;
                    c0 |= nw; vis |= nw;
                    frontier = nw;
                }
                side ^= 1;
            }
            rem = M & ~vis;
        }
        return true;
    }
    int count_c3(uint32_t M) const {
        int cnt = 0;
        uint32_t a = M;
        while (a) {
            int u = __builtin_ctz(a);
            uint32_t b = out[u] & M;
            while (b) {
                int v = __builtin_ctz(b);
                if (v > u) {
                    uint32_t c = out[v] & in[u] & M;
                    c &= ~((1u << (u + 1)) - 1);
                    cnt += __builtin_popcount(c);
                }
                b &= b - 1;
            }
            a &= a - 1;
        }
        return cnt;
    }
    bool has_out_kernel_rec(uint32_t avail, uint32_t uncov) const {
        if (!uncov) return true;
        int best_v = -1, best_cnt = 100;
        uint32_t u = uncov;
        while (u) {
            int v = __builtin_ctz(u);
            uint32_t doms = (in[v] | (1u << v)) & avail;
            int c = __builtin_popcount(doms);
            if (c == 0) return false;
            if (c < best_cnt) {
                best_cnt = c;
                best_v = v;
                if (c == 1) break;
            }
            u &= u - 1;
        }
        uint32_t doms = (in[best_v] | (1u << best_v)) & avail;
        while (doms) {
            int w = __builtin_ctz(doms);
            uint32_t navail = avail & ~(adj[w] | (1u << w));
            uint32_t nuncov = uncov & ~(out[w] | (1u << w));
            if (has_out_kernel_rec(navail, nuncov)) return true;
            doms &= doms - 1;
        }
        return false;
    }
    bool has_out_kernel(uint32_t M) const {
        if (!M) return true;
        return has_out_kernel_rec(M, M);
    }
    bool has_pure_c3(uint32_t M) const {
        uint32_t a = M;
        while (a) {
            int u = __builtin_ctz(a);
            uint32_t b = (out[u] & ~in[u]) & M;
            while (b) {
                int v = __builtin_ctz(b);
                if (v > u) {
                    uint32_t c = (out[v] & ~in[v]) & (in[u] & ~out[u]) & M;
                    c &= ~((1u << (u + 1)) - 1);
                    if (c) return true;
                }
                b &= b - 1;
            }
            a &= a - 1;
        }
        return false;
    }
    bool is_out_kp(uint32_t M) const {
        if (is_bipartite(M)) return true;
        int sz = __builtin_popcount(M);
        if (!has_out_kernel(M)) return false;
        if (sz <= 11) {
            for (uint32_t sub = (M - 1) & M; sub; sub = (sub - 1) & M) {
                if (__builtin_popcount(sub) >= 3 && !is_bipartite(sub)) {
                    if (!has_out_kernel(sub)) return false;
                }
            }
            return true;
        }
        if (has_pure_c3(M)) return false;
        return has_out_kernel(M);
    }
    void bk(uint32_t R, uint32_t P, uint32_t X, vector<uint32_t>& qks, int limit = 200000) const {
        if ((int)qks.size() >= limit) return;
        if (!P && !X) {
            if (is_qk(R)) qks.push_back(R);
            return;
        }
        uint32_t PX = P | X;
        int pivot = -1, best = -1;
        uint32_t tmp = PX;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            uint32_t non_adj = all & ~adj[u] & ~(1u << u);
            int c = __builtin_popcount(P & non_adj);
            if (c > best) { best = c; pivot = u; }
            tmp &= tmp - 1;
        }
        uint32_t pivot_non_adj = all & ~adj[pivot] & ~(1u << pivot);
        uint32_t cand = P & ~pivot_non_adj;
        while (cand) {
            int v = __builtin_ctz(cand);
            uint32_t bit = 1u << v;
            uint32_t non_adj = all & ~adj[v] & ~bit;
            bk(R | bit, P & non_adj, X & non_adj, qks, limit);
            if ((int)qks.size() >= limit) return;
            P &= ~bit;
            X |= bit;
            cand &= ~bit;
        }
    }
    vector<uint32_t> maximal_qks(int limit = 200000) const {
        vector<uint32_t> qks;
        bk(0, all, 0, qks, limit);
        return qks;
    }
};

struct EvalResult {
    int num_qks;
    int bip_qks;
    int outkp_qks;
    int outk_qks;
    bool has_pair_split;
    int min_rem_size;
    int min_rem_odd_tri;
    int min_rem_nonbip_sz;
};

EvalResult evaluate(const Digraph& G, bool check_outkp = true) {
    auto qks = G.maximal_qks();
    EvalResult res{ (int)qks.size(), 0, 0, 0, false, G.n, 1000000, G.n };
    vector<uint32_t> n1s;
    n1s.reserve(qks.size());
    for (uint32_t S : qks) {
        uint32_t n1 = G.N1(S);
        n1s.push_back(n1);
        uint32_t R = G.all & ~n1;
        int rsz = __builtin_popcount(R);
        if (rsz < res.min_rem_size) res.min_rem_size = rsz;
        bool bip = G.is_bipartite(R);
        if (bip) {
            res.bip_qks++;
            res.outkp_qks++;
            res.outk_qks++;
            res.min_rem_odd_tri = 0;
            res.min_rem_nonbip_sz = 0;
        } else {
            int c3 = G.count_c3(R);
            int score = 1 + c3;
            if (score < res.min_rem_odd_tri) res.min_rem_odd_tri = score;
            if (rsz < res.min_rem_nonbip_sz) res.min_rem_nonbip_sz = rsz;
            if (check_outkp) {
                if (G.has_out_kernel(R)) {
                    res.outk_qks++;
                    if (G.is_out_kp(R)) res.outkp_qks++;
                }
            }
        }
    }
    if (res.outk_qks > 0) {
        res.has_pair_split = true;
    } else {
        int m = (int)n1s.size();
        for (int i = 0; i < m && !res.has_pair_split; ++i) {
            for (int j = i; j < m; ++j) {
                if ((n1s[i] | n1s[j]) == G.all) {
                    res.has_pair_split = true;
                    break;
                }
            }
        }
    }
    return res;
}

Digraph random_k_col(int n, int k, double p, bool digons, mt19937& rng) {
    Digraph G;
    G.init(n, k);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (G.col[i] == G.col[j]) continue;
            if (U(rng) < p) {
                if (digons && U(rng) < 0.25) {
                    G.add_arc(i, j);
                    G.add_arc(j, i);
                } else if (U(rng) < 0.5) {
                    G.add_arc(i, j);
                } else {
                    G.add_arc(j, i);
                }
            }
        }
    }
    return G;
}

void print_digraph(const Digraph& G, const string& tag) {
    cout << "=== COUNTEREXAMPLE [" << tag << "] n=" << G.n << " k=" << G.k << " ===\n";
    cout << "cols = [";
    for (int i = 0; i < G.n; ++i) cout << G.col[i] << (i + 1 < G.n ? "," : "");
    cout << "]\narcs = [";
    bool first = true;
    for (int i = 0; i < G.n; ++i) {
        for (int j = 0; j < G.n; ++j) {
            if ((G.out[i] >> j) & 1u) {
                if (!first) cout << ",";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
        }
    }
    cout << "]\n" << flush;
}

void run_sa_suite(int k, int n, double p, bool digons, int restarts, int steps, mt19937& rng,
                  bool target_outkp = false) {
    int bip_fails = 0, outkp_fails = 0, outk_fails = 0, ps_fails = 0;
    int best_bip = 1e9, best_outkp = 1e9, best_outk = 1e9;
    bool printed_bip = false, printed_outkp = false;

    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if ((i % k) != (j % k)) pairs.push_back({i, j});

    for (int r = 0; r < restarts; ++r) {
        Digraph G = random_k_col(n, k, p, digons, rng);
        EvalResult cur = evaluate(G, true);
        auto energy = [&](const EvalResult& e) -> double {
            if (!target_outkp) {
                return e.bip_qks * 100.0 + e.outkp_qks * 2.0 + e.outk_qks * 0.1 - e.min_rem_odd_tri * 0.5;
            } else {
                return e.outk_qks * 1000.0 + e.outkp_qks * 100.0 + e.bip_qks * 10.0;
            }
        };
        double curE = energy(cur);

        for (int s = 0; s < steps; ++s) {
            if (cur.bip_qks < best_bip) best_bip = cur.bip_qks;
            if (cur.outkp_qks < best_outkp) best_outkp = cur.outkp_qks;
            if (cur.outk_qks < best_outk) best_outk = cur.outk_qks;
            if (cur.bip_qks == 0) {
                bip_fails++;
                if (!printed_bip) {
                    printed_bip = true;
                    print_digraph(G, "BIP_FAIL k=" + to_string(k) + " n=" + to_string(n) +
                                  " outkp=" + to_string(cur.outkp_qks) +
                                  " outk=" + to_string(cur.outk_qks) +
                                  " ps=" + to_string(cur.has_pair_split));
                }
                if (cur.outkp_qks == 0) {
                    outkp_fails++;
                    if (!printed_outkp) {
                        printed_outkp = true;
                        print_digraph(G, "OUTKP_FAIL k=" + to_string(k) + " n=" + to_string(n) +
                                      " outk=" + to_string(cur.outk_qks) +
                                      " ps=" + to_string(cur.has_pair_split));
                    }
                    if (cur.outk_qks == 0) outk_fails++;
                    if (!cur.has_pair_split) ps_fails++;
                    break;
                }
                if (!target_outkp) break;
            }
            if (cur.outkp_qks == 0) {
                outkp_fails++;
                if (!printed_outkp) {
                    printed_outkp = true;
                    print_digraph(G, "OUTKP_FAIL k=" + to_string(k) + " n=" + to_string(n) +
                                  " outk=" + to_string(cur.outk_qks) +
                                  " ps=" + to_string(cur.has_pair_split));
                }
                if (cur.outk_qks == 0) outk_fails++;
                if (!cur.has_pair_split) ps_fails++;
                break;
            }

            auto [u, v] = pairs[rng() % pairs.size()];
            bool uv = (G.out[u] >> v) & 1u;
            bool vu = (G.out[v] >> u) & 1u;
            int old_state = (uv ? 1 : 0) | (vu ? 2 : 0);
            int max_state = digons ? 4 : 3;
            int new_state = (old_state + 1 + (rng() % (max_state - 1))) % max_state;

            G.rem_arc(u, v); G.rem_arc(v, u);
            if (new_state & 1) G.add_arc(u, v);
            if (new_state & 2) G.add_arc(v, u);

            EvalResult nxt = evaluate(G, true);
            double nxtE = energy(nxt);
            double T = 15.0 * pow(0.02, (double)s / steps);
            if (nxtE <= curE || uniform_real_distribution<double>(0, 1)(rng) < exp((curE - nxtE) / T)) {
                cur = nxt; curE = nxtE;
            } else {
                G.rem_arc(u, v); G.rem_arc(v, u);
                if (old_state & 1) G.add_arc(u, v);
                if (old_state & 2) G.add_arc(v, u);
            }
        }
    }
    cout << "SA k=" << k << " n=" << n << " p=" << p << " dig=" << digons
         << " tgt=" << (target_outkp ? "OUTKP" : "BIP")
         << " | min_bip=" << best_bip << " min_outkp=" << best_outkp << " min_outk=" << best_outk
         << " | fails(bip/outkp/outk/ps)=" << bip_fails << "/" << outkp_fails << "/" << outk_fails << "/" << ps_fails
         << "\n" << flush;
}

void test_structured(mt19937& rng) {
    cout << "\n--- Structured Graph Tests ---\n";
    auto build_mycielski = [](const vector<pair<int,int>>& E, int n) {
        vector<pair<int,int>> E2 = E;
        int w = 2 * n;
        for (auto [u, v] : E) {
            E2.push_back({u, n + v});
            E2.push_back({v, n + u});
        }
        for (int i = 0; i < n; ++i) E2.push_back({n + i, w});
        return make_pair(2 * n + 1, E2);
    };
    vector<pair<int,int>> C5 = {{0,1},{1,2},{2,3},{3,4},{4,0}};
    auto [n4, E4] = build_mycielski(C5, 5);
    auto [n5, E5] = build_mycielski(E4, n4);

    auto test_undir_family = [&](const string& name, int n, int k, const vector<pair<int,int>>& E, int trials) {
        int bip_fails = 0, outkp_fails = 0, outk_fails = 0, ps_fails = 0;
        int min_bip = 1e9, min_outkp = 1e9;
        for (int t = 0; t < trials; ++t) {
            Digraph G; G.init(n, k);
            for (auto [u, v] : E) {
                if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u);
            }
            EvalResult e = evaluate(G, true);
            min_bip = min(min_bip, e.bip_qks);
            min_outkp = min(min_outkp, e.outkp_qks);
            if (e.bip_qks == 0) {
                bip_fails++;
                if (bip_fails == 1) print_digraph(G, name + "_BIP_FAIL");
            }
            if (e.outkp_qks == 0) outkp_fails++;
            if (e.outk_qks == 0) outk_fails++;
            if (!e.has_pair_split) ps_fails++;
        }
        cout << name << " (n=" << n << ", trials=" << trials << "): min_bip=" << min_bip
             << " min_outkp=" << min_outkp
             << " fails(bip/outkp/outk/ps)=" << bip_fails << "/" << outkp_fails << "/" << outk_fails << "/" << ps_fails << "\n";
    };

    test_undir_family("Grotzsch_M4", n4, 4, E4, 500);
    test_undir_family("Mycielski_M5", n5, 5, E5, 50);

    vector<pair<int,int>> verts;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j) verts.push_back({i, j});
    vector<pair<int,int>> Ekg;
    for (int a = 0; a < 21; ++a)
        for (int b = a + 1; b < 21; ++b)
            if (verts[a].first != verts[b].first && verts[a].first != verts[b].second &&
                verts[a].second != verts[b].first && verts[a].second != verts[b].second)
                Ekg.push_back({a, b});
    test_undir_family("KG(7,2)", 21, 5, Ekg, 100);
}

int main() {
    mt19937 rng(42);
    cout << "=== Target 1: 5-Colorable & 6-Colorable SA Stress Test ===\n" << flush;
    for (int n : {10, 12, 14, 16}) {
        for (double p : {0.25, 0.40, 0.55, 0.70, 0.85}) {
            run_sa_suite(5, n, p, false, 8, (n <= 14 ? 400 : 200), rng, false);
        }
        run_sa_suite(5, n, 0.55, true, 6, (n <= 14 ? 300 : 150), rng, false);
    }
    for (int n : {10, 12, 14, 16}) {
        for (double p : {0.25, 0.40, 0.55, 0.70, 0.85}) {
            run_sa_suite(6, n, p, false, 8, (n <= 14 ? 400 : 200), rng, false);
        }
        run_sa_suite(6, n, 0.55, true, 6, (n <= 14 ? 300 : 150), rng, false);
    }
    test_structured(rng);
    return 0;
}
