#include <bits/stdc++.h>
using namespace std;

using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out;
    vector<Mask> in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    Mask Nplus_closed(Mask S) const {
        Mask res = S;
        Mask tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    Mask Npp_closed(Mask S) const {
        Mask n1 = Nplus_closed(S);
        return Nplus_closed(n1);
    }
};

vector<Mask> all_qks(const Digraph& D) {
    int n = D.n;
    Mask full = (1u << n) - 1;
    vector<Mask> res;
    vector<Mask> adj(n, 0);
    for (int i = 0; i < n; ++i) adj[i] = D.out[i] | D.in[i];

    auto dfs = [&](auto&& self, int idx, Mask cur, Mask banned, Mask n1, Mask n2) -> void {
        if (n2 == full) {
            res.push_back(cur);
        }
        if (idx == n) return;
        for (int v = idx; v < n; ++v) {
            if ((banned >> v) & 1u) continue;
            Mask nn1 = n1 | (1u << v) | D.out[v];
            Mask nn2 = n2 | (1u << v) | D.out[v];
            Mask outv = D.out[v];
            while (outv) {
                int w = __builtin_ctz(outv);
                outv &= outv - 1;
                nn2 |= D.out[w];
            }
            self(self, v + 1, cur | (1u << v), banned | (1u << v) | adj[v], nn1, nn2);
        }
    };
    dfs(dfs, 0, 0, 0, 0, 0);
    return res;
}

bool has_1kernel(const Digraph& D) {
    int n = D.n;
    Mask full = (1u << n) - 1;
    vector<Mask> adj(n, 0);
    for (int i = 0; i < n; ++i) adj[i] = D.out[i] | D.in[i];
    bool found = false;
    auto dfs = [&](auto&& self, int idx, Mask cur, Mask banned, Mask n1) -> void {
        if (found) return;
        if (n1 == full) { found = true; return; }
        if (idx == n) return;
        Mask uncov = full & ~n1;
        int best_v = -1, best_deg = 1e9;
        Mask tmp = uncov;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            Mask cands = ((1u << u) | D.in[u]) & ~banned;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_deg) { best_deg = cnt; best_v = u; }
        }
        Mask cands = ((1u << best_v) | D.in[best_v]) & ~banned;
        while (cands) {
            int w = __builtin_ctz(cands);
            cands &= cands - 1;
            self(self, idx + 1, cur | (1u << w), banned | (1u << w) | adj[w], n1 | (1u << w) | D.out[w]);
            if (found) return;
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return found;
}

Mask bipartite_out_kernel(const Digraph& D, Mask A, Mask B) {
    Mask K = 0;
    Mask remA = A, remB = B;
    while (remA | remB) {
        Mask rem = remA | remB;
        Mask sources = 0;
        Mask tmp = rem;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) sources |= (1u << u);
        }
        if (sources == 0) {
            K |= remA;
            break;
        }
        K |= sources;
        Mask cov = D.Nplus_closed(sources) & rem;
        remA &= ~cov;
        remB &= ~cov;
    }
    return K;
}

vector<Mask> thm3_3col_dh(const Digraph& D, Mask R, Mask C1, Mask C2, Mask C3) {
    int n = D.n;
    vector<Mask> qr(n, 0);
    Mask rem = R;
    vector<Mask> src_layers;
    while (rem) {
        Mask srcs = 0;
        Mask tmp = rem;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) srcs |= (1u << u);
        }
        if (!srcs) break;
        src_layers.push_back(srcs);
        Mask cov = D.Nplus_closed(srcs) & rem;
        rem &= ~cov;
    }
    Mask c1 = C1 & rem, c2 = C2 & rem, c3 = C3 & rem;
    Mask K12 = bipartite_out_kernel(D, c1, c2);
    Mask K23 = bipartite_out_kernel(D, c2, c3);
    Mask K31 = bipartite_out_kernel(D, c3, c1);

    auto lift_src = [&](Mask Q) {
        Mask res = Q;
        for (int i = (int)src_layers.size() - 1; i >= 0; --i) {
            res |= src_layers[i];
        }
        return res;
    };
    Mask Q12 = lift_src(K12);
    Mask Q23 = lift_src(K23);
    Mask Q31 = lift_src(K31);

    Mask tmp = R;
    while (tmp) {
        int r = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if ((c1 >> r) & 1u) qr[r] = Q12;
        else if ((c2 >> r) & 1u) qr[r] = Q23;
        else if ((c3 >> r) & 1u) qr[r] = Q31;
        else qr[r] = Q12;
    }
    return qr;
}

vector<vector<Mask>> build_cov_options(const Digraph& D, const vector<Mask>& qks) {
    int n = D.n;
    vector<Mask> covs;
    covs.reserve(qks.size());
    for (Mask Q : qks) covs.push_back(D.Nplus_closed(Q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());

    vector<Mask> max_covs;
    for (size_t i = 0; i < covs.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < covs.size(); ++j) {
            if (i != j && (covs[i] & covs[j]) == covs[i]) { dom = true; break; }
        }
        if (!dom) max_covs.push_back(covs[i]);
    }
    vector<vector<Mask>> opts(n);
    for (Mask M : max_covs) {
        Mask tmp = M;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            opts[v].push_back(M);
        }
    }
    return opts;
}

int solve_dh_ext(int n, const vector<vector<Mask>>& opts, Mask fixed_mask, const vector<Mask>& fixed_cov, int sol_limit = 1, vector<Mask>* out_sol = nullptr) {
    vector<Mask> assign = fixed_cov;
    vector<int> unass;
    for (int v = 0; v < n; ++v) if (!((fixed_mask >> v) & 1u)) unass.push_back(v);

    vector<vector<Mask>> dom(n);
    for (int v : unass) {
        for (Mask M : opts[v]) {
            bool ok = true;
            Mask f = fixed_mask;
            while (f) {
                int r = __builtin_ctz(f);
                f &= f - 1;
                if (!((M >> r) & 1u) && !((fixed_cov[r] >> v) & 1u)) {
                    ok = false; break;
                }
            }
            if (ok) dom[v].push_back(M);
        }
        if (dom[v].empty()) return 0;
    }

    int sols = 0;
    vector<int> assigned(n, 0);
    for (int v = 0; v < n; ++v) if ((fixed_mask >> v) & 1u) assigned[v] = 1;

    auto dfs = [&](auto&& self, int rem) -> void {
        if (sols >= sol_limit) return;
        if (rem == 0) {
            sols++;
            if (out_sol && sols == 1) *out_sol = assign;
            return;
        }
        int best_v = -1, best_cnt = 1e9;
        vector<Mask> best_cands;
        for (int v : unass) {
            if (assigned[v]) continue;
            vector<Mask> cands;
            for (Mask M : dom[v]) {
                bool ok = true;
                for (int u : unass) {
                    if (assigned[u]) {
                        if (!((M >> u) & 1u) && !((assign[u] >> v) & 1u)) { ok = false; break; }
                    }
                }
                if (ok) cands.push_back(M);
            }
            if (cands.empty()) return;
            if ((int)cands.size() < best_cnt) {
                best_cnt = (int)cands.size();
                best_v = v;
                best_cands = move(cands);
                if (best_cnt == 1) break;
            }
        }
        assigned[best_v] = 1;
        for (Mask M : best_cands) {
            assign[best_v] = M;
            self(self, rem - 1);
            if (sols >= sol_limit) break;
        }
        assigned[best_v] = 0;
    };
    dfs(dfs, (int)unass.size());
    return sols;
}

int count_good_colors_rl(const Digraph& D, const array<Mask, 4>& C, const vector<vector<Mask>>& opts) {
    int n = D.n;
    Mask full = (1u << n) - 1;
    int good = 0;
    for (int c = 0; c < 4; ++c) {
        Mask A = D.Nplus_closed(C[c]);
        Mask R = full & ~A;
        if (R == 0) {
            good++;
            continue;
        }
        array<Mask, 3> remC;
        int idx = 0;
        for (int j = 0; j < 4; ++j) if (j != c) remC[idx++] = C[j] & R;
        auto qr = thm3_3col_dh(D, R, remC[0], remC[1], remC[2]);
        vector<Mask> fixed_cov(n, 0);
        Mask tmp = R;
        while (tmp) {
            int r = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            Mask Qr = qr[r];
            Mask Qtilde = Qr | (C[c] & ~D.Nplus_closed(Qr));
            fixed_cov[r] = D.Nplus_closed(Qtilde);
        }
        if (solve_dh_ext(n, opts, R, fixed_cov, 1) > 0) good++;
    }
    return good;
}

bool test_6pair_dh(const Digraph& D, const array<Mask, 4>& C) {
    int n = D.n;
    vector<Mask> qks;
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            int k = -1, l = -1;
            for (int x = 0; x < 4; ++x) if (x != i && x != j) { if (k == -1) k = x; else l = x; }
            for (int sw1 = 0; sw1 < 2; ++sw1) {
                Mask Kij = sw1 == 0 ? bipartite_out_kernel(D, C[i], C[j]) : bipartite_out_kernel(D, C[j], C[i]);
                Mask R = ((1u << n) - 1) & ~D.Nplus_closed(Kij);
                for (int sw2 = 0; sw2 < 2; ++sw2) {
                    Mask Kkl = sw2 == 0 ? bipartite_out_kernel(D, C[k] & R, C[l] & R)
                                        : bipartite_out_kernel(D, C[l] & R, C[k] & R);
                    Mask Q = Kkl | (Kij & ~D.Nplus_closed(Kkl));
                    qks.push_back(Q);
                }
            }
        }
    }
    auto opts = build_cov_options(D, qks);
    vector<Mask> empty_cov(n, 0);
    return solve_dh_ext(n, opts, 0, empty_cov, 1) > 0;
}

int main() {
    mt19937 rng(20261204);

    cout << "=== PART 1: 4-Colorable Color-Class RL SA (n=10,12,14,16) + 6-Pair Lifts ===\n";
    for (int n : {10, 12, 14, 16}) {
        array<Mask, 4> C = {0, 0, 0, 0};
        vector<int> col(n);
        for (int i = 0; i < n; ++i) { col[i] = i % 4; C[i % 4] |= (1u << i); }

        int total_tested = 0;
        int min_good = 4;
        int rl_fail = 0;
        int pair6_fail = 0;
        int pair6_tested = 0;
        int good_hist[5] = {0,0,0,0,0};

        int restarts = (n <= 12) ? 30 : (n == 14 ? 12 : 6);
        int steps = (n <= 12) ? 100 : (n == 14 ? 50 : 25);

        for (int rep = 0; rep < restarts; ++rep) {
            bool allow_digons = (rep % 3 == 0);
            Digraph D(n);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (col[u] == col[v]) continue;
                    int r = rng() % 100;
                    if (!allow_digons) {
                        if (r < 45) D.add_arc(u, v);
                        else if (r < 90) D.add_arc(v, u);
                    } else {
                        if (r < 40) D.add_arc(u, v);
                        else if (r < 80) D.add_arc(v, u);
                        else if (r < 90) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                }
            }
            for (int v = 0; v < n; ++v) {
                if (D.in[v] == 0) {
                    int u = (v + 1) % n;
                    D.add_arc(u, v);
                }
            }

            auto eval = [&](const Digraph& G) -> pair<int, int> {
                auto qks = all_qks(G);
                if (qks.empty()) return {-1, 0};
                auto opts = build_cov_options(G, qks);
                int g = count_good_colors_rl(G, C, opts);
                return {g, (int)qks.size()};
            };

            auto cur_score = eval(D);
            total_tested++;
            if (cur_score.first >= 0) {
                good_hist[cur_score.first]++;
                min_good = min(min_good, cur_score.first);
                if (cur_score.first == 0) rl_fail++;
                pair6_tested++;
                if (!test_6pair_dh(D, C)) pair6_fail++;
            }

            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % n;
                if (col[u] == col[v]) continue;
                Digraph D2 = D;
                if (!allow_digons) {
                    int mode = rng() % 3;
                    D2.del_arc(u, v); D2.del_arc(v, u);
                    if (mode == 0) D2.add_arc(u, v);
                    else if (mode == 1) D2.add_arc(v, u);
                } else {
                    int mode = rng() % 4;
                    D2.del_arc(u, v); D2.del_arc(v, u);
                    if (mode & 1) D2.add_arc(u, v);
                    if (mode & 2) D2.add_arc(v, u);
                }
                bool sf = true;
                for (int i = 0; i < n; ++i) if (D2.in[i] == 0) { sf = false; break; }
                if (!sf) continue;

                auto sc2 = eval(D2);
                total_tested++;
                if (sc2.first >= 0) {
                    good_hist[sc2.first]++;
                    min_good = min(min_good, sc2.first);
                    if (sc2.first == 0) rl_fail++;
                    if (st % 5 == 0) {
                        pair6_tested++;
                        if (!test_6pair_dh(D2, C)) pair6_fail++;
                    }
                }
                if (sc2 < cur_score || (rng() % 20 == 0)) {
                    D = D2;
                    cur_score = sc2;
                }
            }
        }
        cout << "n=" << n << " tested=" << total_tested
             << " min_good_colors=" << min_good
             << " hist=[0:" << good_hist[0] << ",1:" << good_hist[1]
             << ",2:" << good_hist[2] << ",3:" << good_hist[3] << ",4:" << good_hist[4] << "]"
             << " rl_fail=" << rl_fail << " 6pair_fail=" << pair6_fail << "/" << pair6_tested << "\n";
    }

    cout << "\n=== PART 2: Dissecting min_sols = 1 1-Kernel-Free Oriented DH Instances ===\n";
    int found_unique = 0;
    for (int n : {8, 9}) {
        for (int rep = 0; rep < 40 && found_unique < 4; ++rep) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    int r = rng() % 100;
                    if (r < 35) D.add_arc(u, v);
                    else if (r < 70) D.add_arc(v, u);
                }
            auto eval_dh = [&](const Digraph& G) -> tuple<int, int, int> {
                int sf_pen = 0;
                for (int i = 0; i < n; ++i) if (G.in[i] == 0) sf_pen++;
                int h1k = has_1kernel(G) ? 1 : 0;
                auto qks = all_qks(G);
                auto opts = build_cov_options(G, qks);
                vector<Mask> ec(n, 0);
                int sols = solve_dh_ext(n, opts, 0, ec, 50);
                return {sf_pen, h1k, sols};
            };
            auto cur = eval_dh(D);
            for (int st = 0; st < 200; ++st) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                D2.del_arc(u, v); D2.del_arc(v, u);
                int m = rng() % 3;
                if (m == 0) D2.add_arc(u, v);
                else if (m == 1) D2.add_arc(v, u);
                auto sc2 = eval_dh(D2);
                if (sc2 <= cur || (rng() % 15 == 0)) {
                    D = D2; cur = sc2;
                    if (get<0>(cur) == 0 && get<1>(cur) == 0 && get<2>(cur) == 1) {
                        found_unique++;
                        auto qks = all_qks(D);
                        auto opts = build_cov_options(D, qks);
                        vector<Mask> ec(n, 0), sol;
                        solve_dh_ext(n, opts, 0, ec, 1, &sol);
                        cout << "UNIQUE_1KF_INSTANCE #" << found_unique << " n=" << n
                             << " |Q|=" << qks.size() << "\n";
                        cout << "  arcs:";
                        for (int i = 0; i < n; ++i) {
                            cout << " " << i << "->[";
                            bool first = true;
                            for (int j = 0; j < n; ++j) if (D.has_arc(i, j)) {
                                if (!first) cout << ",";
                                cout << j; first = false;
                            }
                            cout << "]";
                        }
                        cout << "\n  unique_DH_cov_masks:";
                        for (int i = 0; i < n; ++i) {
                            cout << " v" << i << ":{";
                            bool first = true;
                            for (int j = 0; j < n; ++j) if ((sol[i] >> j) & 1u) {
                                if (!first) cout << ",";
                                cout << j; first = false;
                            }
                            cout << "} (opts=" << opts[i].size() << ")";
                        }
                        cout << "\n";
                        break;
                    }
                }
            }
        }
    }
    return 0;
}
