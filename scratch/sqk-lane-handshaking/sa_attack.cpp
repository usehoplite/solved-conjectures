#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_edge(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_edge(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_edge(int u, int v) const { return (out[u] >> v) & 1u; }

    u32 closed_out(u32 mask) const {
        u32 res = mask, m = mask;
        while (m) { int u = __builtin_ctz(m); res |= out[u]; m &= m - 1; }
        return res;
    }

    vector<pair<u32, u32>> maximal_qk_neighborhoods() const {
        u32 all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        vector<u32> adj(n);
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i];
        vector<pair<u32, u32>> raw;
        function<void(int, u32, u32, u32)> dfs = [&](int start, u32 Q, u32 forbid, u32 N1) {
            if (Q != 0) {
                if (closed_out(N1) == all_mask) raw.push_back({N1, Q});
            }
            for (int v = start; v < n; ++v) {
                if ((forbid >> v) & 1u) continue;
                dfs(v + 1, Q | (1u << v), forbid | adj[v] | (1u << v), N1 | (1u << v) | out[v]);
            }
        };
        dfs(0, 0, 0, 0);
        sort(raw.begin(), raw.end(), [](const auto& a, const auto& b) {
            int pa = __builtin_popcount(a.first), pb = __builtin_popcount(b.first);
            if (pa != pb) return pa > pb;
            return a.first > b.first;
        });
        vector<pair<u32, u32>> res;
        for (auto& p : raw) {
            bool dom = false;
            for (auto& q : res) {
                if ((p.first & q.first) == p.first) { dom = true; break; }
            }
            if (!dom) res.push_back(p);
        }
        return res;
    }
};

bool solve_dh(int n, const vector<pair<u32, u32>>& qks, vector<int>& assign) {
    int m = (int)qks.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; ++x) {
        for (int i = 0; i < m; ++i)
            if ((qks[i].first >> x) & 1u) dom[x].push_back(i);
        if (dom[x].empty()) return false;
    }
    assign.assign(n, -1);
    vector<int> assigned(n, 0);
    function<bool(int, vector<vector<int>>&)> bt = [&](int depth, vector<vector<int>>& cur) -> bool {
        if (depth == n) return true;
        int bx = -1; size_t bsz = 1e9;
        for (int x = 0; x < n; ++x) {
            if (!assigned[x]) {
                if (cur[x].empty()) return false;
                if (cur[x].size() < bsz) { bsz = cur[x].size(); bx = x; }
            }
        }
        assigned[bx] = 1;
        for (int qi : cur[bx]) {
            assign[bx] = qi;
            u32 cov = qks[qi].first;
            vector<vector<int>> nxt = cur;
            bool ok = true;
            for (int y = 0; y < n; ++y) {
                if (assigned[y] || ((cov >> y) & 1u)) continue;
                vector<int> f;
                for (int qj : nxt[y]) if ((qks[qj].first >> bx) & 1u) f.push_back(qj);
                if (f.empty()) { ok = false; break; }
                nxt[y] = move(f);
            }
            if (ok && bt(depth + 1, nxt)) return true;
        }
        assigned[bx] = 0; assign[bx] = -1;
        return false;
    };
    return bt(0, dom);
}

pair<double, double> solve_fh_mwu(int n, const vector<pair<u32, u32>>& qks, int T = 400) {
    int m = (int)qks.size();
    vector<vector<int>> C(n);
    for (int x = 0; x < n; ++x) {
        for (int i = 0; i < m; ++i)
            if ((qks[i].first >> x) & 1u) C[x].push_back(i);
        if (C[x].empty()) return {0.0, 0.0};
    }
    int P = n * (n - 1) / 2;
    vector<pair<int,int>> pairs;
    pairs.reserve(P);
    vector<vector<int>> pid(n, vector<int>(n, -1));
    for (int x = 0; x < n; ++x)
        for (int y = x + 1; y < n; ++y) {
            pid[x][y] = pid[y][x] = (int)pairs.size();
            pairs.push_back({x, y});
        }
    vector<double> W(P, 1.0 / P), avg_cov(P, 0.0);
    double best_ub = 1e9;
    double eta = sqrt(2.0 * log((double)P + 1.0) / T);
    for (int it = 0; it < T; ++it) {
        vector<int> br(n);
        double dual_val = 0.0;
        for (int x = 0; x < n; ++x) {
            int bq = C[x][0]; double bs = -1.0;
            for (int qi : C[x]) {
                u32 mask = qks[qi].first;
                double s = 0.0;
                for (int y = 0; y < n; ++y)
                    if (y != x && ((mask >> y) & 1u)) s += W[pid[x][y]];
                if (s > bs) { bs = s; bq = qi; }
            }
            br[x] = bq;
            dual_val += bs;
        }
        if (dual_val < best_ub) best_ub = dual_val;
        double sumW = 0.0;
        for (int p = 0; p < P; ++p) {
            auto [x, y] = pairs[p];
            int c = ((qks[br[x]].first >> y) & 1u) + ((qks[br[y]].first >> x) & 1u);
            avg_cov[p] += c;
            W[p] *= exp(-eta * c);
            sumW += W[p];
        }
        for (int p = 0; p < P; ++p) W[p] /= sumW;
    }
    double lb = 1e9;
    for (int p = 0; p < P; ++p) lb = min(lb, avg_cov[p] / T);
    return {lb, best_ub};
}

void print_digraph(const Digraph& D, const string& name) {
    cout << "Digraph " << name << " (n=" << D.n << "): edges = [";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_edge(u, v)) {
                if (!first) cout << ", ";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n";
}

// Build undirected base graphs
vector<pair<int,int>> make_petersen() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; ++i) {
        e.push_back({i, (i + 1) % 5});
        e.push_back({i, i + 5});
        e.push_back({i + 5, 5 + (i + 2) % 5});
    }
    return e;
}

vector<pair<int,int>> make_grotzsch() {
    // 11 vertices: 0..4 outer 5-cycle, 5..9 shadow of 0..4, 10 apex connected to 5..9
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; ++i) {
        e.push_back({i, (i + 1) % 5});
        e.push_back({5 + i, (i + 1) % 5});
        e.push_back({5 + i, (i + 4) % 5});
        e.push_back({10, 5 + i});
    }
    return e;
}

vector<pair<int,int>> make_chvatal() {
    // Chvatal graph (12 vertices, 24 edges, triangle-free 4-chromatic 4-regular)
    vector<pair<int,int>> e = {
        {0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{7,0}, // 8-cycle
        {0,8},{4,8},{1,9},{5,9},{2,10},{6,10},{3,11},{7,11},
        {8,9},{9,10},{10,11},{11,8},
        {0,3},{1,6},{2,5},{4,7} // wait check standard Chvatal edges
    };
    // Standard Chvatal graph: 12 vertices, 4-regular, triangle-free:
    // Actually let's use exact adjacency of Chvatal graph:
    // 0..7 outer 8-cycle; 8..11 inner:
    // 8-(0,4,9,11), 9-(1,5,8,10)? Wait (0,1,8,9) is C4, no triangle.
    // Need degree 4 on 0..7: each of 0..7 has 2 outer + 1 inner = 3, need 1 more chord!
    // Chords: (0,3), (1,6), (2,5), (4,7)? Wait 0-3-2-1-0 is C4, 0-3-4-5... check triangles:
    // {0,1,2,3,4,5,6,7}: chords (0,3) dist 3, (1,6) dist 3, (2,5) dist 3, (4,7) dist 3 -> NO triangles!
    return e;
}

vector<pair<int,int>> make_k2222() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            if (i / 2 != j / 2) e.push_back({i, j});
    return e;
}

vector<pair<int,int>> make_k22221() {
    vector<pair<int,int>> e = make_k2222();
    for (int i = 0; i < 8; ++i) e.push_back({i, 8});
    return e;
}

void test_orientations(const string& name, int n, const vector<pair<int,int>>& edges, int trials, mt19937& rng) {
    int dh_fail = 0, fh_fail = 0;
    double min_ub = 2.0;
    for (int t = 0; t < trials; ++t) {
        Digraph D(n);
        for (auto [u, v] : edges) {
            if (rng() & 1) D.add_edge(u, v); else D.add_edge(v, u);
        }
        auto qks = D.maximal_qk_neighborhoods();
        vector<int> assign;
        if (!solve_dh(n, qks, assign)) {
            dh_fail++;
            auto [lb, ub] = solve_fh_mwu(n, qks, 3000);
            min_ub = min(min_ub, ub);
            if (ub < 0.999) fh_fail++;
            if (dh_fail <= 2) {
                print_digraph(D, name + " DH-fail #" + to_string(dh_fail));
                cout << "  |Q_max|=" << qks.size() << " FH=[" << lb << ", " << ub << "]\n";
            }
        }
    }
    cout << name << " (n=" << n << ", |E|=" << edges.size() << ", trials=" << trials
         << "): DH_fail=" << dh_fail << ", FH_fail=" << fh_fail;
    if (dh_fail > 0) cout << ", min_FH_ub=" << fixed << setprecision(4) << min_ub;
    cout << "\n";
}

// SA minimizing val_FH_ub (and checking DH at every step!)
void run_sa(const string& label, int n, int mode, int restarts, int steps, mt19937& rng) {
    // mode 0: tournament, mode 1: oriented, mode 2: general, mode 3: 4-colorable oriented
    double global_min_ub = 2.0;
    int total_dh_fails = 0, total_fh_fails = 0;
    Digraph best_D(n);
    bool found_dh_fail = false;
    Digraph dh_fail_D(n);

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (mode == 3 && (u % 4 == v % 4)) continue;
                if (mode == 0) {
                    if (rng() & 1) D.add_edge(u, v); else D.add_edge(v, u);
                } else if (mode == 1 || mode == 3) {
                    int k = rng() % 3;
                    if (k == 1) D.add_edge(u, v);
                    else if (k == 2) D.add_edge(v, u);
                } else {
                    if (rng() % 100 < 40) D.add_edge(u, v);
                    if (rng() % 100 < 40) D.add_edge(v, u);
                }
            }
        }
        auto qks = D.maximal_qk_neighborhoods();
        double cur_ub = solve_fh_mwu(n, qks, 150).second;
        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (mode == 3 && (u % 4 == v % 4)) continue;
            Digraph D2 = D;
            if (mode == 0) {
                if (D2.has_edge(u, v)) { D2.rem_edge(u, v); D2.add_edge(v, u); }
                else { D2.rem_edge(v, u); D2.add_edge(u, v); }
            } else if (mode == 1 || mode == 3) {
                int cur_s = D2.has_edge(u, v) ? 1 : (D2.has_edge(v, u) ? 2 : 0);
                int nxt_s = (cur_s + 1 + (rng() & 1)) % 3;
                D2.rem_edge(u, v); D2.rem_edge(v, u);
                if (nxt_s == 1) D2.add_edge(u, v);
                else if (nxt_s == 2) D2.add_edge(v, u);
            } else {
                if (D2.has_edge(u, v)) D2.rem_edge(u, v); else D2.add_edge(u, v);
            }
            auto qks2 = D2.maximal_qk_neighborhoods();
            vector<int> assign;
            bool dh = solve_dh(n, qks2, assign);
            auto [lb2, ub2] = solve_fh_mwu(n, qks2, 150);
            if (!dh) {
                auto [lb_hi, ub_hi] = solve_fh_mwu(n, qks2, 4000);
                total_dh_fails++;
                if (!found_dh_fail) {
                    found_dh_fail = true;
                    dh_fail_D = D2;
                    print_digraph(D2, label + " SA DH-FAIL!");
                    cout << "  |Q_max|=" << qks2.size() << " FH=[" << fixed << setprecision(5)
                         << lb_hi << ", " << ub_hi << "]\n";
                }
                if (ub_hi < 0.999) {
                    total_fh_fails++;
                    if (total_fh_fails <= 3) {
                        print_digraph(D2, label + " SA FH-FAIL!");
                        cout << "  |Q_max|=" << qks2.size() << " FH=[" << lb_hi << ", " << ub_hi << "]\n";
                    }
                }
            }
            if (ub2 < global_min_ub) {
                // Verify with high T
                auto [lb_hi, ub_hi] = solve_fh_mwu(n, qks2, 2000);
                if (ub_hi < global_min_ub) {
                    global_min_ub = ub_hi;
                    best_D = D2;
                }
            }
            double temp = 0.05 * pow(0.02, (double)s / steps);
            double score_cur = cur_ub;
            double score_nxt = ub2 - (dh ? 0.0 : 0.05);
            if (score_nxt < score_cur || uniform_real_distribution<double>(0, 1)(rng) < exp((score_cur - score_nxt) / temp)) {
                D = move(D2);
                cur_ub = ub2;
            }
        }
    }
    cout << "SA " << label << " (n=" << n << ", restarts=" << restarts << ", steps=" << steps
         << "): DH_fails=" << total_dh_fails << ", FH_fails=" << total_fh_fails
         << ", min_FH_ub=" << fixed << setprecision(5) << global_min_ub << "\n";
    if (global_min_ub < 0.999) {
        print_digraph(best_D, label + " MIN-FH");
    }
}

int main() {
    mt19937 rng(424242);

    cout << "=== 1. Structured Graph Orientations ===\n";
    test_orientations("Petersen", 10, make_petersen(), 2000, rng);
    test_orientations("Grotzsch", 11, make_grotzsch(), 1000, rng);
    test_orientations("Chvatal", 12, make_chvatal(), 500, rng);
    test_orientations("K_{2,2,2,2}", 8, make_k2222(), 5000, rng);
    test_orientations("K_{2,2,2,2,1}", 9, make_k22221(), 5000, rng);

    cout << "\n=== 2. Adversarial Simulated Annealing ===\n";
    run_sa("Tournament", 8, 0, 20, 400, rng);
    run_sa("Tournament", 10, 0, 20, 400, rng);
    run_sa("Tournament", 12, 0, 15, 400, rng);
    run_sa("Oriented", 7, 1, 25, 400, rng);
    run_sa("Oriented", 8, 1, 25, 400, rng);
    run_sa("Oriented", 9, 1, 20, 350, rng);
    run_sa("General", 7, 2, 20, 400, rng);
    run_sa("General", 8, 2, 20, 350, rng);
    run_sa("4-Colorable", 8, 3, 20, 400, rng);
    run_sa("4-Colorable", 9, 3, 15, 350, rng);

    return 0;
}
