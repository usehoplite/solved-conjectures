#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_edge(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_edge(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_edge(int u, int v) const { return (out[u] >> v) & 1u; }
    int num_nonadj_pairs() const {
        int c = 0;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (!has_edge(u, v) && !has_edge(v, u)) c++;
        return c;
    }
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
            if (Q != 0 && closed_out(N1) == all_mask) raw.push_back({N1, Q});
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
            for (auto& q : res) if ((p.first & q.first) == p.first) { dom = true; break; }
            if (!dom) res.push_back(p);
        }
        return res;
    }
};

bool solve_dh(int n, const vector<pair<u32, u32>>& qks, vector<int>& assign) {
    int m = (int)qks.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; ++x) {
        for (int i = 0; i < m; ++i) if ((qks[i].first >> x) & 1u) dom[x].push_back(i);
        if (dom[x].empty()) return false;
    }
    assign.assign(n, -1);
    vector<int> assigned(n, 0);
    function<bool(int, vector<vector<int>>&)> bt = [&](int depth, vector<vector<int>>& cur) -> bool {
        if (depth == n) return true;
        int bx = -1; size_t bsz = 1e9;
        for (int x = 0; x < n; ++x) if (!assigned[x]) {
            if (cur[x].empty()) return false;
            if (cur[x].size() < bsz) { bsz = cur[x].size(); bx = x; }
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
        for (int i = 0; i < m; ++i) if ((qks[i].first >> x) & 1u) C[x].push_back(i);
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

vector<pair<int,int>> complement_edges(int n, const vector<pair<int,int>>& e) {
    vector<vector<int>> has(n, vector<int>(n, 0));
    for (auto [u, v] : e) { has[u][v] = has[v][u] = 1; }
    vector<pair<int,int>> res;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (!has[u][v]) res.push_back({u, v});
    return res;
}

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
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; ++i) {
        e.push_back({i, (i + 1) % 5});
        e.push_back({5 + i, (i + 1) % 5});
        e.push_back({5 + i, (i + 4) % 5});
        e.push_back({10, 5 + i});
    }
    return e;
}
vector<pair<int,int>> make_c5_blowup(int k) {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; ++i)
        for (int a = 0; a < k; ++a)
            for (int b = 0; b < k; ++b)
                e.push_back({i * k + a, ((i + 1) % 5) * k + b});
    return e;
}

int main() {
    mt19937 rng(202612045);

    // 1. Random general digraphs on n=5 (200,000 samples)
    cout << "=== 1. Random General Digraphs on n=5 (200,000 samples) ===\n";
    {
        int n = 5, dh_fail = 0, fh_fail = 0;
        for (int t = 0; t < 200000; ++t) {
            Digraph D(n);
            u32 mask = rng() & ((1u << 20) - 1u);
            int idx = 0;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u != v) { if ((mask >> idx) & 1u) D.add_edge(u, v); idx++; }
            auto qks = D.maximal_qk_neighborhoods();
            vector<int> assign;
            if (!solve_dh(n, qks, assign)) {
                dh_fail++;
                auto [lb, ub] = solve_fh_mwu(n, qks, 3000);
                if (ub < 0.999) fh_fail++;
                if (dh_fail <= 3) {
                    print_digraph(D, "n=5 general DH-FAIL");
                    cout << "  FH=[" << lb << ", " << ub << "]\n";
                }
            }
        }
        cout << "n=5 general (200,000): DH_fail=" << dh_fail << ", FH_fail=" << fh_fail << "\n";
    }

    // 2. General (digon-allowed) circulants on n=6..12
    cout << "\n=== 2. Exhaustive General Circulants (digons allowed), n=6..12 ===\n";
    for (int n = 6; n <= 12; ++n) {
        int total = (1 << (n - 1)) - 1;
        int dh_fail = 0, fh_fail = 0;
        for (int mask = 1; mask <= total; ++mask) {
            Digraph D(n);
            for (int j = 1; j < n; ++j)
                if ((mask >> (j - 1)) & 1)
                    for (int i = 0; i < n; ++i) D.add_edge(i, (i + j) % n);
            auto qks = D.maximal_qk_neighborhoods();
            vector<int> assign;
            if (!solve_dh(n, qks, assign)) {
                dh_fail++;
                auto [lb, ub] = solve_fh_mwu(n, qks, 3000);
                if (ub < 0.999) fh_fail++;
                if (dh_fail <= 2) {
                    cout << "  General circulant n=" << n << " mask=" << mask
                         << " DH-FAIL! FH=[" << lb << ", " << ub << "]\n";
                }
            }
        }
        cout << "n=" << n << " general circulants (" << total << "): DH_fail=" << dh_fail << ", FH_fail=" << fh_fail << "\n";
    }

    // 3. alpha(D)=2 complements: Petersen_bar (n=10), C_5[E_2]_bar (n=10), Grotzsch_bar (n=11)
    cout << "\n=== 3. alpha(D)=2 Complement Orientations ===\n";
    auto test_base = [&](const string& name, int n, const vector<pair<int,int>>& edges, int trials) {
        int dh_fail = 0, fh_fail = 0;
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
                if (ub < 0.999) fh_fail++;
                if (dh_fail <= 2) {
                    print_digraph(D, name + " DH-FAIL");
                    cout << "  FH=[" << lb << ", " << ub << "]\n";
                }
            }
        }
        cout << name << " (n=" << n << ", trials=" << trials << "): DH_fail=" << dh_fail << ", FH_fail=" << fh_fail << "\n";
    };

    test_base("Petersen_bar (alpha=2)", 10, complement_edges(10, make_petersen()), 3000);
    test_base("C5[E2]_bar (alpha=2)", 10, complement_edges(10, make_c5_blowup(2)), 3000);
    test_base("Grotzsch_bar (alpha=2)", 11, complement_edges(11, make_grotzsch()), 2000);
    test_base("C5[E2] (blowup)", 10, make_c5_blowup(2), 3000);

    // 4. Non-tournament SA minimizing val_FH with >= 3 non-adjacent pairs
    cout << "\n=== 4. Non-Tournament SA Minimizing val_FH (>= 3 non-adjacent pairs) ===\n";
    for (int n : {7, 8, 9, 10}) {
        double min_ub = 2.0;
        int dh_fail = 0, fh_fail = 0;
        Digraph best_D(n);
        for (int r = 0; r < 20; ++r) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    int k = rng() % 3;
                    if (k == 1) D.add_edge(u, v); else if (k == 2) D.add_edge(v, u);
                }
            while (D.num_nonadj_pairs() < 3) {
                int u = rng() % n, v = rng() % n;
                if (u != v) { D.rem_edge(u, v); D.rem_edge(v, u); }
            }
            auto qks = D.maximal_qk_neighborhoods();
            double cur_ub = solve_fh_mwu(n, qks, 150).second;
            for (int s = 0; s < 350; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                int cur_s = D2.has_edge(u, v) ? 1 : (D2.has_edge(v, u) ? 2 : 0);
                int nxt_s = (cur_s + 1 + (rng() & 1)) % 3;
                D2.rem_edge(u, v); D2.rem_edge(v, u);
                if (nxt_s == 1) D2.add_edge(u, v); else if (nxt_s == 2) D2.add_edge(v, u);
                if (D2.num_nonadj_pairs() < 3) continue;
                auto qks2 = D2.maximal_qk_neighborhoods();
                vector<int> assign;
                bool dh = solve_dh(n, qks2, assign);
                auto [lb2, ub2] = solve_fh_mwu(n, qks2, 150);
                if (!dh) {
                    dh_fail++;
                    auto [lb_hi, ub_hi] = solve_fh_mwu(n, qks2, 4000);
                    if (ub_hi < 0.999) fh_fail++;
                    if (dh_fail <= 2) {
                        print_digraph(D2, "NonTour n=" + to_string(n) + " DH-FAIL");
                        cout << "  FH=[" << lb_hi << ", " << ub_hi << "]\n";
                    }
                }
                if (ub2 < min_ub) {
                    auto [lb_hi, ub_hi] = solve_fh_mwu(n, qks2, 3000);
                    if (ub_hi < min_ub) { min_ub = ub_hi; best_D = D2; }
                }
                double temp = 0.03 * pow(0.05, (double)s / 350);
                if (ub2 < cur_ub || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_ub - ub2) / temp)) {
                    D = move(D2); cur_ub = ub2;
                }
            }
        }
        cout << "NonTour SA n=" << n << ": DH_fail=" << dh_fail << ", FH_fail=" << fh_fail
             << ", min_FH_ub=" << fixed << setprecision(5) << min_ub
             << " (nonadj=" << best_D.num_nonadj_pairs() << ")\n";
    }
    return 0;
}
