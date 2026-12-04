#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u32> out; // bitmask of out-neighbors
    vector<u32> in;  // bitmask of in-neighbors

    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}

    void add_edge(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }

    bool has_edge(int u, int v) const {
        return (out[u] >> v) & 1u;
    }

    u32 closed_out(u32 mask) const {
        u32 res = mask;
        u32 m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            res |= out[u];
            m &= m - 1;
        }
        return res;
    }

    // Enumerate all out-quasi-kernels Q: independent sets with N^{++}[Q] == all_mask
    // Returns unique inclusion-maximal N^+[Q] masks (with representative Q).
    vector<pair<u32, u32>> maximal_qk_neighborhoods() const {
        u32 all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        vector<u32> adj(n);
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i];

        vector<pair<u32, u32>> raw; // (N^+[Q], Q)
        function<void(int, u32, u32, u32)> dfs = [&](int start, u32 Q, u32 forbid, u32 N1) {
            if (Q != 0) {
                u32 N2 = closed_out(N1);
                if (N2 == all_mask) {
                    raw.push_back({N1, Q});
                }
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
            bool dominated = false;
            for (auto& q : res) {
                if ((p.first & q.first) == p.first) {
                    dominated = true;
                    break;
                }
            }
            if (!dominated) res.push_back(p);
        }
        return res;
    }
};

// Solve Deterministic Handshaking (H1)+(H2) via CSP backtracking with forward checking + MRV.
bool solve_deterministic_handshaking(int n, const vector<pair<u32, u32>>& qks, vector<int>& assign) {
    int m = (int)qks.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; ++x) {
        for (int i = 0; i < m; ++i) {
            if ((qks[i].first >> x) & 1u) dom[x].push_back(i);
        }
        if (dom[x].empty()) return false;
    }

    assign.assign(n, -1);
    vector<int> assigned(n, 0);

    function<bool(int, vector<vector<int>>&)> backtrack = [&](int depth, vector<vector<int>>& cur_dom) -> bool {
        if (depth == n) return true;
        int best_x = -1;
        size_t best_sz = 1e9;
        for (int x = 0; x < n; ++x) {
            if (!assigned[x]) {
                if (cur_dom[x].empty()) return false;
                if (cur_dom[x].size() < best_sz) {
                    best_sz = cur_dom[x].size();
                    best_x = x;
                }
            }
        }
        assigned[best_x] = 1;
        for (int qi : cur_dom[best_x]) {
            assign[best_x] = qi;
            u32 cov_x = qks[qi].first;
            vector<vector<int>> next_dom = cur_dom;
            bool ok = true;
            for (int y = 0; y < n; ++y) {
                if (assigned[y]) continue;
                if ((cov_x >> y) & 1u) continue;
                vector<int> filtered;
                for (int qj : next_dom[y]) {
                    if ((qks[qj].first >> best_x) & 1u) filtered.push_back(qj);
                }
                if (filtered.empty()) { ok = false; break; }
                next_dom[y] = move(filtered);
            }
            if (ok && backtrack(depth + 1, next_dom)) return true;
        }
        assigned[best_x] = 0;
        assign[best_x] = -1;
        return false;
    };

    return backtrack(0, dom);
}

struct FHResult {
    double val_lb; // primal feasible t (guaranteed <= val_FH)
    double val_ub; // dual feasible obj (guaranteed >= val_FH)
};

FHResult solve_fh_mwu(int n, const vector<pair<u32, u32>>& qks, int T = 400) {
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
    vector<vector<int>> pair_id(n, vector<int>(n, -1));
    for (int x = 0; x < n; ++x)
        for (int y = x + 1; y < n; ++y) {
            pair_id[x][y] = pair_id[y][x] = (int)pairs.size();
            pairs.push_back({x, y});
        }

    vector<double> W(P, 1.0 / P);
    vector<double> avg_cov(P, 0.0);
    double best_ub = 1e9;
    double eta = sqrt(2.0 * log((double)P + 1.0) / T);

    for (int iter = 0; iter < T; ++iter) {
        vector<int> br(n);
        double dual_val = 0.0;
        for (int x = 0; x < n; ++x) {
            int best_q = C[x][0];
            double best_s = -1.0;
            for (int qi : C[x]) {
                u32 mask = qks[qi].first;
                double s = 0.0;
                for (int y = 0; y < n; ++y) {
                    if (y != x && ((mask >> y) & 1u)) {
                        s += W[pair_id[x][y]];
                    }
                }
                if (s > best_s) { best_s = s; best_q = qi; }
            }
            br[x] = best_q;
            dual_val += best_s;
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

Digraph make_circulant(int n, vector<int> jumps) {
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int j : jumps)
            D.add_edge(i, (i + j) % n);
    return D;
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

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    // 1. Exhaustive all digraphs on n <= 4
    cout << "=== 1. Exhaustive all digraphs on n <= 4 ===\n";
    for (int n = 2; n <= 4; ++n) {
        int E = n * (n - 1);
        vector<pair<int,int>> arcs;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v) arcs.push_back({u, v});
        int total = 1 << E;
        int dh_fail = 0, fh_fail = 0;
        for (int mask = 0; mask < total; ++mask) {
            Digraph D(n);
            for (int i = 0; i < E; ++i)
                if ((mask >> i) & 1) D.add_edge(arcs[i].first, arcs[i].second);
            auto qks = D.maximal_qk_neighborhoods();
            vector<int> assign;
            if (!solve_deterministic_handshaking(n, qks, assign)) {
                dh_fail++;
                auto fh = solve_fh_mwu(n, qks, 2000);
                if (fh.val_ub < 0.999) fh_fail++;
                if (dh_fail <= 3) {
                    print_digraph(D, "n=" + to_string(n) + " DH-fail #" + to_string(dh_fail));
                    cout << "  |Q_max|=" << qks.size() << " FH=[" << fh.val_lb << ", " << fh.val_ub << "]\n";
                }
            }
        }
        cout << "n=" << n << ": total=" << total << ", DH_fail=" << dh_fail << ", FH_fail=" << fh_fail << "\n";
    }

    // 2. Exhaustive all oriented graphs on n = 5 (3^10 = 59,049)
    cout << "\n=== 2. Exhaustive all oriented graphs on n = 5 ===\n";
    {
        int n = 5;
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.push_back({u, v});
        int total = 59049;
        int dh_fail = 0, fh_fail = 0;
        for (int code = 0; code < total; ++code) {
            Digraph D(n);
            int tmp = code;
            for (int i = 0; i < 10; ++i) {
                int s = tmp % 3; tmp /= 3;
                if (s == 1) D.add_edge(pairs[i].first, pairs[i].second);
                else if (s == 2) D.add_edge(pairs[i].second, pairs[i].first);
            }
            auto qks = D.maximal_qk_neighborhoods();
            vector<int> assign;
            if (!solve_deterministic_handshaking(n, qks, assign)) {
                dh_fail++;
                auto fh = solve_fh_mwu(n, qks, 3000);
                if (fh.val_ub < 0.999) fh_fail++;
                if (dh_fail <= 5) {
                    print_digraph(D, "n=5 oriented DH-fail #" + to_string(dh_fail));
                    cout << "  |Q_max|=" << qks.size() << " FH=[" << fh.val_lb << ", " << fh.val_ub << "]\n";
                }
            }
        }
        cout << "n=5 oriented: total=" << total << ", DH_fail=" << dh_fail << ", FH_fail=" << fh_fail << "\n";
    }

    // 3. Named extremal digraphs
    cout << "\n=== 3. Named extremal digraphs ===\n";
    vector<pair<string, Digraph>> named;
    named.push_back({"C7(1,2)", make_circulant(7, {1, 2})});
    named.push_back({"Paley7", make_circulant(7, {1, 2, 4})});
    named.push_back({"C9(1,4)", make_circulant(9, {1, 4})});
    named.push_back({"C11(1,3,4,5)", make_circulant(11, {1, 3, 4, 5})});
    named.push_back({"C11(1,2,3,5)", make_circulant(11, {1, 2, 3, 5})});
    named.push_back({"C13(1,3,4)", make_circulant(13, {1, 3, 4})});
    named.push_back({"C18(1,3,4,7)", make_circulant(18, {1, 3, 4, 7})});
    for (auto& [name, D] : named) {
        auto qks = D.maximal_qk_neighborhoods();
        vector<int> assign;
        bool dh = solve_deterministic_handshaking(D.n, qks, assign);
        auto fh = solve_fh_mwu(D.n, qks, 3000);
        cout << name << " (n=" << D.n << "): |Q_max|=" << qks.size()
             << ", DH=" << (dh ? "PASS" : "FAIL")
             << ", FH=[" << fixed << setprecision(4) << fh.val_lb << ", " << fh.val_ub << "]\n";
    }

    // 4. Random search on tournaments, oriented, general digraphs (n=6..11)
    cout << "\n=== 4. Random search on n = 6..11 ===\n";
    mt19937 rng(20261204);
    auto test_family = [&](const string& label, int n, int trials, int mode) {
        int dh_fail = 0, fh_fail = 0;
        double min_fh_ub = 2.0;
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (mode == 0) {
                        if (rng() & 1) D.add_edge(u, v); else D.add_edge(v, u);
                    } else if (mode == 1) {
                        int r = rng() % 4;
                        if (r == 0) D.add_edge(u, v);
                        else if (r == 1) D.add_edge(v, u);
                    } else if (mode == 2) {
                        int r = rng() % 100;
                        if (r < 35) D.add_edge(u, v);
                        else if (r < 70) D.add_edge(v, u);
                    } else {
                        if (rng() % 100 < 35) D.add_edge(u, v);
                        if (rng() % 100 < 35) D.add_edge(v, u);
                    }
                }
            }
            auto qks = D.maximal_qk_neighborhoods();
            vector<int> assign;
            if (!solve_deterministic_handshaking(n, qks, assign)) {
                dh_fail++;
                auto fh = solve_fh_mwu(n, qks, 3000);
                min_fh_ub = min(min_fh_ub, fh.val_ub);
                if (fh.val_ub < 0.999) fh_fail++;
                if (dh_fail <= 2) {
                    print_digraph(D, label + " DH-fail #" + to_string(dh_fail));
                    cout << "  |Q_max|=" << qks.size() << " FH=[" << fh.val_lb << ", " << fh.val_ub << "]\n";
                }
            }
        }
        cout << label << " (n=" << n << ", trials=" << trials << "): DH_fail=" << dh_fail
             << ", FH_fail=" << fh_fail;
        if (dh_fail > 0) cout << ", min_FH_ub=" << fixed << setprecision(4) << min_fh_ub;
        cout << "\n";
    };

    for (int n = 6; n <= 11; ++n) {
        test_family("Tournament", n, 5000, 0);
    }
    for (int n = 6; n <= 10; ++n) {
        test_family("Oriented(0.5)", n, 3000, 1);
        test_family("Oriented(0.7)", n, 3000, 2);
        test_family("General(0.35)", n, 3000, 3);
    }

    return 0;
}
