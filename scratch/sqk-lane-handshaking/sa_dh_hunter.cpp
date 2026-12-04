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

    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }

    bool is_indom_free() const {
        for (int w = 0; w < n; ++w) {
            u32 m = out[w];
            while (m) {
                int v = __builtin_ctz(m);
                if ((in[w] & ~in[v]) == 0) return false;
                m &= m - 1;
            }
        }
        return true;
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

// Compute FH upper/lower bound via MWU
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

// Compute how "tight" DH is: minimum over x of |C(x)| + min_FH_ub
int main() {
    cout << "=== 1. Exhaustive Oriented Circulants C_n(S), n = 6..15 ===\n";
    for (int n = 6; n <= 15; ++n) {
        int half = (n - 1) / 2;
        int total_codes = 1;
        for (int i = 0; i < half; ++i) total_codes *= 3;
        int tested = 0, dh_fail = 0, fh_fail = 0;
        double min_ub = 2.0;
        vector<int> best_jumps;
        for (int code = 1; code < total_codes; ++code) {
            vector<int> jumps;
            int tmp = code;
            for (int d = 1; d <= half; ++d) {
                int s = tmp % 3; tmp /= 3;
                if (s == 1) jumps.push_back(d);
                else if (s == 2) jumps.push_back(n - d);
            }
            if (jumps.empty()) continue;
            // Skip if not connected? No, test all!
            Digraph D(n);
            for (int i = 0; i < n; ++i)
                for (int j : jumps) D.add_edge(i, (i + j) % n);
            // Quick filter: only skip if n>=14 and too sparse (huge independent sets)
            if (n >= 14 && (int)jumps.size() <= 2) continue;
            auto qks = D.maximal_qk_neighborhoods();
            tested++;
            vector<int> assign;
            bool dh = solve_dh(n, qks, assign);
            if (!dh) {
                dh_fail++;
                auto [lb, ub] = solve_fh_mwu(n, qks, 3000);
                if (ub < min_ub) { min_ub = ub; best_jumps = jumps; }
                if (ub < 0.999) fh_fail++;
                if (dh_fail <= 3) {
                    cout << "  CIRCULANT DH-FAIL! n=" << n << " jumps={";
                    for (size_t k = 0; k < jumps.size(); ++k) cout << (k ? "," : "") << jumps[k];
                    cout << "} |Q_max|=" << qks.size() << " FH=[" << fixed << setprecision(5) << lb << ", " << ub << "]\n";
                }
            }
        }
        cout << "n=" << n << ": tested=" << tested << ", DH_fail=" << dh_fail << ", FH_fail=" << fh_fail;
        if (dh_fail > 0) cout << ", min_FH_ub=" << fixed << setprecision(5) << min_ub;
        cout << "\n";
    }

    cout << "\n=== 2. Targeted DH-Hunter SA (minimizing |Q_max| + val_FH, forcing source-free & indom-free) ===\n";
    mt19937 rng(987654321);
    auto hunt = [&](const string& label, int n, int mode, int restarts, int steps) {
        // mode 0: general, mode 1: oriented, mode 2: alpha<=2 (complement triangle-free), mode 3: triangle-free oriented
        int dh_fails = 0, fh_fails = 0;
        double min_ub = 2.0;
        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            if (mode == 2) {
                // Build alpha<=2 by starting with complete graph and removing triangle-free edges
                vector<u32> nonadj(n, 0);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if ((rng() % 100 < 35) && ((nonadj[u] & nonadj[v]) == 0)) {
                            nonadj[u] |= (1u << v);
                            nonadj[v] |= (1u << u);
                        } else {
                            if (rng() & 1) D.add_edge(u, v); else D.add_edge(v, u);
                        }
                    }
            } else if (mode == 3) {
                // Triangle-free oriented
                vector<u32> adj(n, 0);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if ((rng() % 100 < 45) && ((adj[u] & adj[v]) == 0)) {
                            adj[u] |= (1u << v); adj[v] |= (1u << u);
                            if (rng() & 1) D.add_edge(u, v); else D.add_edge(v, u);
                        }
                    }
            } else {
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (mode == 1) {
                            int k = rng() % 3;
                            if (k == 1) D.add_edge(u, v); else if (k == 2) D.add_edge(v, u);
                        } else {
                            if (rng() % 100 < 40) D.add_edge(u, v);
                            if (rng() % 100 < 40) D.add_edge(v, u);
                        }
                    }
            }
            auto eval = [&](const Digraph& G, bool& dh_ok, double& ub_out) -> double {
                auto qks = G.maximal_qk_neighborhoods();
                vector<int> assign;
                dh_ok = solve_dh(n, qks, assign);
                auto [lb, ub] = solve_fh_mwu(n, qks, 120);
                ub_out = ub;
                // Score: strongly prefer DH fail, then low ub, then small min |C(x)|, then source-free & indom-free
                int min_cx = 1000;
                for (int x = 0; x < n; ++x) {
                    int c = 0;
                    for (auto& q : qks) if ((q.first >> x) & 1u) c++;
                    min_cx = min(min_cx, c);
                }
                double pen = 0.0;
                if (!G.is_source_free()) pen += 0.2;
                if (!G.is_indom_free()) pen += 0.1;
                return ub + 0.01 * min_cx + 0.002 * qks.size() + pen - (dh_ok ? 0.0 : 1.0);
            };
            bool cur_dh; double cur_ub;
            double cur_sc = eval(D, cur_dh, cur_ub);
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if (mode == 2) {
                    bool adj_uv = D2.has_edge(u, v) || D2.has_edge(v, u);
                    if (adj_uv && (rng() % 3 == 0)) {
                        // Try removing edge (u,v) if complement stays triangle-free
                        u32 nu = 0, nv = 0;
                        for (int w = 0; w < n; ++w) {
                            if (w != u && !D2.has_edge(u, w) && !D2.has_edge(w, u)) nu |= (1u << w);
                            if (w != v && !D2.has_edge(v, w) && !D2.has_edge(w, v)) nv |= (1u << w);
                        }
                        if ((nu & nv) == 0) { D2.rem_edge(u, v); D2.rem_edge(v, u); }
                        else continue;
                    } else {
                        int k = rng() % 2;
                        D2.rem_edge(u, v); D2.rem_edge(v, u);
                        if (k == 0) D2.add_edge(u, v); else D2.add_edge(v, u);
                    }
                } else if (mode == 3) {
                    bool adj_uv = D2.has_edge(u, v) || D2.has_edge(v, u);
                    if (!adj_uv) {
                        u32 au = D2.out[u] | D2.in[u], av = D2.out[v] | D2.in[v];
                        if ((au & av) == 0) {
                            if (rng() & 1) D2.add_edge(u, v); else D2.add_edge(v, u);
                        } else continue;
                    } else {
                        int k = rng() % 3;
                        D2.rem_edge(u, v); D2.rem_edge(v, u);
                        if (k == 1) D2.add_edge(u, v); else if (k == 2) D2.add_edge(v, u);
                    }
                } else if (mode == 1) {
                    int cur_s = D2.has_edge(u, v) ? 1 : (D2.has_edge(v, u) ? 2 : 0);
                    int nxt_s = (cur_s + 1 + (rng() & 1)) % 3;
                    D2.rem_edge(u, v); D2.rem_edge(v, u);
                    if (nxt_s == 1) D2.add_edge(u, v); else if (nxt_s == 2) D2.add_edge(v, u);
                } else {
                    if (D2.has_edge(u, v)) D2.rem_edge(u, v); else D2.add_edge(u, v);
                }
                bool nxt_dh; double nxt_ub;
                double nxt_sc = eval(D2, nxt_dh, nxt_ub);
                if (!nxt_dh) {
                    dh_fails++;
                    auto qks2 = D2.maximal_qk_neighborhoods();
                    auto [lb_hi, ub_hi] = solve_fh_mwu(n, qks2, 4000);
                    min_ub = min(min_ub, ub_hi);
                    if (ub_hi < 0.999) fh_fails++;
                    if (dh_fails <= 3) {
                        print_digraph(D2, label + " DH-FAIL!");
                        cout << "  |Q_max|=" << qks2.size() << " FH=[" << fixed << setprecision(5)
                             << lb_hi << ", " << ub_hi << "]\n";
                    }
                }
                double temp = 0.04 * pow(0.05, (double)s / steps);
                if (nxt_sc < cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - nxt_sc) / temp)) {
                    D = move(D2); cur_sc = nxt_sc; cur_dh = nxt_dh; cur_ub = nxt_ub;
                }
            }
        }
        cout << "Hunt " << label << " (n=" << n << "): DH_fails=" << dh_fails
             << ", FH_fails=" << fh_fails;
        if (dh_fails > 0) cout << ", min_FH_ub=" << fixed << setprecision(5) << min_ub;
        cout << "\n";
    };

    hunt("Oriented", 8, 1, 25, 400);
    hunt("Oriented", 9, 1, 20, 400);
    hunt("Oriented", 10, 1, 15, 350);
    hunt("General", 8, 0, 20, 400);
    hunt("General", 9, 0, 15, 350);
    hunt("Alpha<=2", 8, 2, 20, 400);
    hunt("Alpha<=2", 9, 2, 20, 400);
    hunt("Alpha<=2", 10, 2, 15, 350);
    hunt("TriFree", 10, 3, 15, 350);

    return 0;
}
