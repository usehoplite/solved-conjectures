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
    vector<pair<u32, u32>> maximal_qks() const {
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
    double bipartisan_cov_val(int x, const vector<pair<u32, u32>>& qks, int T = 300) const {
        u32 req = (1u << x) | out[x];
        u32 Mx = ((1u << n) - 1u) & ~(req | in[x]);
        vector<u32> cands;
        for (auto& q : qks) if ((q.first & req) == req) cands.push_back(q.first);
        if (cands.empty()) return -1.0;
        if (Mx == 0) return 1.0;
        vector<int> mverts;
        for (int y = 0; y < n; ++y) if ((Mx >> y) & 1u) mverts.push_back(y);
        int k = (int)mverts.size();
        vector<double> W(k, 1.0 / k);
        double best_ub = 1e9;
        double eta = sqrt(2.0 * log((double)k + 1.0) / T);
        for (int it = 0; it < T; ++it) {
            u32 bmask = cands[0]; double bs = -1.0;
            for (u32 cm : cands) {
                double s = 0.0;
                for (int i = 0; i < k; ++i) if ((cm >> mverts[i]) & 1u) s += W[i];
                if (s > bs) { bs = s; bmask = cm; }
            }
            best_ub = min(best_ub, bs);
            double sumW = 0.0;
            for (int i = 0; i < k; ++i) {
                int c = (bmask >> mverts[i]) & 1u;
                W[i] *= exp(-eta * c);
                sumW += W[i];
            }
            for (int i = 0; i < k; ++i) W[i] /= sumW;
        }
        return best_ub;
    }
};

void print_digraph(const Digraph& D, const string& name) {
    cout << "Digraph " << name << " (n=" << D.n << "): edges = [";
    bool first = true;
    for (int u = 0; u < D.n; ++u) for (int v = 0; v < D.n; ++v)
        if (D.has_edge(u, v)) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first = false; }
    cout << "]\n";
}

int main() {
    mt19937 rng(99887766);

    auto attack = [&](const string& label, int n, int mode, int restarts, int steps) {
        int sf_if = 0, fail_1out = 0, fail_bip = 0;
        double min_bip = 1.0;
        Digraph best_D(n);
        int best_x = -1;
        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            if (mode == 2) {
                vector<u32> nonadj(n, 0);
                for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) {
                    if ((rng() % 100 < 35) && ((nonadj[u] & nonadj[v]) == 0)) {
                        nonadj[u] |= (1u << v); nonadj[v] |= (1u << u);
                    } else {
                        int k = rng() % 5;
                        if (k < 2) D.add_edge(u, v);
                        else if (k < 4) D.add_edge(v, u);
                        else { D.add_edge(u, v); D.add_edge(v, u); }
                    }
                }
            } else {
                for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) {
                    if (mode == 0) {
                        int k = rng() % 3;
                        if (k == 1) D.add_edge(u, v); else if (k == 2) D.add_edge(v, u);
                    } else {
                        if (rng() % 100 < 40) D.add_edge(u, v);
                        if (rng() % 100 < 40) D.add_edge(v, u);
                    }
                }
            }
            auto eval = [&](const Digraph& G, double& mv_out, int& wx_out) -> double {
                auto qks = G.maximal_qks();
                double mv = 1.0; wx_out = 0;
                for (int x = 0; x < n; ++x) {
                    double v = G.bipartisan_cov_val(x, qks, 120);
                    if (v < mv) { mv = v; wx_out = x; }
                }
                mv_out = mv;
                double pen = 0.0;
                if (!G.is_source_free()) pen += 3.0;
                if (!G.is_indom_free()) pen += 3.0;
                return mv + pen;
            };
            double cur_mv; int cur_wx;
            double cur_sc = eval(D, cur_mv, cur_wx);
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if (mode == 0) {
                    int cur_s = D2.has_edge(u, v) ? 1 : (D2.has_edge(v, u) ? 2 : 0);
                    int nxt_s = (cur_s + 1 + (rng() & 1)) % 3;
                    D2.rem_edge(u, v); D2.rem_edge(v, u);
                    if (nxt_s == 1) D2.add_edge(u, v); else if (nxt_s == 2) D2.add_edge(v, u);
                } else if (mode == 1) {
                    if (D2.has_edge(u, v)) D2.rem_edge(u, v); else D2.add_edge(u, v);
                } else {
                    bool adj_uv = D2.has_edge(u, v) || D2.has_edge(v, u);
                    if (adj_uv && (rng() % 4 == 0)) {
                        u32 nu = 0, nv = 0;
                        for (int w = 0; w < n; ++w) {
                            if (w != u && !D2.has_edge(u, w) && !D2.has_edge(w, u)) nu |= (1u << w);
                            if (w != v && !D2.has_edge(v, w) && !D2.has_edge(w, v)) nv |= (1u << w);
                        }
                        if ((nu & nv) == 0) { D2.rem_edge(u, v); D2.rem_edge(v, u); }
                        else continue;
                    } else {
                        int k = rng() % 5;
                        D2.rem_edge(u, v); D2.rem_edge(v, u);
                        if (k < 2) D2.add_edge(u, v);
                        else if (k < 4) D2.add_edge(v, u);
                        else { D2.add_edge(u, v); D2.add_edge(v, u); }
                    }
                }
                double nxt_mv; int nxt_wx;
                double nxt_sc = eval(D2, nxt_mv, nxt_wx);
                if (D2.is_source_free() && D2.is_indom_free()) {
                    sf_if++;
                    if (nxt_mv < 0) fail_1out++;
                    if (nxt_mv < 0.499) {
                        auto qks2 = D2.maximal_qks();
                        double vhi = D2.bipartisan_cov_val(nxt_wx, qks2, 3000);
                        if (vhi < 0.499) {
                            fail_bip++;
                            if (vhi < min_bip) { min_bip = vhi; best_D = D2; best_x = nxt_wx; }
                        }
                    } else if (nxt_mv < min_bip) {
                        min_bip = nxt_mv; best_D = D2; best_x = nxt_wx;
                    }
                }
                double temp = 0.05 * pow(0.05, (double)s / steps);
                if (nxt_sc < cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - nxt_sc) / temp)) {
                    D = move(D2); cur_sc = nxt_sc;
                }
            }
        }
        cout << label << " (n=" << n << "): sf_if=" << sf_if
             << ", fail_1out=" << fail_1out << ", fail_BipCov=" << fail_bip
             << ", min_bip=" << fixed << setprecision(4) << min_bip << "\n";
        if (min_bip < 0.499) {
            print_digraph(best_D, label + " n=" + to_string(n) + " FAIL (x=" + to_string(best_x) + ")");
        }
    };

    attack("Oriented", 6, 0, 30, 350);
    attack("Oriented", 7, 0, 30, 350);
    attack("Oriented", 8, 0, 25, 350);
    attack("Oriented", 9, 0, 20, 300);
    attack("General(digons)", 6, 1, 30, 350);
    attack("General(digons)", 7, 1, 30, 350);
    attack("General(digons)", 8, 1, 25, 300);
    attack("Alpha<=2(digons)", 7, 2, 30, 350);
    attack("Alpha<=2(digons)", 8, 2, 25, 350);
    attack("Alpha<=2(digons)", 9, 2, 20, 300);
    return 0;
}
