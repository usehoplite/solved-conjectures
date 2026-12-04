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
    vector<pair<u32, u32>> all_qks() const {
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
        return raw;
    }
    double bipartisan_cov_val(int x, const vector<pair<u32, u32>>& qks, int T = 400) const {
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
    mt19937 rng(55443322);

    auto hunt_blocked = [&](const string& label, int n, int mode, int restarts, int steps) {
        // mode 0: oriented, mode 1: general, mode 2: alpha<=2 oriented
        int found_blocked_sf_if = 0, fail_1out = 0, fail_bip = 0;
        double min_bip = 1.0;
        Digraph best_D(n);
        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            if (mode == 2) {
                vector<u32> nonadj(n, 0);
                for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) {
                    if ((rng() % 100 < 35) && ((nonadj[u] & nonadj[v]) == 0)) {
                        nonadj[u] |= (1u << v); nonadj[v] |= (1u << u);
                    } else {
                        if (rng() & 1) D.add_edge(u, v); else D.add_edge(v, u);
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
            auto eval = [&](const Digraph& G, int& cnt0, double& bv0) -> double {
                auto qks = G.all_qks();
                cnt0 = 0;
                for (auto& q : qks) if (q.second & 1u) cnt0++;
                bv0 = G.bipartisan_cov_val(0, qks, 150);
                double pen = 0.0;
                if (!G.is_source_free()) pen += 5.0;
                if (!G.is_indom_free()) pen += 5.0;
                return pen + 0.5 * cnt0 + bv0;
            };
            int cur_c0; double cur_bv0;
            double cur_sc = eval(D, cur_c0, cur_bv0);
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
                    if (adj_uv && (rng() % 3 == 0)) {
                        u32 nu = 0, nv = 0;
                        for (int w = 0; w < n; ++w) {
                            if (w != u && !D2.has_edge(u, w) && !D2.has_edge(w, u)) nu |= (1u << w);
                            if (w != v && !D2.has_edge(v, w) && !D2.has_edge(w, v)) nv |= (1u << w);
                        }
                        if ((nu & nv) == 0) { D2.rem_edge(u, v); D2.rem_edge(v, u); }
                        else continue;
                    } else {
                        D2.rem_edge(u, v); D2.rem_edge(v, u);
                        if (rng() & 1) D2.add_edge(u, v); else D2.add_edge(v, u);
                    }
                }
                int nxt_c0; double nxt_bv0;
                double nxt_sc = eval(D2, nxt_c0, nxt_bv0);
                if (nxt_c0 == 0 && D2.is_source_free() && D2.is_indom_free()) {
                    found_blocked_sf_if++;
                    auto qks2 = D2.all_qks();
                    double vhi = D2.bipartisan_cov_val(0, qks2, 2000);
                    if (vhi < 0) {
                        fail_1out++;
                        if (fail_1out == 1) print_digraph(D2, label + " n=" + to_string(n) + " BLOCKED FAIL 1-out!");
                    }
                    if (vhi < 0.499) {
                        fail_bip++;
                        if (vhi < min_bip) { min_bip = vhi; best_D = D2; }
                    } else if (vhi < min_bip) {
                        min_bip = vhi; best_D = D2;
                    }
                }
                double temp = 0.2 * pow(0.05, (double)s / steps);
                if (nxt_sc < cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - nxt_sc) / temp)) {
                    D = move(D2); cur_sc = nxt_sc;
                }
            }
        }
        cout << label << " (n=" << n << "): blocked_sf_if=" << found_blocked_sf_if
             << ", fail_1out=" << fail_1out << ", fail_BipCov=" << fail_bip
             << ", min_bip=" << fixed << setprecision(4) << min_bip << "\n";
        if (min_bip < 0.499 && fail_1out == 0) {
            print_digraph(best_D, label + " n=" + to_string(n) + " BLOCKED FAIL BipCov");
        }
    };

    hunt_blocked("Oriented", 7, 0, 40, 400);
    hunt_blocked("Oriented", 8, 0, 40, 400);
    hunt_blocked("General", 7, 1, 40, 400);
    hunt_blocked("Alpha<=2", 7, 2, 40, 400);
    hunt_blocked("Alpha<=2", 8, 2, 40, 400);
    hunt_blocked("Alpha<=2", 9, 2, 30, 350);
    return 0;
}
