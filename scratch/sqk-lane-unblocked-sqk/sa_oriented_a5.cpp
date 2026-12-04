#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct OrientedDigraph {
    int n;
    vector<uint32_t> out, in;
    OrientedDigraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}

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
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }

    void enum_qks(uint32_t Vmask, vector<uint32_t>& qks) const {
        qks.clear();
        if (Vmask == 0) { qks.push_back(0); return; }

        uint32_t npp[20];
        uint32_t adj[20];
        int verts[20], k = 0;
        for (int v = 0; v < n; ++v) {
            if ((Vmask >> v) & 1u) verts[k++] = v;
        }
        for (int i = 0; i < k; ++i) {
            int v = verts[i];
            uint32_t r = (1u << v) | (out[v] & Vmask);
            uint32_t m = out[v] & Vmask;
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                r |= (out[u] & Vmask);
            }
            npp[i] = r;
            adj[i] = (out[v] | in[v]) & Vmask;
        }

        uint32_t forced = 0;
        for (int i = 0; i < k; ++i) {
            int v = verts[i];
            if ((in[v] & Vmask) == 0) forced |= (1u << v);
        }
        uint32_t forced_cov = 0;
        uint32_t forced_forb = 0;
        for (int i = 0; i < k; ++i) {
            int v = verts[i];
            if ((forced >> v) & 1u) {
                forced_cov |= npp[i];
                forced_forb |= adj[i];
            }
        }
        uint32_t avail = Vmask & ~forced & ~forced_forb;

        auto dfs = [&](auto&& self, uint32_t cur, uint32_t cov, uint32_t rem) -> void {
            uint32_t uncov = Vmask & ~cov;
            if (uncov == 0) {
                qks.push_back(cur);
                return;
            }
            int best_cnt = 1000;
            uint32_t best_cands = 0;
            uint32_t mu = uncov;
            while (mu) {
                int u = __builtin_ctz(mu);
                mu &= mu - 1;
                uint32_t cands = 0;
                int cnt = 0;
                for (int i = 0; i < k; ++i) {
                    int v = verts[i];
                    if (((rem >> v) & 1u) && ((npp[i] >> u) & 1u)) {
                        cands |= (1u << v);
                        ++cnt;
                    }
                }
                if (cnt == 0) return;
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_cands = cands;
                    if (cnt == 1) break;
                }
            }
            uint32_t mc = best_cands;
            uint32_t rem_cur = rem;
            while (mc) {
                int v = __builtin_ctz(mc);
                mc &= mc - 1;
                int iv = 0;
                while (verts[iv] != v) ++iv;
                self(self, cur | (1u << v), cov | npp[iv], rem_cur & ~(1u << v) & ~adj[iv]);
                rem_cur &= ~(1u << v);
            }
        };

        dfs(dfs, forced, forced_cov, avail);
    }

    void enum_nonempty_is(uint32_t Umask, vector<uint32_t>& is_list) const {
        is_list.clear();
        int verts[20], k = 0;
        for (int v = 0; v < n; ++v) if ((Umask >> v) & 1u) verts[k++] = v;
        uint32_t adj[20];
        for (int i = 0; i < k; ++i) adj[i] = (out[verts[i]] | in[verts[i]]) & Umask;

        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forb) -> void {
            if (idx == k) {
                if (cur) is_list.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forb);
            int v = verts[idx];
            if (!((forb >> v) & 1u)) {
                self(self, idx + 1, cur | (1u << v), forb | adj[idx]);
            }
        };
        dfs(dfs, 0, 0, 0);
    }

    vector<uint32_t> a5_pruned_q_projections(uint32_t Qmask) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t Umask = all & ~Qmask;

        uint32_t npp_full[20];
        for (int v = 0; v < n; ++v) {
            uint32_t r = (1u << v) | out[v];
            uint32_t m = out[v];
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                r |= out[u];
            }
            npp_full[v] = r;
        }

        vector<uint32_t> is_list;
        enum_nonempty_is(Umask, is_list);

        vector<uint32_t> qks_H;
        vector<uint32_t> raw_projs;
        raw_projs.reserve(256);

        for (uint32_t S : is_list) {
            uint32_t NpS_closed = S;
            uint32_t ms = S;
            while (ms) {
                int v = __builtin_ctz(ms);
                ms &= ms - 1;
                NpS_closed |= out[v];
            }
            uint32_t Hmask = all & ~NpS_closed;
            enum_qks(Hmask, qks_H);
            for (uint32_t Qp : qks_H) {
                uint32_t NpQp = 0;
                uint32_t mq = Qp;
                while (mq) {
                    int v = __builtin_ctz(mq);
                    mq &= mq - 1;
                    NpQp |= out[v];
                }
                uint32_t L = Qp | (S & ~NpQp);
                uint32_t L_out = L & ~Qmask;
                uint32_t L_in = L & Qmask;

                uint32_t base_cov = 0;
                uint32_t mo = L_out;
                while (mo) {
                    int v = __builtin_ctz(mo);
                    mo &= mo - 1;
                    base_cov |= npp_full[v];
                }
                if (base_cov == all) {
                    return {0u};
                }

                int qv[20], qk = 0;
                uint32_t mi = L_in;
                while (mi) {
                    int v = __builtin_ctz(mi);
                    mi &= mi - 1;
                    qv[qk++] = v;
                }
                uint32_t lim = 1u << qk;
                for (uint32_t sub = 1; sub < lim; ++sub) {
                    uint32_t cov = base_cov;
                    uint32_t R = 0;
                    for (int i = 0; i < qk; ++i) {
                        if ((sub >> i) & 1u) {
                            cov |= npp_full[qv[i]];
                            R |= (1u << qv[i]);
                        }
                    }
                    if (cov == all) {
                        raw_projs.push_back(R);
                    }
                }
            }
        }

        sort(raw_projs.begin(), raw_projs.end());
        raw_projs.erase(unique(raw_projs.begin(), raw_projs.end()), raw_projs.end());
        vector<uint32_t> minimal;
        for (uint32_t p : raw_projs) {
            bool dominated = false;
            for (uint32_t q : raw_projs) {
                if (q != p && (q & p) == q) { dominated = true; break; }
            }
            if (!dominated) minimal.push_back(p);
        }
        return minimal;
    }
};

double estimate_minimax_val(int n, uint32_t Qmask, const vector<uint32_t>& projs, vector<double>& out_w) {
    if (projs.empty()) return 1.0;
    for (uint32_t p : projs) if (p == 0) return 0.0;

    vector<int> qverts;
    for (int v = 0; v < n; ++v) if ((Qmask >> v) & 1u) qverts.push_back(v);
    int m = (int)qverts.size();
    int k = (int)projs.size();

    vector<uint32_t> mat(k, 0);
    for (int j = 0; j < k; ++j) {
        uint32_t row = 0;
        for (int i = 0; i < m; ++i) {
            if ((projs[j] >> qverts[i]) & 1u) row |= (1u << i);
        }
        mat[j] = row;
    }

    vector<double> w(m, 1.0 / m);
    vector<double> avg_w(m, 0.0);
    double best_val = 0.0;
    out_w.assign(m, 1.0 / m);

    int iters = 250;
    for (int t = 1; t <= iters; ++t) {
        int best_j = 0;
        double min_dot = 1e9;
        for (int j = 0; j < k; ++j) {
            double d = 0.0;
            uint32_t r = mat[j];
            for (int i = 0; i < m; ++i) if ((r >> i) & 1u) d += w[i];
            if (d < min_dot) { min_dot = d; best_j = j; }
        }
        if (min_dot > best_val) {
            best_val = min_dot;
            out_w = w;
        }
        for (int i = 0; i < m; ++i) avg_w[i] += w[i];

        double eta = sqrt(2.0 * log((double)m + 1.0) / (double)t) * 0.8;
        uint32_t r = mat[best_j];
        double sum = 0.0;
        for (int i = 0; i < m; ++i) {
            if ((r >> i) & 1u) w[i] *= exp(eta);
            sum += w[i];
        }
        for (int i = 0; i < m; ++i) w[i] /= sum;
    }

    double inv = 1.0 / iters;
    for (int i = 0; i < m; ++i) avg_w[i] *= inv;
    double avg_min = 1e9;
    for (int j = 0; j < k; ++j) {
        double d = 0.0;
        uint32_t r = mat[j];
        for (int i = 0; i < m; ++i) if ((r >> i) & 1u) d += avg_w[i];
        if (d < avg_min) avg_min = d;
    }
    if (avg_min > best_val) {
        best_val = avg_min;
        out_w = avg_w;
    }
    return best_val;
}

void print_witness(const OrientedDigraph& D, uint32_t Qmask, double val, const vector<double>& w) {
    cout << "!!! ORIENTED A5-PRUNED WITNESS n=" << D.n << " val=" << val << " Q={";
    bool f = true;
    for (int v = 0; v < D.n; ++v) if ((Qmask >> v) & 1u) { if (!f) cout << ","; cout << v; f = false; }
    cout << "} w=[";
    for (size_t i = 0; i < w.size(); ++i) { if (i) cout << ","; cout << w[i]; }
    cout << "] arcs=[";
    f = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
    cout << "]\n";
}

int main() {
    cout << "=== SA ATTACK ON ORIENTED A5-PRUNED(OPT-IS) (n=6..14) ===\n";
    mt19937_64 rng(987654321ULL);

    vector<pair<int,int>> configs = {
        {6, 3}, {7, 3}, {7, 4}, {8, 3}, {8, 4}, {8, 5},
        {9, 3}, {9, 4}, {9, 5}, {10, 3}, {10, 4}, {10, 5}, {10, 6},
        {11, 4}, {11, 5}, {11, 6}, {12, 4}, {12, 5}, {12, 6},
        {13, 5}, {13, 6}, {14, 5}, {14, 7}
    };

    for (auto [n, qsz] : configs) {
        int usz = n - qsz;
        uint32_t Qmask = 0;
        for (int i = usz; i < n; ++i) Qmask |= (1u << i);

        double global_best = -1.0;
        OrientedDigraph best_D(n);
        vector<double> best_w;
        bool found_ce = false;

        int restarts = (n <= 10) ? 25 : ((n <= 12) ? 15 : 8);
        int steps = (n <= 10) ? 1200 : ((n <= 12) ? 600 : 250);

        for (int r = 0; r < restarts && !found_ce; ++r) {
            OrientedDigraph D(n);
            for (int i = 0; i < usz; ++i) {
                for (int j = i + 1; j < usz; ++j) {
                    if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);
                }
            }
            for (int q = usz; q < n; ++q) {
                int u0 = (q - usz) % usz;
                D.add_arc(u0, q);
                for (int u = 0; u < usz; ++u) {
                    if (u == u0) continue;
                    int x = rng() % 10;
                    if (x < 3) D.add_arc(u, q);
                    else if (x < 7) D.add_arc(q, u);
                }
            }
            for (int v = 0; v < n; ++v) {
                if (D.in[v] == 0) {
                    int u = (v < usz) ? ((v + 1) % usz) : (rng() % usz);
                    D.del_arc(v, u);
                    D.add_arc(u, v);
                }
            }

            vector<double> cur_w;
            auto projs = D.a5_pruned_q_projections(Qmask);
            double cur_val = estimate_minimax_val(n, Qmask, projs, cur_w);
            if (cur_val > global_best) { global_best = cur_val; best_D = D; best_w = cur_w; }

            for (int st = 0; st < steps; ++st) {
                double T = 0.08 * pow(0.05, (double)st / steps);
                int u = rng() % n;
                int v = rng() % (n - 1);
                if (v >= u) ++v;
                if (u >= usz && v >= usz) { u = rng() % usz; }

                bool had_uv = D.has_arc(u, v);
                bool had_vu = D.has_arc(v, u);
                int mv = rng() % 3;
                if (mv == 0) {
                    if (had_uv) D.del_arc(u, v);
                    else { D.del_arc(v, u); D.add_arc(u, v); }
                } else if (mv == 1) {
                    if (had_uv) { D.del_arc(u, v); D.add_arc(v, u); }
                    else if (had_vu) { D.del_arc(v, u); D.add_arc(u, v); }
                    else D.add_arc(u, v);
                } else {
                    if (had_uv) D.del_arc(u, v);
                    else if (had_vu) D.del_arc(v, u);
                    else D.add_arc(v, u);
                }

                if (!D.is_source_free()) {
                    if (had_uv) D.add_arc(u, v); else D.del_arc(u, v);
                    if (had_vu) D.add_arc(v, u); else D.del_arc(v, u);
                    continue;
                }

                auto new_projs = D.a5_pruned_q_projections(Qmask);
                vector<double> new_w;
                double new_val = estimate_minimax_val(n, Qmask, new_projs, new_w);
                if (new_val > global_best) {
                    global_best = new_val;
                    best_D = D;
                    best_w = new_w;
                }
                if (new_val > 0.5005) {
                    found_ce = true;
                    print_witness(D, Qmask, new_val, new_w);
                    break;
                }

                double diff = new_val - cur_val;
                if (diff >= 0 || exp(diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                    cur_val = new_val;
                } else {
                    if (had_uv) D.add_arc(u, v); else D.del_arc(u, v);
                    if (had_vu) D.add_arc(v, u); else D.del_arc(v, u);
                }
            }
        }
        if (!found_ce) {
            cout << "  (n=" << n << ", |Q|=" << qsz << "): 0 CEs | best val=" << global_best << "\n";
        }
    }
    return 0;
}
