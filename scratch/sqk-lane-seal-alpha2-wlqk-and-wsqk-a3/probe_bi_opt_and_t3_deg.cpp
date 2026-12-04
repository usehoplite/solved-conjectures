#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n_ = 0) : n(n_) { for (int i = 0; i < 20; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const { for (int i = 0; i < n; ++i) if (in[i] == 0) return false; return true; }
    int max_out() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, __builtin_popcount(out[i])); return m; }
    int max_in() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, __builtin_popcount(in[i])); return m; }
    bool is_sc() const {
        uint32_t all = (1u << n) - 1u;
        for (int s = 0; s < n; ++s) {
            uint32_t vis = 1u << s, q = 1u << s;
            while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
            if (vis != all) return false;
        }
        return true;
    }
    bool alpha_le(int k) const {
        uint32_t adj[20];
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i] | (1u << i);
        uint32_t all = (1u << n) - 1u;
        auto dfs = [&](auto&& self, uint32_t avail, int sz) -> bool {
            if (sz > k) return false;
            if (sz + __builtin_popcount(avail) <= k) return true;
            while (avail) { int v = __builtin_ctz(avail); avail &= avail - 1; if (!self(self, avail & ~adj[v], sz + 1)) return false; }
            return true;
        };
        return dfs(dfs, all, 0);
    }
};

// Part 1: Adversarial gradient optimization of w under Heavy-IS to minimize B(I*)-heavy-QK
void run_bi_adv(mt19937& rng) {
    cout << "=== Part 1: Gradient-adversarial B(I*)-heavy-QK under Heavy-IS (alpha<=2, SC) ===\n";
    double g_min = 1e9;
    int g_cnt = 0;
    Digraph gD; vector<double> gW;

    for (int n : {7, 8, 9, 10, 11}) {
        double min_bq = 1e9; int cnt = 0;
        for (int tr = 0; tr < 300; ++tr) {
            Digraph D(n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            for (int t = 0; t < 2 * n * n; ++t) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !D.has_arc(u, v)) continue;
                D.del_arc(u, v);
                if (!D.alpha_le(2) || !D.is_sc()) D.add_arc(u, v);
            }
            if (!D.is_sc() || !D.alpha_le(2)) continue;
            uint32_t all = (1u << n) - 1u;
            uint32_t reach2[20];
            for (int u = 0; u < n; ++u) {
                uint32_t r = (1u << u) | D.out[u], m = D.out[u];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= D.out[x]; }
                reach2[u] = r;
            }
            vector<uint32_t> indep, is_out;
            vector<pair<uint32_t,uint32_t>> qks;
            for (int u = 0; u < n; ++u) {
                indep.push_back(1u << u); is_out.push_back(D.out[u]);
                if (reach2[u] == all) qks.push_back({1u << u, (1u << u) | D.out[u]});
            }
            for (int u = 0; u < n; ++u) {
                uint32_t nu = all & ~(D.out[u] | D.in[u] | (1u << u)), m = nu;
                while (m) {
                    int v = __builtin_ctz(m); m &= m - 1; if (v <= u) continue;
                    uint32_t S = (1u << u) | (1u << v);
                    indep.push_back(S);
                    is_out.push_back((D.out[u] | D.out[v]) & ~S);
                    if ((reach2[u] | reach2[v]) == all) qks.push_back({S, S | D.out[u] | D.out[v]});
                }
            }
            // Optimize w to satisfy Heavy-IS and minimize max_{Q hits B(I*)} w(N+[Q])
            for (int rep = 0; rep < 3; ++rep) {
                vector<double> w(n); double ss = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log((double)(rng() % 9999 + 1) / 10000.0); ss += w[i]; }
                for (int i = 0; i < n; ++i) w[i] /= ss;
                for (int it = 0; it < 120; ++it) {
                    double step = 0.25 / sqrt(1.0 + 0.1 * it);
                    double wv = -1e9; int wi = -1;
                    for (int i = 0; i < (int)indep.size(); ++i) {
                        double ws = 0, wo = 0;
                        uint32_t m = indep[i]; while (m) { int x = __builtin_ctz(m); m &= m - 1; ws += w[x]; }
                        m = is_out[i]; while (m) { int x = __builtin_ctz(m); m &= m - 1; wo += w[x]; }
                        if (ws - wo > wv) { wv = ws - wo; wi = i; }
                    }
                    // Find v*, u*, B
                    int vstar = -1; double bphi = -1;
                    for (int v = 0; v < n; ++v) {
                        uint32_t Mv = all & ~(D.out[v] | D.in[v] | (1u << v));
                        double val = w[v];
                        uint32_t m = D.out[v]; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += w[x]; }
                        m = Mv; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += 0.5 * w[x]; }
                        if (val > bphi) { bphi = val; vstar = v; }
                    }
                    uint32_t Mv = all & ~(D.out[vstar] | D.in[vstar] | (1u << vstar));
                    uint32_t B = 0;
                    if (Mv) {
                        int ustar = -1; double buw = -1; int buc = -1;
                        uint32_t m = Mv;
                        while (m) {
                            int u = __builtin_ctz(m); m &= m - 1;
                            uint32_t np = ((1u << u) | D.out[u]) & Mv;
                            double sw = 0; int sc = __builtin_popcount(np);
                            uint32_t k = np; while (k) { int x = __builtin_ctz(k); k &= k - 1; sw += w[x]; }
                            if (sw > buw + 1e-12 || (fabs(sw - buw) <= 1e-12 && sc > buc)) { buw = sw; buc = sc; ustar = u; }
                        }
                        B = all & ~(reach2[vstar] | reach2[ustar]);
                    }
                    double best_bq = 0.0; uint32_t best_npm = 0;
                    if (B) {
                        for (auto [qm, npm] : qks) {
                            if ((qm & B) == 0) continue;
                            double sw = 0; uint32_t k = npm;
                            while (k) { int x = __builtin_ctz(k); k &= k - 1; sw += w[x]; }
                            if (sw > best_bq) { best_bq = sw; best_npm = npm; }
                        }
                        if (wv < -1e-5) {
                            cnt++; g_cnt++;
                            if (best_bq < min_bq) min_bq = best_bq;
                            if (best_bq < g_min) { g_min = best_bq; gD = D; gW = w; }
                        }
                    }
                    vector<double> g(n, 0.0);
                    if (wv >= -1e-4) {
                        for (int i = 0; i < n; ++i) {
                            if ((indep[wi] >> i) & 1u) g[i] += 1.0;
                            if ((is_out[wi] >> i) & 1u) g[i] -= 1.0;
                        }
                    }
                    if (wv < 0.01 && B && best_npm) {
                        for (int i = 0; i < n; ++i) if ((best_npm >> i) & 1u) g[i] += 1.0;
                    }
                    double mx = -1e18;
                    for (int i = 0; i < n; ++i) { w[i] = log(max(w[i], 1e-12)) - step * g[i]; mx = max(mx, w[i]); }
                    double s = 0; for (int i = 0; i < n; ++i) { w[i] = exp(w[i] - mx); s += w[i]; }
                    for (int i = 0; i < n; ++i) w[i] /= s;
                }
            }
        }
        cout << "  n=" << setw(2) << n << " | B!=0_his_pts=" << setw(5) << cnt << " | min_B_heavy_QK=" << fixed << setprecision(5) << (min_bq < 10 ? min_bq : -1.0) << "\n";
    }
    cout << "GLOBAL B!=0_his_pts=" << g_cnt << " min_B_heavy_QK=" << fixed << setprecision(5) << g_min << "\n";
    if (g_min < 0.55) {
        cout << "  WITNESS n=" << gD.n << " val=" << g_min << "\n  ARCS:";
        for (int u = 0; u < gD.n; ++u) for (int v = 0; v < gD.n; ++v) if (gD.has_arc(u, v)) cout << " (" << u << "," << v << ")";
        cout << "\n  W:"; for (double x : gW) cout << " " << setprecision(6) << x; cout << "\n";
    }
}

// Part 2: Check Delta^- <= 2 and Delta^+ <= 2 and Delta^+ <= 3 for 2-OKP-free (0 disjoint QKs)
void run_deg_2okp(mt19937& rng) {
    cout << "=== Part 2: 2-OKP-free SA on Delta^-<=2, Delta^+<=2, Delta^+<=3 ===\n";
    struct Cfg { string name; int n; int max_out; int max_in; bool ori; };
    vector<Cfg> cfgs = {
        {"din2_ori_n8",   8, 20, 2, true},
        {"din2_ori_n10", 10, 20, 2, true},
        {"din2_ori_n12", 12, 20, 2, true},
        {"din2_dig_n10", 10, 20, 2, false},
        {"dout2_ori_n8",  8,  2, 20, true},
        {"dout2_ori_n10",10,  2, 20, true},
        {"dout2_ori_n12",12,  2, 20, true},
        {"dout3_ori_n10",10,  3, 20, true},
        {"dout3_ori_n12",12,  3, 20, true},
        {"dout3_ori_n14",14,  3, 20, true},
    };
    for (auto& c : cfgs) {
        int best_disj = 1e9, zero_hits = 0;
        Digraph bD(c.n);
        for (int r = 0; r < 25; ++r) {
            Digraph D(c.n);
            for (int i = 0; i < c.n; ++i) D.add_arc(i, (i + 1) % c.n);
            for (int t = 0; t < c.n * 2; ++t) {
                int u = rng() % c.n, v = rng() % (c.n - 1); if (v >= u) v++;
                if (c.ori && D.has_arc(v, u)) continue;
                if (__builtin_popcount(D.out[u]) >= c.max_out || __builtin_popcount(D.in[v]) >= c.max_in) continue;
                D.add_arc(u, v);
            }
            auto eval = [&](const Digraph& G) -> pair<int,int> {
                int n = G.n; uint32_t all = (1u << n) - 1u;
                uint32_t r2[20], adj[20];
                for (int i = 0; i < n; ++i) {
                    adj[i] = G.out[i] | G.in[i] | (1u << i);
                    uint32_t rr = (1u << i) | G.out[i], m = G.out[i];
                    while (m) { int x = __builtin_ctz(m); m &= m - 1; rr |= G.out[x]; }
                    r2[i] = rr;
                }
                vector<uint32_t> qks;
                auto dfs = [&](auto&& self, uint32_t av, uint32_t cur, uint32_t cov) -> void {
                    if (cov == all) { qks.push_back(cur); if (qks.size() > 1500) return; }
                    while (av) { int v = __builtin_ctz(av); av &= av - 1; self(self, av & ~adj[v], cur | (1u << v), cov | r2[v]); if (qks.size() > 1500) return; }
                };
                dfs(dfs, all, 0, 0);
                int d = 0, m = qks.size();
                for (int i = 0; i < m; ++i) for (int j = i + 1; j < m; ++j) if ((qks[i] & qks[j]) == 0) d++;
                return {m, d};
            };
            auto [cq, cd] = eval(D);
            double csc = cd * 5.0 + 0.02 * cq;
            for (int st = 0; st < 220; ++st) {
                Digraph cand = D;
                int u = rng() % c.n, v = rng() % (c.n - 1); if (v >= u) v++;
                if (cand.has_arc(u, v)) cand.del_arc(u, v);
                else { if (c.ori && cand.has_arc(v, u)) cand.del_arc(v, u); cand.add_arc(u, v); }
                if (!cand.is_source_free() || cand.max_out() > c.max_out || cand.max_in() > c.max_in) continue;
                auto [q, d] = eval(cand);
                if (d == 0) zero_hits++;
                if (d < best_disj) { best_disj = d; bD = cand; }
                double sc = d * 5.0 + 0.02 * q;
                double temp = 3.0 * (1.0 - (double)st / 220) + 0.05;
                if (sc < csc || exp((csc - sc) / temp) > (double)(rng() % 10000) / 10000.0) { D = cand; csc = sc; }
            }
        }
        cout << "  " << setw(15) << left << c.name << right << " | min_disj=" << setw(3) << best_disj << " | zero_hits=" << zero_hits << "\n";
    }
}

int main() {
    mt19937 rng(202612049);
    run_bi_adv(rng);
    run_deg_2okp(rng);
    return 0;
}
