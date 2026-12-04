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
    int alpha() const {
        uint32_t adj[20];
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i] | (1u << i);
        int best = 0; uint32_t all = (1u << n) - 1u;
        auto dfs = [&](auto&& self, uint32_t avail, int sz) -> void {
            if (sz > best) best = sz;
            if (sz + __builtin_popcount(avail) <= best) return;
            while (avail) { int v = __builtin_ctz(avail); avail &= avail - 1; self(self, avail & ~adj[v], sz + 1); }
        };
        dfs(dfs, all, 0);
        return best;
    }
};

// Part 1: Direct random+gradient search for B(I*)-heavy-QK < 0.5 under Heavy-IS on alpha<=2
void test_B_heavy_qk(mt19937& rng) {
    cout << "=== Part 1: Direct adversarial search for B(I*)-heavy-QK < 0.5 under Heavy-IS ===\n";
    double global_min_bqk = 1e9;
    int total_B_nonempty = 0;
    Digraph bestD; vector<double> bestW;

    for (int n : {7, 8, 9, 10, 11}) {
        int b_cnt = 0;
        double min_bqk = 1e9;
        for (int g = 0; g < 600; ++g) {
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
            vector<uint32_t> indep;
            for (int u = 0; u < n; ++u) indep.push_back(1u << u);
            for (int u = 0; u < n; ++u) {
                uint32_t nu = all & ~(D.out[u] | D.in[u] | (1u << u)), m = nu;
                while (m) { int v = __builtin_ctz(m); m &= m - 1; if (v > u) indep.push_back((1u << u) | (1u << v)); }
            }
            // Precompute all QK masks
            vector<pair<uint32_t, uint32_t>> qks; // (Q_mask, N+[Q]_mask)
            for (uint32_t S : indep) {
                uint32_t cov = 0, np = 0, m = S;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= reach2[u]; np |= (1u << u) | D.out[u]; }
                if (cov == all) qks.push_back({S, np});
            }
            // Precompute IS out masks
            vector<uint32_t> is_out;
            for (uint32_t S : indep) {
                uint32_t np = 0, m = S;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; np |= D.out[u]; }
                is_out.push_back(np & ~S);
            }

            // Sample 15 Dirichlet-like weights and project to Heavy-IS, then hill-climb to minimize B(I*)-heavy-QK
            for (int tr = 0; tr < 12; ++tr) {
                vector<double> w(n);
                double s = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log((double)(rng() % 9999 + 1) / 10000.0); s += w[i]; }
                for (int i = 0; i < n; ++i) w[i] /= s;
                // Project to Heavy-IS
                bool ok = false;
                for (int it = 0; it < 60; ++it) {
                    double wv = -1e9; int wi = -1;
                    for (int i = 0; i < (int)indep.size(); ++i) {
                        double ws = 0, wo = 0;
                        uint32_t m = indep[i]; while (m) { int x = __builtin_ctz(m); m &= m - 1; ws += w[x]; }
                        m = is_out[i]; while (m) { int x = __builtin_ctz(m); m &= m - 1; wo += w[x]; }
                        if (ws - wo > wv) { wv = ws - wo; wi = i; }
                    }
                    if (wv < -1e-5) { ok = true; break; }
                    double step = 0.25 / sqrt(1.0 + 0.1 * it);
                    double mx = -1e18;
                    for (int i = 0; i < n; ++i) {
                        double g_i = (((indep[wi] >> i) & 1u) ? 1.0 : 0.0) - (((is_out[wi] >> i) & 1u) ? 1.0 : 0.0);
                        w[i] = log(max(w[i], 1e-12)) - step * g_i;
                        mx = max(mx, w[i]);
                    }
                    double sum = 0; for (int i = 0; i < n; ++i) { w[i] = exp(w[i] - mx); sum += w[i]; }
                    for (int i = 0; i < n; ++i) w[i] /= sum;
                }
                if (!ok) continue;

                // Compute B(I*)
                int vstar = -1; double bphi = -1.0;
                for (int v = 0; v < n; ++v) {
                    uint32_t Mv = all & ~(D.out[v] | D.in[v] | (1u << v));
                    double val = w[v];
                    uint32_t m = D.out[v]; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += w[x]; }
                    m = Mv; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += 0.5 * w[x]; }
                    if (val > bphi) { bphi = val; vstar = v; }
                }
                uint32_t Mv = all & ~(D.out[vstar] | D.in[vstar] | (1u << vstar));
                if (Mv == 0) continue;
                int ustar = -1; double buw = -1.0; int buc = -1;
                uint32_t m = Mv;
                while (m) {
                    int u = __builtin_ctz(m); m &= m - 1;
                    uint32_t np = ((1u << u) | D.out[u]) & Mv;
                    double sw = 0; int sc = __builtin_popcount(np);
                    uint32_t k = np; while (k) { int x = __builtin_ctz(k); k &= k - 1; sw += w[x]; }
                    if (sw > buw + 1e-12 || (fabs(sw - buw) <= 1e-12 && sc > buc)) { buw = sw; buc = sc; ustar = u; }
                }
                uint32_t B = all & ~(reach2[vstar] | reach2[ustar]);
                if (B == 0) continue;
                b_cnt++; total_B_nonempty++;
                double best_bq = 0.0;
                for (auto [qm, npm] : qks) {
                    if ((qm & B) == 0) continue;
                    double sw = 0; uint32_t k = npm;
                    while (k) { int x = __builtin_ctz(k); k &= k - 1; sw += w[x]; }
                    best_bq = max(best_bq, sw);
                }
                if (best_bq < min_bqk) min_bqk = best_bq;
                if (best_bq < global_min_bqk) { global_min_bqk = best_bq; bestD = D; bestW = w; }
            }
        }
        cout << "  n=" << setw(2) << n << " | B!=0_his=" << setw(4) << b_cnt << " | min_B_heavy_QK=" << fixed << setprecision(5) << (min_bqk < 10 ? min_bqk : -1.0) << "\n";
    }
    cout << "GLOBAL B!=0_his=" << total_B_nonempty << " min_B_heavy_QK=" << fixed << setprecision(5) << global_min_bqk << "\n";
    if (global_min_bqk < 0.5) {
        cout << "  B-HEAVY-QK BROKEN! n=" << bestD.n << "\n  ARCS:";
        for (int u = 0; u < bestD.n; ++u) for (int v = 0; v < bestD.n; ++v) if (bestD.has_arc(u, v)) cout << " (" << u << "," << v << ")";
        cout << "\n  W:"; for (double x : bestW) cout << " " << setprecision(6) << x; cout << "\n";
    }
}

// Part 2: Check if a 2-QK can hit ALL QKs in a source-free digraph with alpha <= 3 (n=6..11)
void test_2qk_hitting_all(mt19937& rng) {
    cout << "=== Part 2: Can a 2-QK hit all QKs when alpha(D) <= 3? ===\n";
    for (int n : {6, 7, 8, 9, 10, 11}) {
        int hits = 0, tested = 0;
        for (int t = 0; t < 6000; ++t) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            bool ori = (t % 2 == 0);
            for (int g = 0; g < 800 && !D.alpha_le(3); ++g) {
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                if (ori && D.has_arc(v, u)) continue;
                D.add_arc(u, v);
            }
            if (!D.is_source_free() || !D.alpha_le(3)) continue;
            tested++;
            uint32_t all = (1u << n) - 1u;
            uint32_t reach2[20], adj[20];
            for (int i = 0; i < n; ++i) {
                adj[i] = D.out[i] | D.in[i] | (1u << i);
                uint32_t r = (1u << i) | D.out[i], m = D.out[i];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= D.out[x]; }
                reach2[i] = r;
            }
            vector<uint32_t> qks;
            auto dfs = [&](auto&& self, uint32_t avail, uint32_t cur, uint32_t cov) -> void {
                if (cov == all) { qks.push_back(cur); if (qks.size() > 500) return; }
                while (avail) {
                    int v = __builtin_ctz(avail); avail &= avail - 1;
                    self(self, avail & ~adj[v], cur | (1u << v), cov | reach2[v]);
                    if (qks.size() > 500) return;
                }
            };
            dfs(dfs, all, 0, 0);
            for (uint32_t q : qks) {
                if (__builtin_popcount(q) != 2) continue;
                bool all_hit = true;
                for (uint32_t q2 : qks) if ((q & q2) == 0) { all_hit = false; break; }
                if (all_hit) {
                    hits++;
                    if (hits == 1) {
                        cout << "  FOUND 2-QK HITTING ALL QKs at n=" << n << " alpha=" << D.alpha() << " Q=" << q << "\n";
                    }
                    break;
                }
            }
        }
        cout << "  n=" << setw(2) << n << " | tested=" << setw(4) << tested << " | 2QK_hits_all=" << hits << "\n";
    }
}

int main() {
    mt19937 rng(202612048);
    test_B_heavy_qk(rng);
    test_2qk_hitting_all(rng);
    return 0;
}
