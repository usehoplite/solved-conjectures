#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u, front = 1u;
            while (front) {
                uint32_t nxt = 0, m = front;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; nxt |= adj[u]; }
                front = nxt & ~vis; vis |= front;
            }
            return vis == ((1u << n) - 1u);
        };
        return bfs(out) && bfs(in);
    }
    bool alpha_le_2() const {
        uint32_t full = (1u << n) - 1u;
        for (int i = 0; i < n; ++i) {
            uint32_t non_i = full & ~((1u << i) | out[i] | in[i]);
            non_i &= ~((1u << (i + 1)) - 1u);
            uint32_t mj = non_i;
            while (mj) {
                int j = __builtin_ctz(mj); mj &= mj - 1;
                uint32_t non_ij = non_i & ~((1u << j) | out[j] | in[j]);
                non_ij &= ~((1u << (j + 1)) - 1u);
                if (non_ij) return false;
            }
        }
        return true;
    }
};

bool heavy_is_survives(const Digraph& D, const vector<int>& w) {
    int n = D.n;
    // Check singletons
    for (int u = 0; u < n; ++u) {
        int wn = 0;
        uint32_t m = D.out[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; wn += w[v]; }
        if (wn <= w[u]) return false;
    }
    // Check non-adjacent pairs
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                uint32_t out_uv = D.out[u] | D.out[v];
                int wn = 0;
                uint32_t m = out_uv;
                while (m) { int x = __builtin_ctz(m); m &= m - 1; wn += w[x]; }
                if (wn <= w[u] + w[v]) return false;
            }
        }
    }
    return true;
}

int main() {
    mt19937 rng(314159);
    uniform_real_distribution<double> U(0.0, 1.0);
    int his_B_cnt = 0, c1_fail = 0, c2_fail = 0, both_fail = 0;
    double min_B_cov = 1.0, min_all_cov = 1.0;
    Digraph ex_D; vector<int> ex_w; int ex_vstar = -1; uint32_t ex_B = 0;

    for (int n : {8, 9, 10}) {
        for (int r = 0; r < 120; ++r) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (U(rng) < 0.78) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            if (!D.strongly_connected() || !D.alpha_le_2()) continue;
            uint32_t full = (1u << n) - 1u;
            vector<uint32_t> cov2(n, 0);
            for (int u = 0; u < n; ++u) {
                uint32_t c = (1u << u) | D.out[u], m = D.out[u];
                while (m) { int v = __builtin_ctz(m); m &= m - 1; c |= D.out[v]; }
                cov2[u] = c;
            }
            vector<uint32_t> qks;
            for (int u = 0; u < n; ++u) if (cov2[u] == full) qks.push_back(1u << u);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (!D.has_arc(u, v) && !D.has_arc(v, u) && (cov2[u] | cov2[v]) == full)
                        qks.push_back((1u << u) | (1u << v));

            for (int wt = 0; wt < 80; ++wt) {
                vector<int> w(n);
                int W = 0;
                for (int i = 0; i < n; ++i) { w[i] = 1 + rng() % 30; W += w[i]; }
                if (!heavy_is_survives(D, w)) continue;

                int vstar = 0, best_p = -1;
                for (int v = 0; v < n; ++v) {
                    uint32_t np = (1u << v) | D.out[v];
                    uint32_t Mv = full & ~(np | D.in[v]);
                    int wnp = 0, wM = 0;
                    for (int i = 0; i < n; ++i) {
                        if ((np >> i) & 1u) wnp += w[i];
                        if ((Mv >> i) & 1u) wM += w[i];
                    }
                    if (2 * wnp + wM > best_p) { best_p = 2 * wnp + wM; vstar = v; }
                }
                uint32_t np_v = (1u << vstar) | D.out[vstar];
                uint32_t Mv = full & ~(np_v | D.in[vstar]);
                int k = -1; pair<int,int> best_k = {-1, -1};
                uint32_t m = Mv;
                while (m) {
                    int u = __builtin_ctz(m); m &= m - 1;
                    uint32_t np_u = ((1u << u) | D.out[u]) & Mv;
                    int wu = 0; uint32_t t = np_u;
                    while (t) { int x = __builtin_ctz(t); t &= t - 1; wu += w[x]; }
                    pair<int,int> sc = {wu, __builtin_popcount(np_u)};
                    if (sc > best_k) { best_k = sc; k = u; }
                }
                uint32_t B = full & ~(cov2[vstar] | (k >= 0 ? cov2[k] : 0u));
                if (B == 0) continue;
                his_B_cnt++;

                double best_B = 0.0, best_v = 0.0, best_all = 0.0;
                for (uint32_t q : qks) {
                    uint32_t cov1 = q, mq = q;
                    while (mq) { int u = __builtin_ctz(mq); mq &= mq - 1; cov1 |= D.out[u]; }
                    int wc = 0; uint32_t mc = cov1;
                    while (mc) { int x = __builtin_ctz(mc); mc &= mc - 1; wc += w[x]; }
                    double ratio = (double)wc / W;
                    best_all = max(best_all, ratio);
                    if (q & B) best_B = max(best_B, ratio);
                    if ((q >> vstar) & 1u) best_v = max(best_v, ratio);
                }
                min_all_cov = min(min_all_cov, best_all);
                if (best_B < min_B_cov) { min_B_cov = best_B; ex_D = D; ex_w = w; ex_vstar = vstar; ex_B = B; }
                if (best_B < 0.5 - 1e-9) c1_fail++;
                if (best_v < 0.5 - 1e-9) c2_fail++;
                if (best_B < 0.5 - 1e-9 && best_v < 0.5 - 1e-9) both_fail++;
            }
        }
    }
    cout << "HIS-surviving B!=empty instances: " << his_B_cnt << "\n"
         << "  C1 fail (best_B < 0.5): " << c1_fail << "  min_B_cov=" << fixed << setprecision(5) << min_B_cov << "\n"
         << "  C2 fail (best_v < 0.5): " << c2_fail << "\n"
         << "  BOTH fail: " << both_fail << "\n"
         << "  min_all_cov: " << min_all_cov << "\n";
    if (c1_fail > 0) {
        cout << "HIS C1-fail example: n=" << ex_D.n << " vstar=" << ex_vstar << " B_mask=" << ex_B << "\n  w=[";
        for (int i = 0; i < ex_D.n; ++i) cout << (i ? "," : "") << ex_w[i];
        cout << "]\n  arcs=[";
        bool first = true;
        for (int u = 0; u < ex_D.n; ++u)
            for (int v = 0; v < ex_D.n; ++v)
                if (ex_D.has_arc(u, v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
        cout << "]\n";
    }
    return 0;
}
