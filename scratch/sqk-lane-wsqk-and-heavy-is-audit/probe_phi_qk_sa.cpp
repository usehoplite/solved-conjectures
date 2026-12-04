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
    for (int u = 0; u < n; ++u) {
        int wn = 0; uint32_t m = D.out[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; wn += w[v]; }
        if (wn <= w[u]) return false;
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                uint32_t out_uv = D.out[u] | D.out[v];
                int wn = 0; uint32_t m = out_uv;
                while (m) { int x = __builtin_ctz(m); m &= m - 1; wn += w[x]; }
                if (wn <= w[u] + w[v]) return false;
            }
        }
    }
    return true;
}

// Compute min_{w in Delta} max_{v in V_qk} Phi_QK(v) via MWU!
pair<double, vector<double>> min_max_phi_qk(const Digraph& D, int rounds = 200) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> cov2(n, 0);
    for (int u = 0; u < n; ++u) {
        uint32_t c = (1u << u) | D.out[u], m = D.out[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; c |= D.out[v]; }
        cov2[u] = c;
    }
    vector<uint32_t> mqk(n, 0);
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (!D.has_arc(u, v) && !D.has_arc(v, u) && (cov2[u] | cov2[v]) == full) {
                mqk[u] |= (1u << v);
                mqk[v] |= (1u << u);
            }
    vector<int> vqk;
    for (int v = 0; v < n; ++v)
        if (cov2[v] == full || mqk[v] != 0) vqk.push_back(v);

    vector<double> w(n, 1.0 / n), best_w = w;
    double best_ub = 1.0;
    double eta = sqrt(2.0 * log(max(2, n)) / max(1, rounds));
    for (int t = 1; t <= rounds; ++t) {
        double best_val = -1.0;
        int best_v = vqk[0];
        for (int v : vqk) {
            uint32_t np = (1u << v) | D.out[v];
            double val = 0.0;
            for (int i = 0; i < n; ++i) {
                if ((np >> i) & 1u) val += w[i];
                else if ((mqk[v] >> i) & 1u) val += 0.5 * w[i];
            }
            if (val > best_val) { best_val = val; best_v = v; }
        }
        if (best_val < best_ub) { best_ub = best_val; best_w = w; }
        double step_eta = min(1.5, eta * sqrt((double)rounds / max(10, t)));
        uint32_t np = (1u << best_v) | D.out[best_v];
        double sumw = 0.0;
        for (int i = 0; i < n; ++i) {
            double coeff = ((np >> i) & 1u) ? 1.0 : (((mqk[best_v] >> i) & 1u) ? 0.5 : 0.0);
            w[i] *= exp(step_eta * (1.0 - coeff));
            sumw += w[i];
        }
        for (int i = 0; i < n; ++i) w[i] /= sumw;
    }
    return {best_ub, best_w};
}

int main() {
    mt19937 rng(77777);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int n : {6, 7, 8, 9, 10, 12}) {
        double best = 1.0;
        Digraph best_D(n);
        vector<double> best_w;
        for (int r = 0; r < 40; ++r) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (U(rng) < 0.78) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            if (!D.strongly_connected() || !D.alpha_le_2()) continue;
            auto [cur, cw] = min_max_phi_qk(D, 120);
            for (int s = 0; s < 250; ++s) {
                double temp = 0.03 * pow(0.02, (double)s / 250.0);
                Digraph cand = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) v = (v + 1) % n;
                if (cand.has_arc(u, v)) { cand.del_arc(u, v); if (U(rng) < 0.5) cand.add_arc(v, u); }
                else { if (cand.has_arc(v, u)) cand.del_arc(v, u); cand.add_arc(u, v); }
                if (!cand.strongly_connected() || !cand.alpha_le_2()) continue;
                auto [val, vw] = min_max_phi_qk(cand, 100);
                if (val <= cur || U(rng) < exp((cur - val) / temp)) {
                    D = cand; cur = val; cw = vw;
                    if (val < best) {
                        auto [hi, hw] = min_max_phi_qk(D, 500);
                        if (hi < best) { best = hi; best_D = D; best_w = hw; }
                    }
                }
            }
        }
        cout << "n=" << n << " min_max_phi_qk=" << fixed << setprecision(5) << best << "\n";
        if (best < 0.5) {
            cout << "  BREAK! arcs=[";
            bool first = true;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (best_D.has_arc(u, v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
            cout << "]\n  w=[";
            for (int i = 0; i < n; ++i) cout << (i ? "," : "") << setprecision(4) << best_w[i];
            cout << "]\n";
        }
    }
    return 0;
}
