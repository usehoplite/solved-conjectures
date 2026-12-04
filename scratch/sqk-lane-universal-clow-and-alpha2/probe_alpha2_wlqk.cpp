#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1U << v);
        in[v] |= (1U << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
    bool adj(int u, int v) const { return has_arc(u, v) || has_arc(v, u); }
    uint32_t Np(uint32_t S) const {
        uint32_t r = S, t = S;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r |= out[u]; }
        return r;
    }
    uint32_t Npp(uint32_t S) const { return Np(Np(S)); }
    vector<uint32_t> all_qks() const {
        uint32_t all = (1U << n) - 1;
        vector<uint32_t> qks;
        for (int i = 0; i < n; ++i) {
            uint32_t m = 1U << i;
            if (Npp(m) == all) qks.push_back(m);
        }
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (!adj(i, j)) {
                    uint32_t m = (1U << i) | (1U << j);
                    if (Npp(m) == all) qks.push_back(m);
                }
            }
        }
        return qks;
    }
};

pair<double, vector<double>> approx_wlqk_dual(const Digraph& D, const vector<uint32_t>& qks, int iters = 400) {
    int n = D.n, m = (int)qks.size();
    vector<uint32_t> cov(m);
    for (int j = 0; j < m; ++j) cov[j] = D.Np(qks[j]);
    vector<double> w(n, 1.0 / n), w_avg(n, 0.0);
    double eta = 0.25;
    for (int it = 0; it < iters; ++it) {
        int best_j = 0;
        double best_v = -1.0;
        for (int j = 0; j < m; ++j) {
            double v = 0;
            uint32_t mask = cov[j];
            while (mask) { int x = __builtin_ctz(mask); mask &= mask - 1; v += w[x]; }
            if (v > best_v) { best_v = v; best_j = j; }
        }
        double sum = 0;
        uint32_t mask = cov[best_j];
        for (int x = 0; x < n; ++x) {
            if (!((mask >> x) & 1U)) w[x] *= exp(eta);
            sum += w[x];
        }
        for (int x = 0; x < n; ++x) { w[x] /= sum; w_avg[x] += w[x]; }
        if (it % 100 == 99) eta *= 0.7;
    }
    for (int x = 0; x < n; ++x) w_avg[x] /= iters;
    double best_v = 0;
    for (int j = 0; j < m; ++j) {
        double v = 0;
        uint32_t mask = cov[j];
        while (mask) { int x = __builtin_ctz(mask); mask &= mask - 1; v += w_avg[x]; }
        best_v = max(best_v, v);
    }
    return {best_v, w_avg};
}

Digraph rand_cobipartite(int n1, int n2, bool oriented, mt19937_64& rng) {
    int n = n1 + n2;
    Digraph D(n);
    auto add_pair = [&](int u, int v) {
        if (oriented) {
            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        } else {
            int r = rng() % 3;
            if (r == 0) D.add_arc(u, v);
            else if (r == 1) D.add_arc(v, u);
            else { D.add_arc(u, v); D.add_arc(v, u); }
        }
    };
    for (int i = 0; i < n1; ++i)
        for (int j = i + 1; j < n1; ++j) add_pair(i, j);
    for (int i = n1; i < n; ++i)
        for (int j = i + 1; j < n; ++j) add_pair(i, j);
    int dens = 20 + (rng() % 70);
    for (int i = 0; i < n1; ++i)
        for (int j = n1; j < n; ++j)
            if ((int)(rng() % 100) < dens) add_pair(i, j);
    return D;
}

int main() {
    mt19937_64 rng(12345);
    int total = 0;
    int fail_engA_direct = 0, fail_engA_king_or_pair = 0;
    int fail_engC_mutual = 0;
    double min_wlqk = 1.0;

    for (int trial = 0; trial < 2000; ++trial) {
        int n = 7 + (trial % 7);
        int n1 = 2 + (rng() % (n - 3));
        int n2 = n - n1;
        bool ori = (trial % 2 == 0);
        Digraph D = rand_cobipartite(n1, n2, ori, rng);
        auto qks = D.all_qks();
        if (qks.empty()) continue;
        auto [val, w] = approx_wlqk_dual(D, qks, 300);
        min_wlqk = min(min_wlqk, val);
        total++;

        auto cov_w = [&](uint32_t S) {
            uint32_t m = D.Np(S);
            double s = 0;
            while (m) { int x = __builtin_ctz(m); m &= m - 1; s += w[x]; }
            return s;
        };

        uint32_t best_I = 0;
        double best_Iw = -1;
        for (int i = 0; i < n; ++i) {
            double c = cov_w(1U << i);
            if (c > best_Iw) { best_Iw = c; best_I = 1U << i; }
            for (int j = i + 1; j < n; ++j) {
                if (!D.adj(i, j)) {
                    double c2 = cov_w((1U << i) | (1U << j));
                    if (c2 > best_Iw) { best_Iw = c2; best_I = (1U << i) | (1U << j); }
                }
            }
        }
        uint32_t all = (1U << n) - 1;
        uint32_t B = all & ~D.Npp(best_I);
        bool engA_ok = false;
        if (B == 0) {
            engA_ok = (best_Iw >= 0.5 - 1e-9);
        } else {
            for (uint32_t Q : qks) {
                if ((Q & B) && cov_w(Q) >= 0.5 - 1e-6) { engA_ok = true; break; }
            }
            bool strict_B = false;
            for (uint32_t Q : qks) {
                if ((Q & ~B) == 0 && cov_w(Q) >= 0.5 - 1e-6) { strict_B = true; break; }
            }
            if (!strict_B) fail_engA_direct++;
        }
        if (!engA_ok) fail_engA_king_or_pair++;

        bool engC_ok = false;
        for (uint32_t Q : qks) {
            if (cov_w(Q) < 0.5 - 1e-6) continue;
            if (__builtin_popcount(Q) == 1) { engC_ok = true; break; }
            int u = __builtin_ctz(Q);
            int v = __builtin_ctz(Q ^ (1U << u));
            uint32_t Mu = all & ~(D.out[u] | D.in[u] | (1U << u));
            uint32_t Mv = all & ~(D.out[v] | D.in[v] | (1U << v));
            auto is_king_in = [&](int x, uint32_t S) {
                uint32_t r1 = (1U << x) | (D.out[x] & S);
                uint32_t r2 = r1, t = r1;
                while (t) { int a = __builtin_ctz(t); t &= t - 1; r2 |= (D.out[a] & S); }
                return (r2 & S) == S;
            };
            if (is_king_in(v, Mu) && is_king_in(u, Mv)) { engC_ok = true; break; }
        }
        if (!engC_ok) fail_engC_mutual++;
    }

    cout << "Tested " << total << " random alpha<=2 digraphs (n=7..13), min approx WLQK = " << min_wlqk << endl;
    cout << "Engine A (strict Q subseteq B(I*) covers >= 1/2): fails = " << fail_engA_direct << " / " << total << endl;
    cout << "Engine A (any Q intersecting B(I*) covers >= 1/2): fails = " << fail_engA_king_or_pair << " / " << total << endl;
    cout << "Engine C (King or Mutual-M-King QK covers >= 1/2): fails = " << fail_engC_mutual << " / " << total << endl;
    return 0;
}
