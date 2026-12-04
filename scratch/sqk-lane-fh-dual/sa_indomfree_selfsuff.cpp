#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_sf_indomfree() const {
        for (int u = 0; u < n; u++) {
            if (in[u] == 0) return false;
            uint32_t nu = in[u] | (1u << u);
            for (int v = 0; v < n; v++) {
                if (u == v) continue;
                uint32_t nv = in[v] | (1u << v);
                if ((nu & nv) == nu) return false;
            }
        }
        return true;
    }
};

void enum_qks_rec(const Digraph &D, int idx, uint32_t cur, uint32_t forbid, vector<uint32_t> &qks) {
    uint32_t full = (1u << D.n) - 1;
    if (idx == D.n) {
        if (cur == 0) return;
        uint32_t cov1 = cur, m = cur;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov1 |= D.out[u]; }
        uint32_t cov2 = cov1; m = cov1;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov2 |= D.out[u]; }
        if (cov2 == full) qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, forbid, qks);
    if (!(forbid & (1u << idx))) {
        uint32_t nf = forbid | (1u << idx) | D.out[idx] | D.in[idx];
        enum_qks_rec(D, idx + 1, cur | (1u << idx), nf, qks);
    }
}

uint32_t qk_cov1(const Digraph &D, uint32_t q) {
    uint32_t c = q, m = q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c |= D.out[u]; }
    return c;
}

// Compute approximate min_x t(x) using MWU for each vertex x
pair<double, int> min_self_suff(const Digraph &D) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    vector<uint32_t> covs(qks.size());
    for (size_t i = 0; i < qks.size(); i++) covs[i] = qk_cov1(D, qks[i]);

    uint32_t full = (1u << D.n) - 1;
    double worst_t = 10.0;
    int worst_x = -1;
    for (int x = 0; x < D.n; x++) {
        uint32_t nx_out = D.out[x];
        uint32_t mx = full & ~(D.out[x] | D.in[x] | (1u << x));
        if (nx_out == 0 && mx == 0) continue;
        vector<uint32_t> q1;
        for (uint32_t c : covs) if ((c >> x) & 1) q1.push_back(c);
        if (q1.empty()) return {0.0, x};
        sort(q1.begin(), q1.end());
        q1.erase(unique(q1.begin(), q1.end()), q1.end());

        // Quick check: is x 1-out-covered? If NOT, then t(x) < 1 immediately!
        bool is_1oc = false;
        for (uint32_t c : q1) if ((c & nx_out) == nx_out) { is_1oc = true; break; }
        if (!is_1oc) {
            // Estimate t(x) via MWU
        }
        // Collect targets: y in nx_out (scale 1) and y in mx (scale 2, since we need cov >= t/2 => 2*cov >= t)
        vector<pair<int, double>> targets;
        for (int y = 0; y < D.n; y++) {
            if ((nx_out >> y) & 1) targets.push_back({y, 1.0});
            else if ((mx >> y) & 1) targets.push_back({y, 2.0});
        }
        int K = targets.size();
        vector<double> w(K, 1.0 / K);
        double best_dual = 1e9, eta = 0.3;
        for (int it = 0; it < 120; it++) {
            double sw = 0; for (double v : w) sw += v;
            for (double &v : w) v /= sw;
            double bs = -1; uint32_t bc = 0;
            for (uint32_t c : q1) {
                double s = 0;
                for (int k = 0; k < K; k++) {
                    if ((c >> targets[k].first) & 1) s += w[k] * targets[k].second;
                }
                if (s > bs) { bs = s; bc = c; }
            }
            if (bs < best_dual) best_dual = bs;
            for (int k = 0; k < K; k++) {
                double val = ((bc >> targets[k].first) & 1) ? targets[k].second : 0.0;
                w[k] *= exp(-eta * val);
            }
            if (it % 40 == 39) eta *= 0.8;
        }
        if (best_dual < worst_t) { worst_t = best_dual; worst_x = x; }
    }
    return {worst_t, worst_x};
}

void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int i = 0; i < D.n; i++)
        for (int j = 0; j < D.n; j++)
            if ((D.out[i] >> j) & 1) {
                if (!first) cout << ",";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
    cout << "]\n";
}

void search_mode(int mode, int n, int restarts, int steps, mt19937 &rng) {
    uniform_real_distribution<double> U(0.0, 1.0);
    double best_t = 10.0;
    Digraph best_D(n);
    int found_lt1 = 0, valid_evals = 0;
    for (int r = 0; r < restarts && found_lt1 == 0; r++) {
        Digraph D(n);
        bool init_ok = false;
        for (int tries = 0; tries < 200; tries++) {
            D = Digraph(n);
            double p = 0.4 + 0.45 * (r % 5) / 4.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    bool must_adj = (mode == 1 && ((i < n/2) == (j < n/2)));
                    bool forbid_adj = (mode == 2 && ((i % 4) == (j % 4)));
                    if (forbid_adj) continue;
                    if (must_adj || U(rng) < p) {
                        if (U(rng) < 0.5) D.set_arc(i, j, true);
                        else D.set_arc(j, i, true);
                    }
                }
            if (D.is_sf_indomfree()) { init_ok = true; break; }
        }
        if (!init_ok) continue;
        double cur = min_self_suff(D).first; valid_evals++;
        if (cur < best_t) { best_t = cur; best_D = D; }
        if (cur < 0.995) { found_lt1++; break; }
        for (int s = 0; s < steps; s++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (mode == 2 && (u % 4) == (v % 4)) continue;
            bool must_adj = (mode == 1 && ((u < n/2) == (v < n/2)));
            bool ou = D.has_arc(u, v), ov = D.has_arc(v, u);
            int st = (ou ? 1 : 0) | (ov ? 2 : 0);
            int nst = must_adj ? (1 + rng() % 3) : (rng() % 4);
            if (nst == st) nst = must_adj ? ((st % 3) + 1) : ((st + 1) % 4);
            D.set_arc(u, v, nst & 1); D.set_arc(v, u, (nst >> 1) & 1);
            if (!D.is_sf_indomfree()) {
                D.set_arc(u, v, ou); D.set_arc(v, u, ov);
                continue;
            }
            double nv = min_self_suff(D).first; valid_evals++;
            double T = 0.05 * (1.0 - (double)s / steps) + 0.002;
            if (nv <= cur || U(rng) < exp((cur - nv) / T)) {
                cur = nv;
                if (cur < best_t) { best_t = cur; best_D = D; }
                if (cur < 0.995) { found_lt1++; break; }
            } else {
                D.set_arc(u, v, ou); D.set_arc(v, u, ov);
            }
        }
    }
    string mname = (mode == 0 ? "General" : (mode == 1 ? "CoBip" : "4Col"));
    cout << mname << " n=" << n << " valid_evals=" << valid_evals
         << " min_t=" << fixed << setprecision(4) << best_t << " found_lt1=" << found_lt1 << "\n";
    if (best_t < 0.999) {
        cout << "  WITNESS (sf, indom-free, t<1): ";
        print_digraph(best_D);
    }
}

int main() {
    mt19937 rng(999);
    search_mode(2, 8, 40, 150, rng);
    search_mode(2, 10, 35, 120, rng);
    search_mode(2, 12, 20, 80, rng);
    search_mode(1, 8, 40, 150, rng);
    search_mode(1, 10, 35, 120, rng);
    search_mode(0, 8, 40, 150, rng);
    search_mode(0, 9, 30, 120, rng);
    return 0;
}
