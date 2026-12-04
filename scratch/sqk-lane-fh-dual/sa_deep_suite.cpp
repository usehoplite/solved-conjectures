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
    uint32_t out_closed(int u) const { return out[u] | (1u << u); }
    uint32_t out2_closed(int u) const {
        uint32_t s = out_closed(u), m = out[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; s |= out[v]; }
        return s;
    }
    uint32_t blockers(int u) const { return in[u] & ~out2_closed(u); }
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

double self_suff_v(const Digraph &D, int x, const vector<uint32_t> &covs) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t nx_out = D.out[x];
    uint32_t mx = full & ~(D.out[x] | D.in[x] | (1u << x));
    if (nx_out == 0 && mx == 0) return 1.0;
    vector<uint32_t> q1;
    for (uint32_t c : covs) if ((c >> x) & 1) q1.push_back(c);
    if (q1.empty()) return 0.0;
    sort(q1.begin(), q1.end());
    q1.erase(unique(q1.begin(), q1.end()), q1.end());
    vector<pair<int, double>> targets;
    for (int y = 0; y < D.n; y++) {
        if ((nx_out >> y) & 1) targets.push_back({y, 1.0});
        else if ((mx >> y) & 1) targets.push_back({y, 2.0});
    }
    int K = targets.size();
    vector<double> w(K, 1.0 / K);
    double best_dual = 1e9, eta = 0.3;
    for (int it = 0; it < 150; it++) {
        double sw = 0; for (double v : w) sw += v;
        for (double &v : w) v /= sw;
        double bs = -1; uint32_t bc = 0;
        for (uint32_t c : q1) {
            double s = 0;
            for (int k = 0; k < K; k++) if ((c >> targets[k].first) & 1) s += w[k] * targets[k].second;
            if (s > bs) { bs = s; bc = c; }
        }
        if (bs < best_dual) best_dual = bs;
        for (int k = 0; k < K; k++) {
            double val = ((bc >> targets[k].first) & 1) ? targets[k].second : 0.0;
            w[k] *= exp(-eta * val);
        }
        if (it % 50 == 49) eta *= 0.8;
    }
    return best_dual;
}

double eval_cx_ub(const Digraph &D, int iters = 150) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    vector<uint32_t> covs(qks.size());
    for (size_t i = 0; i < qks.size(); i++) covs[i] = qk_cov1(D, qks[i]);
    vector<vector<uint32_t>> cx(D.n);
    for (int x = 0; x < D.n; x++) {
        uint32_t bx = D.blockers(x);
        for (size_t i = 0; i < qks.size(); i++)
            if (((qks[i] >> x) & 1) || (qks[i] & bx)) cx[x].push_back(covs[i]);
        if (cx[x].empty()) return 0.0;
        sort(cx[x].begin(), cx[x].end());
        cx[x].erase(unique(cx[x].begin(), cx[x].end()), cx[x].end());
    }
    int n = D.n, P = n * (n - 1) / 2;
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
    vector<double> w(P, 1.0 / P);
    double best_dual = 1e9, eta = 0.3;
    for (int it = 0; it < iters; it++) {
        double sw = 0; for (double v : w) sw += v;
        for (double &v : w) v /= sw;
        double W[20][20]; memset(W, 0, sizeof(W));
        for (int p = 0; p < P; p++) W[pairs[p].first][pairs[p].second] = W[pairs[p].second][pairs[p].first] = w[p];
        uint32_t bc[20]; double dv = 0;
        for (int x = 0; x < n; x++) {
            double bs = -1; uint32_t b = 0;
            for (uint32_t c : cx[x]) {
                double s = 0; uint32_t m = c & ~(1u << x);
                while (m) { int y = __builtin_ctz(m); m &= m - 1; s += W[x][y]; }
                if (s > bs) { bs = s; b = c; }
            }
            bc[x] = b; dv += bs;
        }
        if (dv < best_dual) best_dual = dv;
        if (best_dual < 0.99) return best_dual;
        for (int p = 0; p < P; p++) {
            int i = pairs[p].first, j = pairs[p].second;
            double c = ((bc[i] >> j) & 1) + ((bc[j] >> i) & 1);
            w[p] *= exp(-eta * c);
        }
        if (it % 50 == 49) eta *= 0.85;
    }
    return best_dual;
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

int main() {
    mt19937 rng(20261204);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. SA specifically minimizing t(x) over |B(x)|=1 vertices in sf in-dom-free CoBip(4,4) and (5,5)
    cout << "=== 1. SA Attacking Single-Blocker (|B(x)|=1) Self-Sufficiency in sf indom-free CoBip ===\n";
    for (int k : {4, 5}) {
        int n = 2 * k;
        double global_min = 10.0;
        Digraph best_D(n); int best_x = -1;
        int evals = 0;
        for (int r = 0; r < 40 && global_min >= 0.995; r++) {
            Digraph D(n);
            bool ok = false;
            for (int tries = 0; tries < 300; tries++) {
                D = Digraph(n);
                for (int side = 0; side < 2; side++) {
                    int a = side * k, b = a + k;
                    for (int i = a; i < b; i++)
                        for (int j = i + 1; j < b; j++)
                            if (U(rng) < 0.5) D.set_arc(i, j, true); else D.set_arc(j, i, true);
                }
                double pc = 0.25 + 0.5 * (r % 5) / 4.0;
                for (int i = 0; i < k; i++)
                    for (int j = k; j < n; j++) {
                        double rv = U(rng);
                        if (rv < pc / 2) D.set_arc(i, j, true);
                        else if (rv < pc) D.set_arc(j, i, true);
                    }
                if (D.is_sf_indomfree()) { ok = true; break; }
            }
            if (!ok) continue;
            auto score_D = [&](const Digraph &G) -> pair<double, int> {
                vector<uint32_t> qks;
                enum_qks_rec(G, 0, 0, 0, qks);
                vector<uint32_t> covs(qks.size());
                for (size_t i = 0; i < qks.size(); i++) covs[i] = qk_cov1(G, qks[i]);
                double mn = 2.0; int bx_v = -1;
                for (int x = 0; x < n; x++) {
                    if (__builtin_popcount(G.blockers(x)) == 1) {
                        double tx = self_suff_v(G, x, covs);
                        if (tx < mn) { mn = tx; bx_v = x; }
                    }
                }
                return {mn, bx_v};
            };
            auto [cur, cx] = score_D(D); evals++;
            if (cx != -1 && cur < global_min) { global_min = cur; best_D = D; best_x = cx; }
            for (int s = 0; s < 120 && global_min >= 0.995; s++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool must_adj = ((u < k) == (v < k));
                bool ou = D.has_arc(u, v), ov = D.has_arc(v, u);
                int st = (ou ? 1 : 0) | (ov ? 2 : 0);
                int nst = must_adj ? (1 + rng() % 3) : (rng() % 4);
                if (nst == st) nst = must_adj ? ((st % 3) + 1) : ((st + 1) % 4);
                D.set_arc(u, v, nst & 1); D.set_arc(v, u, (nst >> 1) & 1);
                if (!D.is_sf_indomfree()) { D.set_arc(u, v, ou); D.set_arc(v, u, ov); continue; }
                auto [nv, nx] = score_D(D); evals++;
                double T = 0.05 * (1.0 - (double)s / 120.0) + 0.002;
                if (nv <= cur || U(rng) < exp((cur - nv) / T)) {
                    cur = nv;
                    if (nx != -1 && cur < global_min) { global_min = cur; best_D = D; best_x = nx; }
                } else {
                    D.set_arc(u, v, ou); D.set_arc(v, u, ov);
                }
            }
        }
        cout << "CoBip(" << k << "," << k << ") SA evals=" << evals
             << " min_t(|B|=1)=" << fixed << setprecision(4) << global_min << "\n";
        if (global_min < 0.999) {
            cout << "  COUNTEREXAMPLE x=" << best_x << ": "; print_digraph(best_D);
        }
    }

    // 2. General Digraphs n=10, 11, 12 SA attacking C_x
    cout << "\n=== 2. General Digraphs n=10, 11, 12 SA Attacking C_x ===\n";
    for (int n : {10, 11, 12}) {
        double best_ub = 10.0;
        Digraph best_D(n);
        int evals = 0, empty_hits = 0, sub1_hits = 0;
        int restarts = (n <= 10 ? 20 : (n == 11 ? 15 : 10));
        int steps = (n <= 10 ? 80 : (n == 11 ? 60 : 40));
        for (int r = 0; r < restarts && best_ub >= 0.995; r++) {
            Digraph D(n);
            double p = 0.4 + 0.4 * (r % 4) / 3.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < p) {
                        if (U(rng) < 0.08) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                        else if (U(rng) < 0.5) D.set_arc(i, j, true);
                        else D.set_arc(j, i, true);
                    }
            double cur = eval_cx_ub(D, 140); evals++;
            if (cur < best_ub) { best_ub = cur; best_D = D; }
            if (cur == 0.0) { empty_hits++; break; }
            if (cur < 0.995) { sub1_hits++; break; }
            for (int s = 0; s < steps; s++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool ou = D.has_arc(u, v), ov = D.has_arc(v, u);
                int st = (ou ? 1 : 0) | (ov ? 2 : 0);
                int nst = (st + 1 + rng() % 3) % 4;
                D.set_arc(u, v, nst & 1); D.set_arc(v, u, (nst >> 1) & 1);
                double nv = eval_cx_ub(D, 140); evals++;
                double T = 0.05 * (1.0 - (double)s / steps) + 0.002;
                if (nv <= cur || U(rng) < exp((cur - nv) / T)) {
                    cur = nv;
                    if (cur < best_ub) { best_ub = cur; best_D = D; }
                    if (cur == 0.0) { empty_hits++; break; }
                    if (cur < 0.995) { sub1_hits++; break; }
                } else {
                    D.set_arc(u, v, ou); D.set_arc(v, u, ov);
                }
            }
        }
        cout << "General n=" << n << " evals=" << evals << " min_cx_ub=" << fixed << setprecision(4)
             << best_ub << " empty=" << empty_hits << " sub1=" << sub1_hits << "\n";
        if (best_ub < 0.999) {
            cout << "  COUNTEREXAMPLE: "; print_digraph(best_D);
        }
    }
    return 0;
}
