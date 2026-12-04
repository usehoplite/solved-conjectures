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
        uint32_t s = out_closed(u);
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            s |= out[v];
        }
        return s;
    }
    uint32_t blockers(int u) const {
        return in[u] & ~out2_closed(u);
    }
};

void enum_qks_rec(const Digraph &D, int idx, uint32_t cur, uint32_t forbid, vector<uint32_t> &qks) {
    uint32_t full = (1u << D.n) - 1;
    if (idx == D.n) {
        if (cur == 0) return;
        uint32_t cov1 = cur;
        uint32_t m = cur;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            cov1 |= D.out[u];
        }
        uint32_t cov2 = cov1;
        m = cov1;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            cov2 |= D.out[u];
        }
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
    uint32_t c = q;
    uint32_t m = q;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        c |= D.out[u];
    }
    return c;
}

// Returns dual_ub for C_x (0.0 if any C_x is empty!)
double eval_cx_ub(const Digraph &D, int iters = 200) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    vector<uint32_t> covs(qks.size());
    for (size_t i = 0; i < qks.size(); i++) covs[i] = qk_cov1(D, qks[i]);

    vector<vector<uint32_t>> cx(D.n);
    for (int x = 0; x < D.n; x++) {
        uint32_t bx = D.blockers(x);
        for (size_t i = 0; i < qks.size(); i++) {
            if (((qks[i] >> x) & 1) || (qks[i] & bx)) {
                cx[x].push_back(covs[i]);
            }
        }
        if (cx[x].empty()) return 0.0;
        sort(cx[x].begin(), cx[x].end());
        cx[x].erase(unique(cx[x].begin(), cx[x].end()), cx[x].end());
    }

    int n = D.n;
    int P = n * (n - 1) / 2;
    vector<pair<int,int>> pairs;
    pairs.reserve(P);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});

    vector<double> w(P, 1.0 / P);
    double best_dual = 1e9;
    double eta = 0.3;

    for (int it = 0; it < iters; it++) {
        double sw = 0;
        for (double v : w) sw += v;
        for (double &v : w) v /= sw;

        double W[20][20];
        memset(W, 0, sizeof(W));
        for (int p = 0; p < P; p++) {
            int i = pairs[p].first, j = pairs[p].second;
            W[i][j] = W[j][i] = w[p];
        }

        uint32_t best_cov[20];
        double dual_val = 0.0;
        for (int x = 0; x < n; x++) {
            double best_s = -1.0;
            uint32_t bc = 0;
            for (uint32_t c : cx[x]) {
                double s = 0.0;
                uint32_t m = c & ~(1u << x);
                while (m) {
                    int y = __builtin_ctz(m);
                    m &= m - 1;
                    s += W[x][y];
                }
                if (s > best_s) {
                    best_s = s;
                    bc = c;
                }
            }
            best_cov[x] = bc;
            dual_val += best_s;
        }
        if (dual_val < best_dual) best_dual = dual_val;
        if (best_dual < 0.99) return best_dual;

        for (int p = 0; p < P; p++) {
            int i = pairs[p].first, j = pairs[p].second;
            double c = ((best_cov[i] >> j) & 1) + ((best_cov[j] >> i) & 1);
            w[p] *= exp(-eta * c);
        }
        if (it % 60 == 59) eta *= 0.85;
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

// SA targeting minimum eval_cx_ub (mode: 0=general, 1=cobip, 2=4col)
void run_sa(int mode, int n, int restarts, int steps, mt19937 &rng) {
    double global_best = 10.0;
    Digraph best_D(n);
    int empty_hits = 0, sub1_hits = 0;
    int total_evals = 0;
    uniform_real_distribution<double> U(0.0, 1.0);

    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        double p = 0.35 + 0.45 * (r % 5) / 4.0;
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                bool must_adj = (mode == 1 && ((i < n/2) == (j < n/2)));
                bool forbid_adj = (mode == 2 && ((i % 4) == (j % 4)));
                if (forbid_adj) continue;
                if (must_adj || U(rng) < p) {
                    if (U(rng) < 0.1) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                    else if (U(rng) < 0.5) D.set_arc(i, j, true);
                    else D.set_arc(j, i, true);
                }
            }
        }
        double cur = eval_cx_ub(D, 150);
        total_evals++;
        if (cur < global_best) { global_best = cur; best_D = D; }
        if (cur == 0.0) { empty_hits++; break; }
        if (cur < 0.995) { sub1_hits++; break; }

        for (int s = 0; s < steps; s++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (mode == 2 && (u % 4) == (v % 4)) continue;
            bool must_adj = (mode == 1 && ((u < n/2) == (v < n/2)));
            bool old_uv = D.has_arc(u, v), old_vu = D.has_arc(v, u);
            int state = (old_uv ? 1 : 0) | (old_vu ? 2 : 0);
            int nstate;
            if (must_adj) {
                nstate = 1 + (rng() % 3);
                if (nstate == state) nstate = (state % 3) + 1;
            } else {
                nstate = rng() % 4;
                if (nstate == state) nstate = (state + 1) % 4;
            }
            D.set_arc(u, v, nstate & 1);
            D.set_arc(v, u, (nstate >> 1) & 1);

            double nv = eval_cx_ub(D, 150);
            total_evals++;
            double T = 0.05 * (1.0 - (double)s / steps) + 0.002;
            if (nv <= cur || U(rng) < exp((cur - nv) / T)) {
                cur = nv;
                if (cur < global_best) { global_best = cur; best_D = D; }
                if (cur == 0.0) { empty_hits++; goto done; }
                if (cur < 0.995) { sub1_hits++; goto done; }
            } else {
                D.set_arc(u, v, old_uv);
                D.set_arc(v, u, old_vu);
            }
        }
    }
done:
    string mname = (mode == 0 ? "General" : (mode == 1 ? "CoBip" : "4Col"));
    cout << mname << " n=" << n << " evals=" << total_evals
         << " min_cx_ub=" << fixed << setprecision(4) << global_best
         << " empty=" << empty_hits << " sub1=" << sub1_hits << "\n";
    if (global_best < 0.999) {
        cout << "  COUNTEREXAMPLE CANDIDATE: ";
        print_digraph(best_D);
    }
}

int main() {
    mt19937 rng(12345);
    run_sa(0, 6, 30, 120, rng);
    run_sa(0, 7, 30, 120, rng);
    run_sa(0, 8, 30, 120, rng);
    run_sa(0, 9, 25, 100, rng);
    run_sa(1, 8, 30, 120, rng);
    run_sa(1, 10, 25, 100, rng);
    run_sa(2, 8, 30, 120, rng);
    run_sa(2, 10, 25, 100, rng);
    return 0;
}
