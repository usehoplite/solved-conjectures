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
    uint32_t blockers(int u) const { return in[u] & ~out2_closed(u); }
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

int min_cx_size(const Digraph &D) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    int best = 1e9;
    for (int x = 0; x < D.n; x++) {
        uint32_t bx = D.blockers(x);
        int cnt = 0;
        for (uint32_t q : qks) {
            if (((q >> x) & 1) || (q & bx)) cnt++;
        }
        if (cnt < best) best = cnt;
    }
    return best;
}

bool is_in_f1m(const Digraph &D, uint32_t q) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t m = q;
    while (m) {
        int v = __builtin_ctz(m);
        m &= m - 1;
        uint32_t mv = full & ~(D.out[v] | D.in[v] | (1u << v));
        uint32_t q_rest = q & ~(1u << v);
        if ((q_rest & ~mv) != 0) continue;
        if (mv == 0 && q_rest == 0) return true;
        if (mv != 0 && q_rest == 0) continue;
        uint32_t c1 = q_rest;
        uint32_t t = q_rest;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            c1 |= (D.out[u] & mv);
        }
        uint32_t c2 = c1;
        t = c1;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            c2 |= (D.out[u] & mv);
        }
        if (c2 == mv) return true;
    }
    return false;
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

double eval_f1m_ub(const Digraph &D, int iters = 180) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    vector<vector<uint32_t>> f1m(D.n);
    for (uint32_t q : qks) {
        if (!is_in_f1m(D, q)) continue;
        uint32_t c = qk_cov1(D, q);
        for (int x = 0; x < D.n; x++) {
            if ((c >> x) & 1) f1m[x].push_back(c);
        }
    }
    for (int x = 0; x < D.n; x++) {
        if (f1m[x].empty()) return 0.0;
        sort(f1m[x].begin(), f1m[x].end());
        f1m[x].erase(unique(f1m[x].begin(), f1m[x].end()), f1m[x].end());
    }
    int n = D.n, P = n * (n - 1) / 2;
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    vector<double> w(P, 1.0 / P);
    double best_dual = 1e9, eta = 0.3;
    for (int it = 0; it < iters; it++) {
        double sw = 0; for (double v : w) sw += v;
        for (double &v : w) v /= sw;
        double W[20][20]; memset(W, 0, sizeof(W));
        for (int p = 0; p < P; p++) W[pairs[p].first][pairs[p].second] = W[pairs[p].second][pairs[p].first] = w[p];
        uint32_t bc[20];
        double dv = 0;
        for (int x = 0; x < n; x++) {
            double bs = -1; uint32_t b = 0;
            for (uint32_t c : f1m[x]) {
                double s = 0;
                uint32_t m = c & ~(1u << x);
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

int main() {
    mt19937 rng(777);
    uniform_real_distribution<double> U(0.0, 1.0);

    cout << "=== 1. SA Minimizing min_x |C_x| on General Digraphs n=6..11 ===\n";
    for (int n : {6, 7, 8, 9, 10, 11}) {
        int best_sz = 1e9;
        Digraph best_D(n);
        int restarts = (n <= 9 ? 60 : 25);
        int steps = (n <= 9 ? 200 : 120);
        int evals = 0;
        for (int r = 0; r < restarts && best_sz > 0; r++) {
            Digraph D(n);
            double p = 0.4 + 0.45 * (r % 5) / 4.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < p) {
                        if (U(rng) < 0.05) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                        else if (U(rng) < 0.5) D.set_arc(i, j, true);
                        else D.set_arc(j, i, true);
                    }
            int cur = min_cx_size(D); evals++;
            if (cur < best_sz) { best_sz = cur; best_D = D; }
            for (int s = 0; s < steps && best_sz > 0; s++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool ou = D.has_arc(u, v), ov = D.has_arc(v, u);
                int st = (ou ? 1 : 0) | (ov ? 2 : 0);
                int nst = (st + 1 + rng() % 3) % 4;
                D.set_arc(u, v, nst & 1); D.set_arc(v, u, (nst >> 1) & 1);
                int nv = min_cx_size(D); evals++;
                double T = 1.0 * (1.0 - (double)s / steps) + 0.05;
                if (nv <= cur || U(rng) < exp((cur - nv) / T)) {
                    cur = nv;
                    if (cur < best_sz) { best_sz = cur; best_D = D; }
                } else {
                    D.set_arc(u, v, ou); D.set_arc(v, u, ov);
                }
            }
        }
        cout << "n=" << n << " evals=" << evals << " min_x |C_x| = " << best_sz << "\n";
        if (best_sz == 0) {
            cout << "  EMPTY C_x WITNESS: ";
            print_digraph(best_D);
        }
    }

    cout << "\n=== 2. SA Attacking F_1^M(D) FH on General Digraphs n=6..10 ===\n";
    for (int n : {6, 7, 8, 9, 10}) {
        double best_ub = 10.0;
        Digraph best_D(n);
        int restarts = (n <= 8 ? 35 : 20);
        int steps = (n <= 8 ? 120 : 80);
        int evals = 0;
        for (int r = 0; r < restarts && best_ub >= 0.995; r++) {
            Digraph D(n);
            double p = 0.35 + 0.5 * (r % 5) / 4.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < p) {
                        if (U(rng) < 0.05) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                        else if (U(rng) < 0.5) D.set_arc(i, j, true);
                        else D.set_arc(j, i, true);
                    }
            double cur = eval_f1m_ub(D, 150); evals++;
            if (cur < best_ub) { best_ub = cur; best_D = D; }
            for (int s = 0; s < steps && best_ub >= 0.995; s++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool ou = D.has_arc(u, v), ov = D.has_arc(v, u);
                int st = (ou ? 1 : 0) | (ov ? 2 : 0);
                int nst = (st + 1 + rng() % 3) % 4;
                D.set_arc(u, v, nst & 1); D.set_arc(v, u, (nst >> 1) & 1);
                double nv = eval_f1m_ub(D, 150); evals++;
                double T = 0.05 * (1.0 - (double)s / steps) + 0.002;
                if (nv <= cur || U(rng) < exp((cur - nv) / T)) {
                    cur = nv;
                    if (cur < best_ub) { best_ub = cur; best_D = D; }
                } else {
                    D.set_arc(u, v, ou); D.set_arc(v, u, ov);
                }
            }
        }
        cout << "n=" << n << " evals=" << evals << " min_f1m_ub = " << fixed << setprecision(4) << best_ub << "\n";
        if (best_ub < 0.999) {
            cout << "  F_1^M FAILURE WITNESS: ";
            print_digraph(best_D);
        }
    }
    return 0;
}
