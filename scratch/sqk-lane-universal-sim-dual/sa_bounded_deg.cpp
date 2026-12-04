#include <bits/stdc++.h>
using namespace std;

struct LPResult { double beta = 0.0; bool ok = false; };

LPResult solve_game_lp(int R, const vector<vector<double>>& cols) {
    int m = (int)cols.size();
    if (m == 0) return {};
    int total_vars = m + R + R;
    auto get_col = [&](int var, vector<double>& out) {
        out.assign(R, 0.0);
        if (var < m) for (int r = 0; r < R; ++r) out[r] = cols[var][r];
        else if (var < m + R) out[var - m] = -1.0;
        else out[var - m - R] = 1.0;
    };
    vector<int> basis(R);
    for (int r = 0; r < R; ++r) basis[r] = m + R + r;
    vector<vector<double>> Binv(R, vector<double>(R, 0.0));
    for (int r = 0; r < R; ++r) Binv[r][r] = 1.0;
    vector<double> xB(R, 1.0);
    auto run_phase = [&](const vector<double>& c, int max_var) -> bool {
        vector<double> pi(R), col(R), d(R);
        const double EPS = 1e-10;
        for (int iter = 0; iter < 40000; ++iter) {
            for (int i = 0; i < R; ++i) {
                double s = 0.0;
                for (int r = 0; r < R; ++r) s += c[basis[r]] * Binv[r][i];
                pi[i] = s;
            }
            int enter = -1; double best_rc = -1e-9;
            for (int j = 0; j < max_var; ++j) {
                double rc = c[j];
                if (j < m) { const auto& cj = cols[j]; for (int r = 0; r < R; ++r) rc -= pi[r] * cj[r]; }
                else if (j < m + R) rc += pi[j - m];
                else rc -= pi[j - m - R];
                if (rc < best_rc) { best_rc = rc; enter = j; if (iter > 1500) break; }
            }
            if (enter == -1) return true;
            get_col(enter, col);
            for (int r = 0; r < R; ++r) {
                double s = 0.0;
                for (int i = 0; i < R; ++i) s += Binv[r][i] * col[i];
                d[r] = s;
            }
            int leave = -1; double min_ratio = 1e300;
            for (int r = 0; r < R; ++r) if (d[r] > EPS) {
                double ratio = xB[r] / d[r];
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    min_ratio = ratio; leave = r;
                }
            }
            if (leave == -1) return false;
            double piv = d[leave];
            for (int i = 0; i < R; ++i) Binv[leave][i] /= piv;
            xB[leave] /= piv;
            for (int r = 0; r < R; ++r) if (r != leave) {
                double f = d[r]; if (fabs(f) < 1e-15) continue;
                for (int i = 0; i < R; ++i) Binv[r][i] -= f * Binv[leave][i];
                xB[r] -= f * xB[leave];
                if (xB[r] < 0 && xB[r] > -1e-12) xB[r] = 0.0;
            }
            basis[leave] = enter;
        }
        return false;
    };
    vector<double> c1(total_vars, 0.0);
    for (int r = 0; r < R; ++r) c1[m + R + r] = 1.0;
    if (!run_phase(c1, total_vars)) return {};
    double p1 = 0.0; for (int r = 0; r < R; ++r) if (basis[r] >= m + R) p1 += xB[r];
    if (p1 > 1e-7) return {};
    vector<double> c2(m + R, 0.0);
    for (int j = 0; j < m; ++j) c2[j] = 1.0;
    c2.resize(total_vars, 1e6);
    if (!run_phase(c2, m + R)) return {};
    double opt = 0.0;
    for (int r = 0; r < R; ++r) if (basis[r] < m) opt += xB[r];
    if (opt <= 1e-12) return {};
    return {1.0 / opt, true};
}

struct Digraph {
    int n; vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= 1ULL << v; in[v] |= 1ULL << u; } }
    void toggle_arc(int u, int v) { if (u != v) { out[u] ^= 1ULL << v; in[v] ^= 1ULL << u; } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool ok_deg(int max_in, int max_out) const {
        for (int i = 0; i < n; ++i) {
            int di = __builtin_popcountll(in[i]), do_ = __builtin_popcountll(out[i]);
            if (di == 0 || do_ == 0) return false;
            if (max_in > 0 && di > max_in) return false;
            if (max_out > 0 && do_ > max_out) return false;
        }
        return true;
    }
};

vector<uint64_t> enum_qks(const Digraph& D, int limit = 40000) {
    int n = D.n; uint64_t all_mask = (1ULL << n) - 1ULL;
    vector<uint64_t> in2(n, 0);
    for (int v = 0; v < n; ++v) {
        uint64_t m = (1ULL << v) | D.in[v], s = D.in[v];
        while (s) { int u = __builtin_ctzll(s); s &= s - 1; m |= D.in[u]; }
        in2[v] = m;
    }
    vector<uint64_t> qks;
    function<void(uint64_t, uint64_t, uint64_t, uint64_t)> dfs =
        [&](uint64_t Q, uint64_t cand, uint64_t c1, uint64_t c2) {
            if ((int)qks.size() >= limit) return;
            uint64_t uncov = all_mask & ~(c1 | c2);
            if (uncov == 0) {
                qks.push_back(Q);
                uint64_t c = cand;
                while (c) {
                    int u = __builtin_ctzll(c); c &= c - 1;
                    dfs(Q | (1ULL << u), c & ~(D.out[u] | D.in[u]), c1 | (1ULL << u) | D.out[u], c2);
                }
                return;
            }
            int bv = -1, bc = 1e9; uint64_t it = uncov;
            while (it) {
                int v = __builtin_ctzll(it); it &= it - 1;
                int cnt = __builtin_popcountll(in2[v] & cand);
                if (cnt == 0) return;
                if (cnt < bc) { bc = cnt; bv = v; if (cnt == 1) break; }
            }
            uint64_t opts = in2[bv] & cand, rem = cand;
            while (opts) {
                int u = __builtin_ctzll(opts); opts &= opts - 1;
                rem &= ~(1ULL << u);
                uint64_t nc2 = c2, o = D.out[u];
                while (o) { int w = __builtin_ctzll(o); o &= o - 1; nc2 |= D.out[w]; }
                dfs(Q | (1ULL << u), rem & ~(D.out[u] | D.in[u]), c1 | (1ULL << u) | D.out[u], nc2);
            }
        };
    dfs(0, all_mask, 0, 0);
    return qks;
}

double eval(const Digraph& D, bool strong) {
    auto qks = enum_qks(D);
    int n = D.n, m = (int)qks.size();
    if (m == 0) return 0.0;
    int R = strong ? 2 * n : n + 1;
    vector<vector<double>> cols(m, vector<double>(R, 0.0));
    for (int j = 0; j < m; ++j) {
        uint64_t Q = qks[j], np = Q, t = Q;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; np |= D.out[u]; }
        for (int v = 0; v < n; ++v) {
            cols[j][v] = ((np >> v) & 1ULL) ? 1.0 : 0.0;
            if (strong) cols[j][n + v] = ((Q >> v) & 1ULL) ? 0.0 : 1.0;
        }
        if (!strong) cols[j][n] = 1.0 - (double)__builtin_popcountll(Q) / (double)n;
    }
    auto r = solve_game_lp(R, cols);
    return r.ok ? r.beta : 1.0;
}

void run_deg_sa(int n, int max_in, int max_out, bool ori, bool strong, int trials, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    double best = 1e9; int ces = 0, evals = 0;
    for (int tr = 0; tr < trials; ++tr) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        for (int k = 0; k < 3 * n; ++k) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v) || (ori && D.has_arc(v, u))) continue;
            D.add_arc(u, v);
            if (!D.ok_deg(max_in, max_out)) D.toggle_arc(u, v);
        }
        double cur = eval(D, strong); evals++;
        if (cur < best) best = cur;
        if (cur < 0.5 - 1e-7) ces++;
        for (int st = 0; st < steps; ++st) {
            double temp = 0.03 * pow(0.01, (double)st / steps);
            int u = rng() % n, v = rng() % n; if (u == v) continue;
            Digraph D2 = D;
            if (ori) {
                if (D2.has_arc(u, v)) { D2.toggle_arc(u, v); if (rng() & 1) D2.add_arc(v, u); }
                else if (D2.has_arc(v, u)) { D2.toggle_arc(v, u); if (rng() & 1) D2.add_arc(u, v); }
                else D2.add_arc(u, v);
            } else D2.toggle_arc(u, v);
            if (!D2.ok_deg(max_in, max_out)) continue;
            double nxt = eval(D2, strong); evals++;
            if (nxt < best) best = nxt;
            if (nxt < 0.5 - 1e-7) ces++;
            if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / temp)) {
                D = D2; cur = nxt;
            }
        }
    }
    cout << "[DegSA " << (strong ? "StrongSim" : "Sim")
         << " n=" << setw(2) << n
         << " D-=" << max_in << " D+=" << max_out
         << (ori ? " ori" : " dig")
         << "] evals=" << evals << " CEs=" << ces
         << " min=" << fixed << setprecision(6) << best << "\n" << flush;
}

int main() {
    for (int n = 8; n <= 12; ++n) {
        run_deg_sa(n, 3, 0, true, false, 12, 250, 10000 + n);
        run_deg_sa(n, 0, 3, true, false, 12, 250, 20000 + n);
        run_deg_sa(n, 3, 0, false, true, 10, 200, 30000 + n);
        run_deg_sa(n, 0, 3, false, true, 10, 200, 40000 + n);
    }
    return 0;
}
