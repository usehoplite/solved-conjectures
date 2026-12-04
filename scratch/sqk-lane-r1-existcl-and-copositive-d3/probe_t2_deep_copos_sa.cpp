#include <bits/stdc++.h>
using namespace std;

// Deep multi-seed SA for Target 2:
// Seed from:
//  (1) W20_allT (n=20, |T|=3, B(0)={4,5} subseteq T)
//  (2) W12_nonedgeT (n=12, |T|=2, non-edge in T)
//  (3) SBS(3) (n=19, |T|=3, shared blockers)
// Test BOTH:
//  - Any closed blocker SCC in T?
//  - Any copositivity failure w^T H w < 0 (for w >= 0) of multi-level H?
//  - Also check whether ANY H_{u, u} < 0 ever occurs!

struct D3Info {
    bool valid;
    int bcov_viol;
    vector<int> S_ok, T;
    vector<uint64_t> M, B;
    bool has_closed_T_scc;
};

D3Info analyze_d3(int n, const vector<uint64_t>& out) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<uint64_t> inn(n, 0), M(n, 0), n2(n, 0), B(n, 0);
    for (int u = 0; u < n; u++) {
        uint64_t o = out[u];
        while (o) { int v = __builtin_ctzll(o); o &= o - 1; inn[v] |= (1ULL << u); }
    }
    for (int u = 0; u < n; u++) {
        M[u] = all & ~(out[u] | inn[u] | (1ULL << u));
        if (__builtin_popcountll(M[u]) > 3) return {false, 999, {}, {}, {}, {}, false};
    }
    for (int u = 0; u < n; u++) {
        uint64_t mu = M[u];
        while (mu) {
            int x = __builtin_ctzll(mu); mu &= mu - 1;
            if (M[u] & M[x]) return {false, 999, {}, {}, {}, {}, false};
        }
    }
    for (int u = 0; u < n; u++) {
        uint64_t r = (1ULL << u) | out[u];
        uint64_t o = out[u];
        while (o) { int y = __builtin_ctzll(o); o &= o - 1; r |= out[y]; }
        n2[u] = r;
        B[u] = all & ~(r | M[u]);
    }
    int bcov = 0;
    for (int u = 0; u < n; u++) {
        uint64_t bu = B[u];
        while (bu) { int b = __builtin_ctzll(bu); bu &= bu - 1; if ((M[u] & inn[b]) == 0) bcov++; }
    }
    vector<int> S_ok, T;
    for (int u = 0; u < n; u++) {
        bool ok = false;
        if (M[u] == 0) ok = (B[u] == 0);
        else {
            vector<int> mq;
            uint64_t mu = M[u];
            while (mu) { int m = __builtin_ctzll(mu); mu &= mu - 1; if ((n2[u] | n2[m]) == all) mq.push_back(m); }
            for (int m : mq) if ((M[u] & ~((1ULL << m) | out[m])) == 0) ok = true;
            for (size_t i = 0; i < mq.size() && !ok; i++)
                for (size_t j = i + 1; j < mq.size() && !ok; j++)
                    if ((M[u] & ~((1ULL << mq[i]) | out[mq[i]] | (1ULL << mq[j]) | out[mq[j]])) == 0) ok = true;
        }
        if (ok) S_ok.push_back(u); else T.push_back(u);
    }
    uint64_t reach = 0;
    for (int s : S_ok) reach |= (1ULL << s);
    bool ch = true;
    while (ch) {
        ch = false;
        for (int u : T) if (!((reach >> u) & 1) && (B[u] & reach)) { reach |= (1ULL << u); ch = true; }
    }
    bool closed = false;
    for (int u : T) if (!((reach >> u) & 1)) closed = true;
    return {true, bcov, S_ok, T, M, B, closed};
}

pair<double, double> eval_H_copos(int n, const vector<uint64_t>& out, const D3Info& info) {
    if (info.has_closed_T_scc) return {-999.0, -999.0};
    vector<bool> inS(n, false);
    for (int s : info.S_ok) inS[s] = true;
    vector<vector<double>> beta(n, vector<double>(n, 0.0));
    for (int s : info.S_ok) beta[s][s] = 1.0;
    for (int it = 0; it < 50; it++) {
        auto nxt = beta;
        for (int u : info.T) {
            int deg = __builtin_popcountll(info.B[u]);
            if (deg == 0) continue;
            fill(nxt[u].begin(), nxt[u].end(), 0.0);
            uint64_t bu = info.B[u];
            while (bu) {
                int b = __builtin_ctzll(bu); bu &= bu - 1;
                for (int s : info.S_ok) nxt[u][s] += beta[b][s] / deg;
            }
        }
        beta.swap(nxt);
    }
    auto Fh = [&](int v, int x) -> double {
        if (v == x || ((out[x] >> v) & 1)) return 0.5;
        if ((info.M[x] >> v) & 1) return 0.0;
        return -0.5;
    };
    vector<vector<double>> Q(n, vector<double>(n, 0.0)), H(n, vector<double>(n, 0.0));
    for (int v = 0; v < n; v++)
        for (int u = 0; u < n; u++) {
            if (inS[u]) Q[v][u] = Fh(v, u);
            else {
                double val = 0.0;
                for (int s : info.S_ok) if (beta[u][s] > 0) val += beta[u][s] * Fh(v, s);
                Q[v][u] = val;
            }
        }
    double min_diag = 1e9;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) H[i][j] = Q[i][j] + Q[j][i];
        min_diag = min(min_diag, H[i][i]);
    }
    double min_val = min_diag;
    mt19937 rng(123);
    for (int st = 0; st < 10; st++) {
        vector<double> w(n, 0.0);
        if (st == 0) { for (int u : info.T) w[u] = 1.0 / max(1, (int)info.T.size()); }
        else {
            double s = 0;
            for (int i = 0; i < n; i++) {
                double r = (inS[i] ? 0.3 : 1.0) * uniform_real_distribution<double>(0, 1)(rng);
                w[i] = r; s += r;
            }
            for (int i = 0; i < n; i++) w[i] /= s;
        }
        for (int it = 0; it < 50; it++) {
            vector<double> g(n, 0.0);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) g[i] += H[i][j] * w[j];
            int k = min_element(g.begin(), g.end()) - g.begin();
            double ww = 0, wk = g[k], kk = H[k][k];
            for (int i = 0; i < n; i++) ww += w[i] * g[i];
            double denom = ww - 2 * wk + kk;
            double a = (denom > 1e-15) ? max(0.0, min(1.0, (ww - wk) / denom)) : (wk < ww ? 1.0 : 0.0);
            for (int i = 0; i < n; i++) w[i] *= (1.0 - a);
            w[k] += a;
        }
        double val = 0.0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) val += w[i] * H[i][j] * w[j];
        if (val < min_val) min_val = val;
    }
    return {min_val, min_diag};
}

vector<uint64_t> build_sbs(int d) {
    int n = 4 + 5 * d;
    vector<uint64_t> out(n, 0);
    out[1] |= (1ULL << 2); out[2] |= (1ULL << 3); out[3] |= (1ULL << 1);
    auto idx = [&](int j, int off) { return 4 + 5 * j + off; };
    for (int j = 0; j < d; j++) {
        int u = idx(j, 0), a = idx(j, 1), c = idx(j, 2), e = idx(j, 3), x = idx(j, 4);
        out[a] |= (1ULL << c); out[c] |= (1ULL << e); out[e] |= (1ULL << a);
        out[u] |= (1ULL << 0);
        for (int r : {1, 2, 3}) out[r] |= (1ULL << u);
        out[a] |= (1ULL << 1); out[1] |= (1ULL << c) | (1ULL << e);
        out[c] |= (1ULL << 2); out[2] |= (1ULL << e) | (1ULL << a);
        out[e] |= (1ULL << 3); out[3] |= (1ULL << a) | (1ULL << c);
        out[a] |= (1ULL << 0); out[c] |= (1ULL << 0); out[e] |= (1ULL << 0);
        out[x] |= (1ULL << u) | (1ULL << 1) | (1ULL << 2) | (1ULL << 3);
        out[0] |= (1ULL << x);
    }
    for (int j = 0; j < d; j++) {
        int uj = idx(j, 0), aj = idx(j, 1), cj = idx(j, 2), ej = idx(j, 3), xj = idx(j, 4);
        for (int k = 0; k < d; k++) {
            if (j == k) continue;
            int uk = idx(k, 0), ak = idx(k, 1), ck = idx(k, 2), ek = idx(k, 3), xk = idx(k, 4);
            out[xj] |= (1ULL << uk) | (1ULL << ak) | (1ULL << ck) | (1ULL << ek);
            out[aj] |= (1ULL << uk) | (1ULL << ck);
            out[cj] |= (1ULL << uk) | (1ULL << ek);
            out[ej] |= (1ULL << uk) | (1ULL << ak);
            if (((k - j + d) % d) <= (d - 1) / 2) {
                out[uj] |= (1ULL << uk); out[aj] |= (1ULL << ak);
                out[cj] |= (1ULL << ck); out[ej] |= (1ULL << ek); out[xj] |= (1ULL << xk);
            }
        }
    }
    return out;
}

int main() {
    auto sbs3 = build_sbs(3);
    int n = (int)sbs3.size();
    auto info0 = analyze_d3(n, sbs3);
    auto [c0, d0] = eval_H_copos(n, sbs3, info0);
    cout << "[SBS(3), n=" << n << "] valid=" << info0.valid << " bcov=" << info0.bcov_viol
         << " |T|=" << info0.T.size() << " min_copos=" << c0 << " min_diag=" << d0 << "\n";

    // SA mutating BOTH arcs AND non-edges (while keeping Delta <= 3, alpha <= 2, bcov == 0, |T| >= 1)
    mt19937_64 rng(20261204);
    int valid_evals = 0, closed_hits = 0, neg_hits = 0, max_T = 0;
    double gmin_cop = c0, gmin_diag = d0;
    for (int restart = 0; restart < 40; restart++) {
        auto out = sbs3;
        auto cur = info0;
        double cur_val = c0;
        for (int step = 0; step < 500; step++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            auto old_out = out;
            int op = rng() % 10;
            if (op < 7) {
                // Flip arc (if adjacent)
                bool uv = (out[u] >> v) & 1, vu = (out[v] >> u) & 1;
                if (!uv && !vu) continue;
                if (uv && !vu) { out[u] &= ~(1ULL << v); out[v] |= (1ULL << u); }
                else if (vu && !uv) { out[v] &= ~(1ULL << u); out[u] |= (1ULL << v); }
                else { out[u] &= ~(1ULL << v); }
            } else if (op < 9) {
                // Toggle non-edge <-> arc
                bool uv = (out[u] >> v) & 1, vu = (out[v] >> u) & 1;
                if (!uv && !vu) {
                    if (rng() & 1) out[u] |= (1ULL << v); else out[v] |= (1ULL << u);
                } else {
                    out[u] &= ~(1ULL << v); out[v] &= ~(1ULL << u);
                }
            } else {
                // Add digon
                out[u] |= (1ULL << v); out[v] |= (1ULL << u);
            }
            auto nxt = analyze_d3(n, out);
            if (!nxt.valid || nxt.bcov_viol > 0 || nxt.T.empty()) {
                out = old_out; continue;
            }
            valid_evals++;
            max_T = max(max_T, (int)nxt.T.size());
            if (nxt.has_closed_T_scc) {
                closed_hits++;
                cout << "!!! CLOSED T-SCC FOUND in SBS3-seeded SA! |T|=" << nxt.T.size() << "\n";
            }
            auto [val, md] = eval_H_copos(n, out, nxt);
            if (val < gmin_cop) gmin_cop = val;
            if (md < gmin_diag) gmin_diag = md;
            if (val < -1e-6) {
                neg_hits++;
                cout << "!!! COPOSITIVITY BROKEN: val=" << val << " min_diag=" << md << " |T|=" << nxt.T.size() << "\n";
            }
            double Temp = 0.04 * pow(0.01, step / 500.0);
            if (val <= cur_val || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_val - val) / Temp)) {
                cur_val = val;
            } else {
                out = old_out;
            }
        }
    }
    cout << "[SBS3-seeded arc+nonedge+digon SA] valid_evals=" << valid_evals << " max|T|=" << max_T
         << " closed_T=" << closed_hits << " neg_copos=" << neg_hits
         << " gmin_cop=" << gmin_cop << " gmin_diag=" << gmin_diag << "\n";
    return 0;
}
