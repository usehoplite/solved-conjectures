#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>
#include <unordered_map>

using namespace std;

static vector<uint32_t> compute_qcl(int n, const vector<uint32_t>& out, uint32_t mask,
                                    unordered_map<uint32_t, vector<uint32_t>>& memo) {
    if (mask == 0) return {0u};
    auto it = memo.find(mask);
    if (it != memo.end()) return it->second;
    vector<uint32_t> res;
    uint32_t m = mask;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        uint32_t rem = mask & ~((1u << v) | out[v]);
        auto sub = compute_qcl(n, out, rem, memo);
        for (uint32_t q : sub) {
            bool hit_v = false;
            uint32_t qq = q;
            while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; if ((out[u] >> v) & 1u) { hit_v = true; break; } }
            res.push_back(hit_v ? q : (q | (1u << v)));
        }
    }
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    return memo[mask] = res;
}

static double eval_exist_cl(int n, const vector<uint32_t>& out, const vector<double>& w) {
    double Wtot = 0; for (double x : w) Wtot += x;
    if (Wtot <= 1e-12) return 1.0;
    uint32_t full = (1u << n) - 1u;
    double best_gap = -1e9;
    for (int v = 0; v < n; ++v) {
        uint32_t rem = full & ~((1u << v) | out[v]);
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((rem >> i) & 1u) verts.push_back(i);
        int k = (int)verts.size();
        if (k == 0) return 0.5;
        double Wh = 0; for (int u : verts) Wh += w[u];
        vector<uint32_t> hout(k, 0);
        for (int a = 0; a < k; ++a)
            for (int b = 0; b < k; ++b)
                if ((out[verts[a]] >> verts[b]) & 1u) hout[a] |= (1u << b);
        auto hqks = all_qks(k, hout);
        for (uint32_t hq : hqks) {
            uint32_t hcov = hq, qq = hq;
            while (qq) { int a = __builtin_ctz(qq); qq &= qq - 1; hcov |= hout[a]; }
            double wh = 0; for (int a = 0; a < k; ++a) if ((hcov >> a) & 1u) wh += w[verts[a]];
            if (wh + 1e-11 < 0.5 * Wh) continue;
            uint32_t qD = 0; bool hit_v = false; qq = hq;
            while (qq) {
                int a = __builtin_ctz(qq); qq &= qq - 1;
                int u = verts[a]; qD |= (1u << u);
                if ((out[u] >> v) & 1u) hit_v = true;
            }
            if (!hit_v) qD |= (1u << v);
            uint32_t dcov = qD; qq = qD;
            while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; dcov |= out[u]; }
            double wd = 0; for (int i = 0; i < n; ++i) if ((dcov >> i) & 1u) wd += w[i];
            best_gap = max(best_gap, (wd - 0.5 * Wtot) / Wtot);
        }
    }
    return best_gap;
}

int main() {
    mt19937 rng(888777);
    double min_qcl = 1.0, min_exist = 1.0;
    int qcl_fails = 0, exist_fails = 0, evals = 0, strict_hits = 0;

    for (int n : {6, 7, 8, 9}) {
        int restarts = (n <= 8) ? 60 : 30;
        for (int rep = 0; rep < restarts; ++rep) {
            bool oriented = (rep % 2 == 0);
            vector<uint32_t> g(n, 0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    int r = rng() % 10;
                    if (r < 4) g[i] |= (1u << j);
                    else if (r < 8) g[j] |= (1u << i);
                    else if (!oriented && r == 8) { g[i] |= (1u << j); g[j] |= (1u << i); }
                }

            auto eval = [&](const vector<uint32_t>& gr, double& qval, vector<double>& wopt) -> double {
                unordered_map<uint32_t, vector<uint32_t>> memo;
                auto qcl = compute_qcl(n, gr, (1u << n) - 1u, memo);
                auto allq = all_qks(n, gr);
                evals++;
                if (qcl.size() < allq.size()) strict_hits++;
                vector<vector<double>> M(qcl.size(), vector<double>(n, 0.0));
                for (size_t r = 0; r < qcl.size(); ++r) {
                    uint32_t cov = qcl[r], qq = qcl[r];
                    while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; cov |= gr[u]; }
                    for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) M[r][x] = 1.0;
                }
                auto lp = solve_minimax_lp(M, n);
                qval = lp.val;
                wopt = lp.w;
                if (qval < min_qcl) {
                    min_qcl = qval;
                    cout << "[QCL NEW MIN] n=" << n << " ori=" << oriented
                         << " |Q_CL|=" << qcl.size() << "/" << allq.size()
                         << " lp=" << fixed << setprecision(6) << qval << endl;
                }
                if (qval < 0.5 - 1e-7) {
                    qcl_fails++;
                    cout << "!!! Q_CL COUNTEREXAMPLE n=" << n << " lp=" << qval << endl;
                    for (int a = 0; a < n; ++a) {
                        cout << "  " << a << " ->";
                        for (int b = 0; b < n; ++b) if ((gr[a] >> b) & 1u) cout << " " << b;
                        cout << endl;
                    }
                }
                double ratio = (double)qcl.size() / max(1.0, (double)allq.size());
                return qval + 0.05 * ratio;
            };

            double cq = 1.0; vector<double> cw;
            double cs = eval(g, cq, cw);
            int steps = (n <= 8) ? 200 : 80;
            for (int st = 0; st < steps; ++st) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                if (i > j) swap(i, j);
                uint32_t oi = g[i], oj = g[j];
                int ns = oriented ? (rng() % 3) : (rng() % 4);
                g[i] = (g[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                g[j] = (g[j] & ~(1u << i)) | ((ns & 1u) << i);
                double nq = 1.0; vector<double> nw;
                double nsv = eval(g, nq, nw);
                if (nsv <= cs || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cs - nsv) / 0.02)) {
                    cs = nsv; cq = nq; cw = nw;
                } else { g[i] = oi; g[j] = oj; }
            }
            if (!cw.empty()) {
                double eg = eval_exist_cl(n, g, cw);
                if (eg < min_exist) {
                    min_exist = eg;
                    cout << "[EXIST-CL FROM QCL-OPT] n=" << n << " gap=" << fixed << setprecision(6) << eg << endl;
                }
                if (eg < -1e-7) exist_fails++;
            }
        }
    }
    cout << "=== Q_CL Strict-Subset SA Summary ===" << endl;
    cout << "evals=" << evals << " strict_hits=" << strict_hits
         << " qcl_fails=" << qcl_fails << " exist_fails=" << exist_fails << endl;
    cout << "min_qcl=" << fixed << setprecision(8) << min_qcl
         << " min_exist=" << min_exist << endl;
    return 0;
}
