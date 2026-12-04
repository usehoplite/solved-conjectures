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
        int v = __builtin_ctz(m);
        m &= m - 1;
        uint32_t rem = mask & ~((1u << v) | out[v]);
        auto sub = compute_qcl(n, out, rem, memo);
        for (uint32_t q : sub) {
            bool hit_v = false;
            uint32_t qq = q;
            while (qq) {
                int u = __builtin_ctz(qq);
                qq &= qq - 1;
                if ((out[u] >> v) & 1u) { hit_v = true; break; }
            }
            uint32_t lifted = hit_v ? q : (q | (1u << v));
            res.push_back(lifted);
        }
    }
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    return memo[mask] = res;
}

static double eval_exist_cl_gap(int n, const vector<uint32_t>& out, const vector<double>& w) {
    double Wtot = 0.0;
    for (int i = 0; i < n; ++i) Wtot += w[i];
    if (Wtot <= 1e-12) return 1.0;

    uint32_t full = (1u << n) - 1u;
    double best_gap = -1e9;
    for (int v = 0; v < n; ++v) {
        uint32_t rem = full & ~((1u << v) | out[v]);
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((rem >> i) & 1u) verts.push_back(i);
        int k = (int)verts.size();
        double Wh = 0.0;
        for (int u : verts) Wh += w[u];
        if (k == 0) return 0.5;
        vector<uint32_t> hout(k, 0);
        for (int a = 0; a < k; ++a)
            for (int b = 0; b < k; ++b)
                if ((out[verts[a]] >> verts[b]) & 1u) hout[a] |= (1u << b);
        auto hqks = all_qks(k, hout);
        for (uint32_t hq : hqks) {
            uint32_t hcov = hq, qq = hq;
            while (qq) { int a = __builtin_ctz(qq); qq &= qq - 1; hcov |= hout[a]; }
            double w_hcov = 0.0;
            for (int a = 0; a < k; ++a) if ((hcov >> a) & 1u) w_hcov += w[verts[a]];
            if (w_hcov + 1e-11 < 0.5 * Wh) continue;

            uint32_t qD = 0;
            bool hit_v = false;
            qq = hq;
            while (qq) {
                int a = __builtin_ctz(qq); qq &= qq - 1;
                int u = verts[a];
                qD |= (1u << u);
                if ((out[u] >> v) & 1u) hit_v = true;
            }
            if (!hit_v) qD |= (1u << v);
            uint32_t dcov = qD;
            qq = qD;
            while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; dcov |= out[u]; }
            double w_dcov = 0.0;
            for (int i = 0; i < n; ++i) if ((dcov >> i) & 1u) w_dcov += w[i];
            double gap = (w_dcov - 0.5 * Wtot) / Wtot;
            if (gap > best_gap) best_gap = gap;
        }
    }
    return best_gap;
}

int main() {
    mt19937 rng(2026);
    double min_qcl_lp = 1.0;
    double min_exist_gap = 1.0;
    int qcl_evals = 0, exist_evals = 0;
    int qcl_fails = 0, exist_fails = 0;
    int strict_subset_count = 0;

    for (int n : {6, 7, 8, 9, 10}) {
        int restarts = (n <= 8) ? 60 : (n == 9 ? 30 : 12);
        for (int rep = 0; rep < restarts; ++rep) {
            bool oriented = (rep % 2 == 0);
            vector<uint32_t> out(n, 0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    int r = rng() % 10;
                    if (r < 4) out[i] |= (1u << j);
                    else if (r < 8) out[j] |= (1u << i);
                    else if (!oriented && r == 8) { out[i] |= (1u << j); out[j] |= (1u << i); }
                }

            auto eval_qcl = [&](const vector<uint32_t>& g, vector<double>& w_opt) -> double {
                unordered_map<uint32_t, vector<uint32_t>> memo;
                auto qcl = compute_qcl(n, g, (1u << n) - 1u, memo);
                qcl_evals++;
                vector<vector<double>> M(qcl.size(), vector<double>(n, 0.0));
                for (size_t r = 0; r < qcl.size(); ++r) {
                    uint32_t cov = qcl[r], qq = qcl[r];
                    while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; cov |= g[u]; }
                    for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) M[r][x] = 1.0;
                }
                auto lp = solve_minimax_lp(M, n);
                w_opt = lp.w;
                if (lp.val < min_qcl_lp) {
                    min_qcl_lp = lp.val;
                    auto allq = all_qks(n, g);
                    if (qcl.size() < allq.size()) strict_subset_count++;
                    cout << "[Q_CL NEW MIN] n=" << n << " ori=" << oriented
                         << " |Q_CL|=" << qcl.size() << "/" << allq.size()
                         << " lp=" << fixed << setprecision(6) << lp.val << endl;
                }
                if (lp.val < 0.5 - 1e-7) qcl_fails++;
                return lp.val;
            };

            vector<double> cur_w;
            double cur_v = eval_qcl(out, cur_w);
            if (!cur_w.empty()) {
                double eg = eval_exist_cl_gap(n, out, cur_w);
                exist_evals++;
                if (eg < min_exist_gap) {
                    min_exist_gap = eg;
                    cout << "[EXIST-CL NEW MIN from LP-w] n=" << n << " gap=" << fixed << setprecision(6) << eg << endl;
                }
                if (eg < -1e-7) exist_fails++;
            }

            int steps = (n <= 8) ? 150 : 60;
            for (int st = 0; st < steps; ++st) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                if (i > j) swap(i, j);
                uint32_t oi = out[i], oj = out[j];
                int ns = oriented ? (rng() % 3) : (rng() % 4);
                out[i] = (out[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                out[j] = (out[j] & ~(1u << i)) | ((ns & 1u) << i);
                vector<double> nw;
                double nv = eval_qcl(out, nw);
                if (nv <= cur_v || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_v - nv) / 0.03)) {
                    cur_v = nv; cur_w = nw;
                } else {
                    out[i] = oi; out[j] = oj;
                }
            }
        }
    }

    for (int n : {6, 7, 8, 9}) {
        int restarts = (n <= 8) ? 50 : 25;
        for (int rep = 0; rep < restarts; ++rep) {
            bool oriented = (rep % 2 == 0);
            vector<uint32_t> out(n, 0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    int r = rng() % 10;
                    if (r < 4) out[i] |= (1u << j);
                    else if (r < 8) out[j] |= (1u << i);
                    else if (!oriented && r == 8) { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
            vector<double> w(n);
            for (int i = 0; i < n; ++i) w[i] = (double)(rng() % 100 + 1);
            double cur_g = eval_exist_cl_gap(n, out, w);
            exist_evals++;
            for (int st = 0; st < 250; ++st) {
                if (st % 2 == 0) {
                    int idx = rng() % n;
                    double old_w = w[idx];
                    if (rng() % 5 == 0) w[idx] = 0.0;
                    else w[idx] = max(0.0, w[idx] + uniform_real_distribution<double>(-40.0, 40.0)(rng));
                    double ng = eval_exist_cl_gap(n, out, w);
                    exist_evals++;
                    if (ng < min_exist_gap) {
                        min_exist_gap = ng;
                        cout << "[EXIST-CL JOINT NEW MIN] n=" << n << " ori=" << oriented
                             << " gap=" << fixed << setprecision(6) << ng << endl;
                        if (ng < -1e-7) {
                            exist_fails++;
                            cout << "  FOUND COUNTEREXAMPLE! w=";
                            for (double x : w) cout << x << " ";
                            cout << endl;
                            for (int a = 0; a < n; ++a) {
                                cout << "  " << a << " ->";
                                for (int b = 0; b < n; ++b) if ((out[a] >> b) & 1u) cout << " " << b;
                                cout << endl;
                            }
                        }
                    }
                    double temp = 0.04 * pow(0.05, (double)st / 250.0);
                    if (ng <= cur_g || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_g - ng) / temp)) {
                        cur_g = ng;
                    } else {
                        w[idx] = old_w;
                    }
                } else {
                    int i = rng() % n, j = rng() % n;
                    if (i == j) continue;
                    if (i > j) swap(i, j);
                    uint32_t oi = out[i], oj = out[j];
                    int ns = oriented ? (rng() % 3) : (rng() % 4);
                    out[i] = (out[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                    out[j] = (out[j] & ~(1u << i)) | ((ns & 1u) << i);
                    double ng = eval_exist_cl_gap(n, out, w);
                    exist_evals++;
                    if (ng < min_exist_gap) {
                        min_exist_gap = ng;
                        cout << "[EXIST-CL JOINT NEW MIN] n=" << n << " ori=" << oriented
                             << " gap=" << fixed << setprecision(6) << ng << endl;
                    }
                    if (ng < -1e-7) exist_fails++;
                    double temp = 0.04 * pow(0.05, (double)st / 250.0);
                    if (ng <= cur_g || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_g - ng) / temp)) {
                        cur_g = ng;
                    } else {
                        out[i] = oi; out[j] = oj;
                    }
                }
            }
        }
    }

    cout << "=== Q_CL & Existential-CL Summary ===" << endl;
    cout << "qcl_evals=" << qcl_evals << " qcl_fails=" << qcl_fails
         << " min_qcl_lp=" << fixed << setprecision(8) << min_qcl_lp << endl;
    cout << "exist_evals=" << exist_evals << " exist_fails=" << exist_fails
         << " min_exist_gap=" << min_exist_gap << endl;
    return 0;
}
