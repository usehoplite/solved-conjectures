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

struct PivotData {
    uint32_t hmask;
    vector<pair<uint32_t, uint32_t>> hcov_dcov;
};

static vector<PivotData> precompute_pivots(int n, const vector<uint32_t>& out) {
    uint32_t full = (1u << n) - 1u;
    vector<PivotData> pds(n);
    for (int v = 0; v < n; ++v) {
        uint32_t rem = full & ~((1u << v) | out[v]);
        pds[v].hmask = rem;
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((rem >> i) & 1u) verts.push_back(i);
        int k = (int)verts.size();
        if (k == 0) { pds[v].hcov_dcov.push_back({0u, (1u << v) | out[v]}); continue; }
        vector<uint32_t> hout(k, 0);
        for (int a = 0; a < k; ++a)
            for (int b = 0; b < k; ++b)
                if ((out[verts[a]] >> verts[b]) & 1u) hout[a] |= (1u << b);
        auto hqks = all_qks(k, hout);
        for (uint32_t hq : hqks) {
            uint32_t hcov = 0, qD = 0;
            bool hit_v = false;
            uint32_t qq = hq;
            while (qq) {
                int a = __builtin_ctz(qq); qq &= qq - 1;
                int u = verts[a];
                qD |= (1u << u);
                hcov |= (1u << u) | (out[u] & rem);
                if ((out[u] >> v) & 1u) hit_v = true;
            }
            if (!hit_v) qD |= (1u << v);
            uint32_t dcov = qD;
            qq = qD;
            while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; dcov |= out[u]; }
            pds[v].hcov_dcov.push_back({hcov, dcov});
        }
    }
    return pds;
}

static double eval_exist_fast(int n, const vector<PivotData>& pds, const vector<double>& w) {
    double Wtot = 0.0;
    for (int i = 0; i < n; ++i) Wtot += w[i];
    if (Wtot <= 1e-12) return 1.0;
    double best_gap = -1e9;
    for (int v = 0; v < n; ++v) {
        double Wh = 0.0;
        uint32_t hm = pds[v].hmask;
        while (hm) { int i = __builtin_ctz(hm); hm &= hm - 1; Wh += w[i]; }
        for (auto [hcov, dcov] : pds[v].hcov_dcov) {
            double wh = 0.0, wd = 0.0;
            uint32_t m1 = hcov;
            while (m1) { int i = __builtin_ctz(m1); m1 &= m1 - 1; wh += w[i]; }
            if (wh + 1e-11 < 0.5 * Wh) continue;
            uint32_t m2 = dcov;
            while (m2) { int i = __builtin_ctz(m2); m2 &= m2 - 1; wd += w[i]; }
            double gap = (wd - 0.5 * Wtot) / Wtot;
            if (gap > best_gap) best_gap = gap;
        }
    }
    return best_gap;
}

int main() {
    mt19937 rng(112233);
    double min_tourney_exist = 1.0, min_sparse_qcl = 1.0, min_sparse_exist = 1.0;
    int tourney_fails = 0, sparse_qcl_fails = 0, sparse_exist_fails = 0;

    // 1. Tournaments n = 6..11 (testing Existential-over-Q' with aggressive weight SA!)
    for (int n : {6, 7, 8, 9, 10}) {
        int num_t = (n <= 8) ? 200 : 80;
        for (int ti = 0; ti < num_t; ++ti) {
            vector<uint32_t> out(n, 0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i);
            auto pds = precompute_pivots(n, out);
            // Optimize w
            for (int r = 0; r < 5; ++r) {
                vector<double> w(n);
                for (int i = 0; i < n; ++i) w[i] = (r == 0) ? 1.0 : (double)(rng() % 500);
                double cg = eval_exist_fast(n, pds, w);
                for (int it = 0; it < 400; ++it) {
                    int idx = rng() % n;
                    double ow = w[idx];
                    if (rng() % 5 == 0) w[idx] = 0.0;
                    else w[idx] = max(0.0, w[idx] + uniform_real_distribution<double>(-100.0, 100.0)(rng));
                    double ng = eval_exist_fast(n, pds, w);
                    if (ng <= cg || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cg - ng) / (0.02 * pow(0.01, (double)it/400.0)))) {
                        cg = ng;
                    } else w[idx] = ow;
                }
                if (cg < min_tourney_exist) {
                    min_tourney_exist = cg;
                    cout << "[TOURNEY EXIST-CL MIN] n=" << n << " gap=" << fixed << setprecision(6) << cg << endl;
                    if (cg < -1e-7) {
                        tourney_fails++;
                        cout << "!!! TOURNEY COUNTEREXAMPLE! w=";
                        for (double x : w) cout << setprecision(3) << x << " ";
                        cout << endl;
                        for (int a = 0; a < n; ++a) {
                            cout << "  " << a << " ->";
                            for (int b = 0; b < n; ++b) if ((out[a] >> b) & 1u) cout << " " << b;
                            cout << endl;
                        }
                    }
                }
            }
        }
    }

    // 2. Sparse / high-alpha digraphs n = 7..10 specifically looking for |Q_CL| < |all QKs| and small Q_CL LP!
    int strict_count = 0;
    for (int n : {7, 8, 9, 10}) {
        int restarts = (n <= 8) ? 50 : 25;
        for (int rep = 0; rep < restarts; ++rep) {
            vector<uint32_t> out(n, 0);
            int p_edge = 15 + (rep % 4) * 15; // 15%..60% density
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    int r = rng() % 100;
                    if (r < p_edge / 2) out[i] |= (1u << j);
                    else if (r < p_edge) out[j] |= (1u << i);
                }
            unordered_map<uint32_t, vector<uint32_t>> memo;
            auto qcl = compute_qcl(n, out, (1u << n) - 1u, memo);
            auto allq = all_qks(n, out);
            if (qcl.size() < allq.size()) strict_count++;
            vector<vector<double>> M(qcl.size(), vector<double>(n, 0.0));
            for (size_t r = 0; r < qcl.size(); ++r) {
                uint32_t cov = qcl[r], qq = qcl[r];
                while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; cov |= out[u]; }
                for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) M[r][x] = 1.0;
            }
            auto qlp = solve_minimax_lp(M, n);
            if (qlp.val < min_sparse_qcl) {
                min_sparse_qcl = qlp.val;
                cout << "[SPARSE Q_CL MIN] n=" << n << " |Q_CL|=" << qcl.size() << "/" << allq.size()
                     << " lp=" << fixed << setprecision(6) << qlp.val << endl;
            }
            if (qlp.val < 0.5 - 1e-7) {
                sparse_qcl_fails++;
                cout << "!!! SPARSE Q_CL FAIL n=" << n << " lp=" << qlp.val << endl;
            }
            if (n <= 9 && !qlp.w.empty()) {
                auto pds = precompute_pivots(n, out);
                double eg = eval_exist_fast(n, pds, qlp.w);
                if (eg < min_sparse_exist) {
                    min_sparse_exist = eg;
                    cout << "[SPARSE EXIST-CL MIN] n=" << n << " gap=" << fixed << setprecision(6) << eg << endl;
                }
                if (eg < -1e-7) sparse_exist_fails++;
            }
        }
    }
    cout << "=== Tournament & Sparse CL Summary ===" << endl;
    cout << "tourney_fails=" << tourney_fails << " min_tourney_exist=" << fixed << setprecision(6) << min_tourney_exist << endl;
    cout << "strict_subset_count=" << strict_count << " sparse_qcl_fails=" << sparse_qcl_fails
         << " min_sparse_qcl=" << min_sparse_qcl << " sparse_exist_fails=" << sparse_exist_fails
         << " min_sparse_exist=" << min_sparse_exist << endl;
    return 0;
}
