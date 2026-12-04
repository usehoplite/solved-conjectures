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

// Precompute for a digraph D: for each pivot v, all QKs of H_v = D - N^+[v],
// their coverage mask in H_v, and their lifted coverage mask in D!
struct PivotData {
    uint32_t hmask;
    vector<pair<uint32_t, uint32_t>> hcov_dcov; // (cov in H_v, lifted cov in D)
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
        if (k == 0) {
            pds[v].hcov_dcov.push_back({0u, (1u << v) | out[v]});
            continue;
        }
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

// Optimize weights w for a FIXED digraph D to minimize eval_exist_fast!
static pair<double, vector<double>> min_exist_over_w(int n, const vector<PivotData>& pds, mt19937& rng, int iters) {
    double best_g = 1.0;
    vector<double> best_w(n, 1.0);
    for (int r = 0; r < 6; ++r) {
        vector<double> w(n);
        for (int i = 0; i < n; ++i) w[i] = (r == 0) ? 1.0 : (double)(rng() % 200);
        double cg = eval_exist_fast(n, pds, w);
        if (cg < best_g) { best_g = cg; best_w = w; }
        for (int it = 0; it < iters; ++it) {
            int i = rng() % n;
            double ow = w[i];
            int mode = rng() % 5;
            if (mode == 0) w[i] = 0.0;
            else if (mode == 1) w[i] *= uniform_real_distribution<double>(0.2, 2.5)(rng);
            else w[i] = max(0.0, w[i] + uniform_real_distribution<double>(-50.0, 50.0)(rng));
            double ng = eval_exist_fast(n, pds, w);
            double temp = 0.03 * pow(0.01, (double)it / iters);
            if (ng <= cg || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cg - ng) / temp)) {
                cg = ng;
                if (cg < best_g) { best_g = cg; best_w = w; }
            } else w[i] = ow;
        }
    }
    return {best_g, best_w};
}

int main() {
    mt19937 rng(202604);
    double global_min_exist = 1.0;
    double global_min_qcl = 1.0;
    int exist_fails = 0, qcl_fails = 0;
    int total_graphs = 0;

    // 1. Test specific famous hard digraphs first: T5, P7, D6_CL-like, C5[I2] (n=10), etc.
    {
        // P7
        vector<uint32_t> p7(7, 0);
        for (int i = 0; i < 7; ++i)
            for (int d : {1, 2, 4}) p7[i] |= (1u << ((i + d) % 7));
        auto pds = precompute_pivots(7, p7);
        auto [eg, ew] = min_exist_over_w(7, pds, rng, 600);
        unordered_map<uint32_t, vector<uint32_t>> memo;
        auto qcl = compute_qcl(7, p7, 127u, memo);
        vector<vector<double>> M(qcl.size(), vector<double>(7, 0.0));
        for (size_t r = 0; r < qcl.size(); ++r) {
            uint32_t cov = qcl[r], qq = qcl[r];
            while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; cov |= p7[u]; }
            for (int x = 0; x < 7; ++x) if ((cov >> x) & 1u) M[r][x] = 1.0;
        }
        auto qlp = solve_minimax_lp(M, 7);
        cout << "P7: |Q_CL|=" << qcl.size() << " qcl_lp=" << fixed << setprecision(6) << qlp.val
             << " min_exist_gap=" << eg << endl;
    }

    // 2. Test high-alpha & general digraphs (n=6..10) with inner weight optimization!
    for (int n : {6, 7, 8, 9}) {
        int num_g = (n <= 7) ? 400 : (n == 8 ? 250 : 100);
        for (int gi = 0; gi < num_g; ++gi) {
            bool oriented = (gi % 2 == 0);
            int density = 2 + (gi % 4); // vary edge density!
            vector<uint32_t> out(n, 0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    int r = rng() % 10;
                    if (r < density) out[i] |= (1u << j);
                    else if (r < 2 * density) out[j] |= (1u << i);
                    else if (!oriented && r == 9) { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
            total_graphs++;
            // Check Q_CL LP
            unordered_map<uint32_t, vector<uint32_t>> memo;
            auto qcl = compute_qcl(n, out, (1u << n) - 1u, memo);
            vector<vector<double>> M(qcl.size(), vector<double>(n, 0.0));
            for (size_t r = 0; r < qcl.size(); ++r) {
                uint32_t cov = qcl[r], qq = qcl[r];
                while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; cov |= out[u]; }
                for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) M[r][x] = 1.0;
            }
            auto qlp = solve_minimax_lp(M, n);
            if (qlp.val < global_min_qcl) {
                global_min_qcl = qlp.val;
                auto allq = all_qks(n, out);
                cout << "[Q_CL MIN] n=" << n << " ori=" << oriented << " |Q_CL|=" << qcl.size()
                     << "/" << allq.size() << " lp=" << fixed << setprecision(6) << qlp.val << endl;
            }
            if (qlp.val < 0.5 - 1e-7) {
                qcl_fails++;
                cout << "!!! Q_CL FAIL n=" << n << " lp=" << qlp.val << endl;
                for (int a = 0; a < n; ++a) {
                    cout << "  " << a << " ->";
                    for (int b = 0; b < n; ++b) if ((out[a] >> b) & 1u) cout << " " << b;
                    cout << endl;
                }
            }

            // Check Existential-over-Q' with inner weight optimization
            auto pds = precompute_pivots(n, out);
            auto [eg, ew] = min_exist_over_w(n, pds, rng, (n <= 7) ? 300 : 180);
            if (eg < global_min_exist) {
                global_min_exist = eg;
                cout << "[EXIST-CL MIN] n=" << n << " ori=" << oriented
                     << " gap=" << fixed << setprecision(6) << eg << endl;
                if (eg < -1e-7) {
                    exist_fails++;
                    cout << "!!! EXIST-CL COUNTEREXAMPLE FOUND! w=";
                    for (double x : ew) cout << setprecision(3) << x << " ";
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
    cout << "=== Deep CL Summary ===" << endl;
    cout << "total_graphs=" << total_graphs << " qcl_fails=" << qcl_fails << " exist_fails=" << exist_fails << endl;
    cout << "global_min_qcl=" << fixed << setprecision(8) << global_min_qcl
         << " global_min_exist=" << global_min_exist << endl;
    return 0;
}
