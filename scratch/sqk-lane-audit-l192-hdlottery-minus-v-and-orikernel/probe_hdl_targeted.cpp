#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

bool is_source_free(const Digraph& D) {
    for (int i = 0; i < D.n; i++) if (D.in[i] == 0) return false;
    return true;
}

bool is_sc(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == full;
}

void enum_qks(const Digraph& D, vector<uint32_t>& qks, int cap = 600) {
    qks.clear();
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    uint32_t np[16], npp[16];
    for (int u = 0; u < n; u++) {
        np[u] = (1u << u) | D.out[u];
        uint32_t s = np[u];
        uint32_t m = D.out[u];
        while (m) {
            int w = __builtin_ctz(m); m &= m - 1;
            s |= D.out[w];
        }
        npp[u] = s;
    }
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid, uint32_t cov2) {
        if ((int)qks.size() > cap) return;
        if (cov2 == full) qks.push_back(cur);
        if (idx == n) return;
        uint32_t rem_cov = cov2;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) rem_cov |= npp[i];
        }
        if (rem_cov != full) return;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) {
                dfs(i + 1, cur | (1u << i), forbid | (1u << i) | D.out[i] | D.in[i], cov2 | npp[i]);
            }
        }
    };
    dfs(0, 0, 0, 0);
}

double solve_hdl_minus_v(const Digraph& D, const vector<uint32_t>& qks, int v) {
    int n = D.n;
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    int R = 2 * n - 1;
    vector<vector<double>> T(m + 1, vector<double>(R + m + 1, 0.0));
    for (int j = 0; j < m; j++) {
        uint32_t Q = qks[j];
        uint32_t nplus = 0;
        uint32_t tmp = Q;
        while (tmp) {
            int w = __builtin_ctz(tmp); tmp &= tmp - 1;
            nplus |= D.out[w];
        }
        uint32_t nclosed = Q | nplus;
        int r = 0;
        for (int u = 0; u < n; u++) {
            if (u == v) continue;
            T[j][r++] = (Q & (1u << u)) ? 0.0 : 1.0;
        }
        for (int u = 0; u < n; u++) {
            if (u == v) continue;
            T[j][r++] = (nclosed & (1u << u)) ? 1.0 : 0.0;
        }
        double val_v = ((Q & (1u << v)) ? 0.5 : 0.0) + ((nplus & (1u << v)) ? 1.0 : 0.0);
        T[j][r++] = val_v;
        T[j][R + j] = 1.0;
        T[j][R + m] = 1.0;
    }
    for (int i = 0; i < R; i++) T[m][i] = -1.0;
    T[m][R + m] = 0.0;

    int cols = R + m;
    for (int iter = 0; iter < 5000; iter++) {
        int piv_c = -1;
        double best = -1e-9;
        for (int c = 0; c < cols; c++) {
            if (T[m][c] < best) { best = T[m][c]; piv_c = c; }
        }
        if (piv_c == -1) break;
        int piv_r = -1;
        double best_ratio = 1e100;
        for (int r = 0; r < m; r++) {
            if (T[r][piv_c] > 1e-9) {
                double ratio = T[r][cols] / T[r][piv_c];
                if (ratio < best_ratio - 1e-12) { best_ratio = ratio; piv_r = r; }
            }
        }
        if (piv_r == -1) return 0.0;
        double piv = T[piv_r][piv_c];
        for (int c = 0; c <= cols; c++) T[piv_r][c] /= piv;
        for (int r = 0; r <= m; r++) {
            if (r == piv_r) continue;
            double factor = T[r][piv_c];
            if (fabs(factor) > 1e-12) {
                for (int c = 0; c <= cols; c++) T[r][c] -= factor * T[piv_r][c];
            }
        }
    }
    double dual_opt = T[m][cols];
    if (dual_opt <= 1e-9) return 1.0;
    return 1.0 / dual_opt;
}

void print_graph(const Digraph& D, int v, double val, const char* tag) {
    cout << "[" << tag << "] FOUND CE! n=" << D.n << " v=" << v << " val=" << fixed << setprecision(6) << val
         << " sc=" << is_sc(D) << " sf=" << is_source_free(D) << "\nEdges: [";
    bool first = true;
    for (int i = 0; i < D.n; i++) {
        for (int j = 0; j < D.n; j++) {
            if (D.out[i] & (1u << j)) {
                if (!first) cout << ", ";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
        }
    }
    cout << "]\n" << flush;
}

// Evaluate with secondary score: prefer graphs where vertex v=2 has Pr[v in N+(Q)]=0 and N-(1) has few QK vertices
pair<double, double> score_targeted(const Digraph& D, int target_v, int& best_v) {
    vector<uint32_t> qks;
    enum_qks(D, qks, 500);
    if (qks.empty() || (int)qks.size() > 500) return {1.0, 1.0};
    // Check all v, but especially target_v
    double mn = 1e9;
    best_v = target_v;
    // First check target_v
    double tv = solve_hdl_minus_v(D, qks, target_v);
    mn = tv;
    if (tv < 0.5 - 1e-6) return {tv, 0.0};
    // Check if any vertex has 0 in-neighbors in QKs
    uint32_t in_any_qk = 0;
    for (uint32_t Q : qks) in_any_qk |= Q;
    double sec = 0.0;
    for (int v = 0; v < D.n; v++) {
        if ((D.in[v] & in_any_qk) == 0) {
            // v is NEVER in N+(Q)! Check HDLottery_{-v}
            double val = (v == target_v) ? tv : solve_hdl_minus_v(D, qks, v);
            if (val < mn) { mn = val; best_v = v; }
            sec -= 0.1;
        }
    }
    // Also reward having many Z0 vertices (not in any QK)
    int z0 = D.n - __builtin_popcount(in_any_qk);
    sec -= 0.05 * z0;
    // Also check all v if mn >= 0.5 and n <= 9
    if (mn >= 0.5 - 1e-6 && D.n <= 9) {
        for (int v = 0; v < D.n; v++) {
            if (v == target_v) continue;
            double val = solve_hdl_minus_v(D, qks, v);
            if (val < mn) { mn = val; best_v = v; }
        }
    }
    return {mn, sec};
}

int main() {
    mt19937 rng(12345);
    auto t0 = chrono::steady_clock::now();
    int total_eval = 0;
    double global_min = 1.0;

    // Strategy 1: Seed from D4 (0->1, 1->2, 2->0, 0->3, 3->1) + k extra vertices (n=5..10)
    // Keeping 1->2, 2->0, 0->1, 0->3, 3->1, N-(2)={1} initially, then mutating freely!
    for (int round = 0; round < 5000; round++) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration<double>(now - t0).count() > 25.0) break;

        int n = 5 + (round % 6); // n = 5..10
        bool oriented = (round % 4 != 0);
        bool keep_d4_core = (round % 2 == 0);

        Digraph D;
        D.n = n;
        memset(D.out, 0, sizeof(D.out));
        memset(D.in, 0, sizeof(D.in));
        auto add_e = [&](int u, int w) {
            D.out[u] |= (1u << w);
            D.in[w] |= (1u << u);
        };
        // D4 core on 0,1,2,3
        add_e(0, 1); add_e(1, 2); add_e(2, 0); add_e(0, 3); add_e(3, 1);
        // Connect extra vertices 4..n-1
        for (int i = 4; i < n; i++) {
            add_e(i - 1, i);
            add_e(i, 3);
            if (i == n - 1) add_e(i, 0);
        }
        // Random sparse arcs
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                if (i == j) continue;
                if (keep_d4_core && j == 2 && i != 1) continue; // keep N-(2)={1}
                if (D.out[i] & (1u << j)) continue;
                if (oriented && (D.out[j] & (1u << i))) continue;
                if ((rng() % 100) < 20) add_e(i, j);
            }
        }
        if (!is_source_free(D)) continue;

        int bv = 2;
        auto cur = score_targeted(D, 2, bv);
        total_eval++;
        if (cur.first < 0.5 - 1e-6) {
            print_graph(D, bv, cur.first, "SEED");
            return 0;
        }
        if (cur.first < global_min - 1e-6) {
            global_min = cur.first;
            cout << "[round " << round << " n=" << n << "] min=" << global_min << "\n" << flush;
        }

        for (int step = 0; step < 80; step++) {
            Digraph D2 = D;
            int u = rng() % n, w = rng() % n;
            if (u == w) continue;
            if (keep_d4_core && w == 2 && u != 1) continue;
            if (D2.out[u] & (1u << w)) {
                D2.out[u] &= ~(1u << w);
                D2.in[w] &= ~(1u << u);
            } else {
                if (oriented && (D2.out[w] & (1u << u))) {
                    D2.out[w] &= ~(1u << u);
                    D2.in[u] &= ~(1u << w);
                }
                D2.out[u] |= (1u << w);
                D2.in[w] |= (1u << u);
            }
            if (!is_source_free(D2)) continue;
            int bv2 = 2;
            auto nxt = score_targeted(D2, 2, bv2);
            total_eval++;
            if (nxt.first < 0.5 - 1e-6) {
                print_graph(D2, bv2, nxt.first, "SA");
                return 0;
            }
            double cur_obj = cur.first + 0.1 * cur.second;
            double nxt_obj = nxt.first + 0.1 * nxt.second;
            double temp = 0.02 * (1.0 - step / 80.0) + 0.002;
            if (nxt_obj <= cur_obj + 1e-9 || (exp((cur_obj - nxt_obj) / temp) > (rng() % 10000) / 10000.0)) {
                D = D2; cur = nxt; bv = bv2;
            }
        }
    }
    cout << "Done targeted. total_eval=" << total_eval << " global_min=" << fixed << setprecision(6) << global_min << "\n";
    return 0;
}
