#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        return vis == ((1u << n) - 1u);
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[u]; }
        return res;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t tmp = Q, n1 = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1, d1 = n1 & ~Q;
        while (d1) { int u = __builtin_ctz(d1); d1 &= d1 - 1; n2 |= out[u]; }
        return n2 == ((1u << n) - 1u);
    }
};

void enum_qks_rec(const Digraph& D, int idx, uint32_t Q, uint32_t forbidden, vector<uint32_t>& qks) {
    if (idx == D.n) {
        if (Q != 0 && D.is_qk(Q)) qks.push_back(Q);
        return;
    }
    enum_qks_rec(D, idx + 1, Q, forbidden, qks);
    if (!((forbidden >> idx) & 1u)) {
        uint32_t nf = forbidden | D.out[idx] | D.in[idx] | (1u << idx);
        enum_qks_rec(D, idx + 1, Q | (1u << idx), nf, qks);
    }
}

vector<uint32_t> get_qks(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    return qks;
}

struct LPResult {
    double val;
    vector<double> w;
};

LPResult solve_maxmin_lp(int n, const vector<vector<double>>& cols) {
    int m = (int)cols.size();
    if (m == 0) return {0.0, vector<double>(n, 1.0 / n)};
    for (int i = 0; i < n; i++) {
        bool ok = false;
        for (int j = 0; j < m; j++) if (cols[j][i] > 1e-12) { ok = true; break; }
        if (!ok) {
            vector<double> w(n, 0.0); w[i] = 1.0;
            return {0.0, w};
        }
    }
    vector<int> active;
    vector<uint8_t> in_active(m, 0);
    for (int i = 0; i < n; i++) {
        int best = 0;
        for (int j = 1; j < m; j++) if (cols[j][i] > cols[best][i]) best = j;
        if (!in_active[best]) { in_active[best] = 1; active.push_back(best); }
    }
    vector<double> y(n, 0.0);
    for (int iter = 0; iter < 200; iter++) {
        int r = (int)active.size();
        vector<vector<double>> T(r + 1, vector<double>(n + 1, 0.0));
        vector<int> basis(r), nonbasis(n);
        for (int i = 0; i < r; i++) {
            basis[i] = n + i;
            for (int j = 0; j < n; j++) T[i][j] = cols[active[i]][j];
            T[i][n] = 1.0;
        }
        for (int j = 0; j < n; j++) { nonbasis[j] = j; T[r][j] = 1.0; }
        for (int piv = 0; piv < 2000; piv++) {
            int enter = -1; double best_c = 1e-11;
            for (int j = 0; j < n; j++) if (T[r][j] > best_c) { best_c = T[r][j]; enter = j; }
            if (enter == -1) break;
            int leave = -1; double min_ratio = 1e100;
            for (int i = 0; i < r; i++) {
                if (T[i][enter] > 1e-11) {
                    double ratio = T[i][n] / T[i][enter];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[i] < basis[leave]))) {
                        min_ratio = ratio; leave = i;
                    }
                }
            }
            if (leave == -1) break;
            double inv = 1.0 / T[leave][enter];
            for (int j = 0; j <= n; j++) if (j != enter) T[leave][j] *= inv;
            T[leave][enter] = inv;
            for (int i = 0; i <= r; i++) {
                if (i == leave) continue;
                double factor = T[i][enter];
                if (fabs(factor) < 1e-15) continue;
                for (int j = 0; j <= n; j++) if (j != enter) T[i][j] -= factor * T[leave][j];
                T[i][enter] = -factor * inv;
            }
            swap(basis[leave], nonbasis[enter]);
        }
        fill(y.begin(), y.end(), 0.0);
        for (int i = 0; i < r; i++) if (basis[i] < n) y[basis[i]] = max(0.0, T[i][n]);
        int worst_j = -1; double worst_val = 1.0 + 1e-9;
        for (int j = 0; j < m; j++) {
            if (in_active[j]) continue;
            double dot = 0.0;
            for (int i = 0; i < n; i++) dot += cols[j][i] * y[i];
            if (dot > worst_val) { worst_val = dot; worst_j = j; }
        }
        if (worst_j == -1) break;
        in_active[worst_j] = 1; active.push_back(worst_j);
    }
    double sum_y = 0.0;
    for (double v : y) sum_y += v;
    vector<double> w(n, 0.0);
    if (sum_y > 1e-12) for (int i = 0; i < n; i++) w[i] = y[i] / sum_y;
    return {(sum_y > 1e-12) ? (1.0 / sum_y) : 0.0, w};
}

LPResult compute_beta_dp(const Digraph& D, int* num_qks_out = nullptr, int* num_pairs_out = nullptr) {
    auto qks = get_qks(D);
    int k = (int)qks.size();
    if (num_qks_out) *num_qks_out = k;
    vector<uint32_t> cov(k);
    for (int i = 0; i < k; i++) cov[i] = D.closed_out(qks[i]);
    vector<uint64_t> keys;
    keys.reserve(k * k / 2);
    int pairs = 0;
    for (int i = 0; i < k; i++) {
        for (int j = i + 1; j < k; j++) {
            if ((qks[i] & qks[j]) == 0) {
                pairs++;
                keys.push_back(((uint64_t)(cov[i] & cov[j]) << 32) | (cov[i] | cov[j]));
            }
        }
    }
    if (num_pairs_out) *num_pairs_out = pairs;
    if (pairs == 0) return {0.0, vector<double>(D.n, 1.0 / D.n)};
    sort(keys.begin(), keys.end());
    keys.erase(unique(keys.begin(), keys.end()), keys.end());
    vector<vector<double>> cols;
    cols.reserve(keys.size());
    for (uint64_t key : keys) {
        uint32_t both = (uint32_t)(key >> 32), any = (uint32_t)(key & 0xffffffffu);
        vector<double> col(D.n);
        for (int v = 0; v < D.n; v++) col[v] = 0.5 * (((any >> v) & 1u) + ((both >> v) & 1u));
        cols.push_back(move(col));
    }
    return solve_maxmin_lp(D.n, cols);
}

void print_digraph(const Digraph& D) {
    cout << "  n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
    cout << "\n";
}

Digraph make_P7() {
    Digraph D(7);
    int qr[3] = {1, 2, 4};
    for (int u = 0; u < 7; u++) for (int d : qr) D.add_arc(u, (u + d) % 7);
    return D;
}

int main() {
    cout << fixed << setprecision(6);
    cout << "=== TEST 1: P_7 and P_7^+ with back-arcs (SC) ===\n";
    {
        Digraph P7 = make_P7();
        int nq, np;
        auto res = compute_beta_dp(P7, &nq, &np);
        cout << "P_7: QKs=" << nq << " disj_pairs=" << np << " beta_DP=" << res.val << "\n";
        for (int shift = 0; shift < 7; shift++) {
            Digraph D(14);
            for (int u = 0; u < 7; u++)
                for (int v = 0; v < 7; v++)
                    if (P7.has_arc(u, v)) D.add_arc(u, v);
            for (int i = 0; i < 7; i++) {
                D.add_arc(i, 7 + i);
                D.add_arc(7 + i, (i + shift) % 7);
            }
            auto r = compute_beta_dp(D, &nq, &np);
            cout << "P7+ back(shift=" << shift << "): SC=" << D.is_sc()
                 << " QKs=" << nq << " disj_pairs=" << np << " beta_DP=" << r.val << "\n";
        }
        {
            Digraph D(14);
            for (int u = 0; u < 7; u++)
                for (int v = 0; v < 7; v++)
                    if (P7.has_arc(u, v)) D.add_arc(u, v);
            for (int i = 0; i < 7; i++) { D.add_arc(i, 7 + i); D.add_arc(7 + i, 0); }
            auto r = compute_beta_dp(D, &nq, &np);
            cout << "P7+ back(all->0): SC=" << D.is_sc()
                 << " QKs=" << nq << " disj_pairs=" << np << " beta_DP=" << r.val << "\n";
        }
        {
            Digraph D(14);
            for (int u = 0; u < 7; u++)
                for (int v = 0; v < 7; v++)
                    if (P7.has_arc(u, v)) D.add_arc(u, v);
            for (int i = 0; i < 7; i++) { D.add_arc(i, 7 + i); D.add_arc(7 + i, 7 + (i + 1) % 7); }
            D.add_arc(7, 0);
            auto r = compute_beta_dp(D, &nq, &np);
            cout << "P7+ back(cycle+1arc): SC=" << D.is_sc()
                 << " QKs=" << nq << " disj_pairs=" << np << " beta_DP=" << r.val << "\n";
        }
        mt19937 rng(42);
        double min_p7b = 1.0;
        for (int t = 0; t < 200; t++) {
            Digraph D(14);
            for (int u = 0; u < 7; u++)
                for (int v = 0; v < 7; v++)
                    if (P7.has_arc(u, v)) D.add_arc(u, v);
            for (int i = 0; i < 7; i++) {
                D.add_arc(i, 7 + i);
                int dst = rng() % 7;
                if (dst == i && (t % 2 == 0)) dst = (i + 1) % 7;
                D.add_arc(7 + i, dst);
            }
            if (!D.is_sc()) continue;
            auto r = compute_beta_dp(D, &nq, &np);
            if (r.val < min_p7b) {
                min_p7b = r.val;
                cout << "  new min P7+ random-back t=" << t << ": QKs=" << nq << " pairs=" << np << " beta_DP=" << r.val << "\n";
                if (r.val < 0.5 - 1e-6) {
                    print_digraph(D);
                    cout << "  w*: ";
                    for (double x : r.w) cout << x << " ";
                    cout << "\n";
                }
            }
        }
    }

    cout << "\n=== TEST 2: Aggressive SA for Disjoint-Pair StrongSim on SC digraphs (n=4..11) ===\n";
    mt19937 rng(123456);
    int total_eval = 0, total_ce = 0;
    for (int mode = 0; mode < 2; mode++) {
        cout << (mode == 0 ? "--- Oriented SC ---\n" : "--- Digons-allowed SC ---\n");
        for (int n = 4; n <= 11; n++) {
            double global_min = 1.0;
            Digraph best_D(n);
            LPResult best_res;
            int evals_n = 0;
            int restarts = (n <= 8 ? 60 : (n <= 10 ? 35 : 15));
            int steps = (n <= 8 ? 250 : (n <= 10 ? 150 : 80));

            for (int r = 0; r < restarts; r++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
                double p = 0.1 + 0.5 * (double)(r % 5) / 4.0;
                for (int u = 0; u < n; u++) {
                    for (int v = u + 1; v < n; v++) {
                        if ((double)(rng() % 1000) / 1000.0 < p) {
                            int dir = rng() % (mode == 0 ? 2 : 3);
                            if (dir == 0 && !D.has_arc(v, u)) D.add_arc(u, v);
                            else if (dir == 1 && !D.has_arc(u, v)) D.add_arc(v, u);
                            else if (dir == 2) { D.add_arc(u, v); D.add_arc(v, u); }
                        }
                    }
                }
                auto cur = compute_beta_dp(D);
                evals_n++; total_eval++;
                if (cur.val < global_min) { global_min = cur.val; best_D = D; best_res = cur; }

                for (int s = 0; s < steps; s++) {
                    double temp = 0.08 * pow(0.01, (double)s / steps);
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (mode == 0) {
                        int op = rng() % 3;
                        if (op == 0) {
                            if (cand.has_arc(u, v)) { cand.del_arc(u, v); if (rng() % 2) cand.add_arc(v, u); }
                            else if (cand.has_arc(v, u)) { cand.del_arc(v, u); if (rng() % 2) cand.add_arc(u, v); }
                            else cand.add_arc(u, v);
                        } else if (op == 1) {
                            if (cand.has_arc(u, v)) { cand.del_arc(u, v); cand.add_arc(v, u); }
                            else if (cand.has_arc(v, u)) { cand.del_arc(v, u); cand.add_arc(u, v); }
                            else cand.add_arc(u, v);
                        } else {
                            if (cand.has_arc(u, v)) cand.del_arc(u, v);
                            else if (cand.has_arc(v, u)) cand.del_arc(v, u);
                            else continue;
                        }
                    } else {
                        if (cand.has_arc(u, v)) cand.del_arc(u, v);
                        else cand.add_arc(u, v);
                    }
                    if (!cand.is_sc()) continue;
                    auto cr = compute_beta_dp(cand);
                    evals_n++; total_eval++;
                    if (cr.val < global_min - 1e-9) { global_min = cr.val; best_D = cand; best_res = cr; }
                    double diff = cr.val - cur.val;
                    if (diff <= 0 || ((double)(rng() % 100000) / 100000.0 < exp(-diff / temp))) {
                        D = cand; cur = cr;
                    }
                    if (global_min < 0.5 - 1e-6) break;
                }
                if (global_min < 0.5 - 1e-6) break;
            }
            cout << "  n=" << n << " evals=" << evals_n << " min_beta_DP=" << global_min;
            if (global_min < 0.5 - 1e-6) {
                total_ce++;
                cout << "  <<< COUNTEREXAMPLE FOUND! >>>\n";
                print_digraph(best_D);
                int nq, np;
                compute_beta_dp(best_D, &nq, &np);
                cout << "  QKs=" << nq << " disj_pairs=" << np << " w*: ";
                for (double x : best_res.w) cout << x << " ";
                cout << "\n";
            } else {
                cout << "\n";
            }
        }
    }
    cout << "Total SA evals=" << total_eval << " Total CEs=" << total_ce << "\n";
    return 0;
}
