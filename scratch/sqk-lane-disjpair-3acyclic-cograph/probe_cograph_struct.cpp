#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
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
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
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
    Digraph induced(uint32_t mask, vector<int>& mapping) const {
        mapping.clear();
        for (int i = 0; i < n; i++) if ((mask >> i) & 1u) mapping.push_back(i);
        int k = (int)mapping.size();
        Digraph H(k);
        for (int i = 0; i < k; i++)
            for (int j = 0; j < k; j++)
                if (has_arc(mapping[i], mapping[j])) H.add_arc(i, j);
        return H;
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

double solve_maxmin_lp(int n, const vector<vector<double>>& cols) {
    int m = (int)cols.size();
    if (m == 0) return 0.0;
    for (int i = 0; i < n; i++) {
        bool ok = false;
        for (int j = 0; j < m; j++) if (cols[j][i] > 1e-12) { ok = true; break; }
        if (!ok) return 0.0;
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
    return (sum_y > 1e-12) ? (1.0 / sum_y) : 0.0;
}

// Test ARBITRARY complete joins C = V1 bowtie V2 (not even cographs!)
int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(2026);

    int total_sc = 0;
    int both_have = 0, cross_pass = 0;
    int one_empty = 0, one_empty_nonindep = 0;
    int full_dp_pass = 0;
    int u2_lemma_verified = 0, u2_lemma_failed = 0;

    // Also test: if Q2_C is empty (all QKs of C lie in V1), what is the structure of D1 = C[V1]?
    // Specifically: does D1 ALWAYS have an out-kernel or is D1 source-free, or can D1 have sources?
    int one_empty_d1_sf = 0, one_empty_d1_has_src = 0;
    int one_empty_d1_src_is_ok = 0;

    for (int trial = 0; trial < 8000; trial++) {
        int n = 5 + (trial % 6); // 5..10
        int n1 = 2 + (rng() % (n - 3));
        Digraph D(n);
        bool digons = (trial % 3 == 0);
        // Complete join between [0, n1) and [n1, n)
        for (int u = 0; u < n1; u++) {
            for (int v = n1; v < n; v++) {
                int r = rng() % (digons ? 5 : 2);
                if (r == 0 || r == 3) D.add_arc(u, v);
                else if (r == 1 || r == 4) D.add_arc(v, u);
                else { D.add_arc(u, v); D.add_arc(v, u); }
            }
        }
        // Arbitrary sparse/medium edges inside V1 and V2
        double p1 = (double)(rng() % 80) / 100.0;
        double p2 = (double)(rng() % 80) / 100.0;
        for (int u = 0; u < n1; u++)
            for (int v = u + 1; v < n1; v++)
                if ((double)(rng() % 100) / 100.0 < p1) {
                    int r = rng() % (digons ? 3 : 2);
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
        for (int u = n1; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if ((double)(rng() % 100) / 100.0 < p2) {
                    int r = rng() % (digons ? 3 : 2);
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }

        if (!D.is_sc()) continue;
        total_sc++;

        uint32_t m1 = (1u << n1) - 1u;
        uint32_t m2 = ((1u << n) - 1u) ^ m1;
        auto qks = get_qks(D);
        vector<uint32_t> q1, q2;
        for (uint32_t Q : qks) {
            if ((Q & m2) == 0) q1.push_back(Q);
            else if ((Q & m1) == 0) q2.push_back(Q);
        }

        // Verify our U2(Q1) lemma on every QK of D1!
        vector<int> map1;
        Digraph D1 = D.induced(m1, map1);
        auto qks_d1 = get_qks(D1);
        for (uint32_t q1_loc : qks_d1) {
            uint32_t Q1 = 0;
            for (int i = 0; i < n1; i++) if ((q1_loc >> i) & 1u) Q1 |= (1u << map1[i]);
            uint32_t S1 = D.closed_out(Q1) & m1;
            uint32_t B2 = D.closed_out(S1) & m2;
            uint32_t U2 = m2 & ~B2;
            if (U2 == 0) {
                if (D.is_qk(Q1)) u2_lemma_verified++;
                else u2_lemma_failed++;
            } else {
                vector<int> mapU;
                Digraph DU = D.induced(U2, mapU);
                auto qU = get_qks(DU);
                for (uint32_t ql : qU) {
                    uint32_t Q2 = 0;
                    for (size_t i = 0; i < mapU.size(); i++) if ((ql >> i) & 1u) Q2 |= (1u << mapU[i]);
                    if (D.is_qk(Q2) && ((D.closed_out(Q2) & S1) == S1)) u2_lemma_verified++;
                    else u2_lemma_failed++;
                }
            }
        }

        if (!q1.empty() && !q2.empty()) {
            both_have++;
            vector<vector<double>> cols;
            for (uint32_t a : q1) {
                uint32_t ca = D.closed_out(a);
                for (uint32_t b : q2) {
                    uint32_t cb = D.closed_out(b);
                    vector<double> col(n);
                    for (int v = 0; v < n; v++) col[v] = 0.5 * (((ca >> v) & 1u) + ((cb >> v) & 1u));
                    cols.push_back(move(col));
                }
            }
            if (solve_maxmin_lp(n, cols) >= 0.5 - 1e-7) cross_pass++;
            else {
                cout << "CROSS-PAIR FAIL on arbitrary complete join! n=" << n << " n1=" << n1
                     << " val=" << solve_maxmin_lp(n, cols) << "\n";
            }
        } else {
            one_empty++;
            // Normalize so q2 is empty
            uint32_t full_side = q2.empty() ? m1 : m2;
            vector<int> mp;
            Digraph Ds = D.induced(full_side, mp);
            bool indep = true;
            for (int i = 0; i < Ds.n; i++) if (Ds.out[i]) indep = false;
            if (!indep) {
                one_empty_nonindep++;
                bool sf = true;
                uint32_t srcs = 0;
                for (int i = 0; i < Ds.n; i++) if (Ds.in[i] == 0) { sf = false; srcs |= (1u << i); }
                if (sf) one_empty_d1_sf++;
                else {
                    one_empty_d1_has_src++;
                    if (Ds.closed_out(srcs) == ((1u << Ds.n) - 1u)) one_empty_d1_src_is_ok++;
                }
            }
        }

        // Full DP check
        vector<uint64_t> keys;
        vector<uint32_t> cov(qks.size());
        for (size_t i = 0; i < qks.size(); i++) cov[i] = D.closed_out(qks[i]);
        for (size_t i = 0; i < qks.size(); i++)
            for (size_t j = i + 1; j < qks.size(); j++)
                if ((qks[i] & qks[j]) == 0)
                    keys.push_back(((uint64_t)(cov[i] & cov[j]) << 32) | (cov[i] | cov[j]));
        sort(keys.begin(), keys.end());
        keys.erase(unique(keys.begin(), keys.end()), keys.end());
        vector<vector<double>> fcols;
        for (uint64_t key : keys) {
            uint32_t both = (uint32_t)(key >> 32), any = (uint32_t)(key & 0xffffffffu);
            vector<double> col(n);
            for (int v = 0; v < n; v++) col[v] = 0.5 * (((any >> v) & 1u) + ((both >> v) & 1u));
            fcols.push_back(move(col));
        }
        if (solve_maxmin_lp(n, fcols) >= 0.5 - 1e-7) full_dp_pass++;
        else {
            cout << "FULL DP FAIL on arbitrary complete join! n=" << n << " n1=" << n1
                 << " val=" << solve_maxmin_lp(n, fcols) << "\n";
        }
    }

    cout << "=== Arbitrary SC Complete Joins C = V1 bowtie V2 (n=5..10) ===\n";
    cout << "total_sc=" << total_sc << "\n";
    cout << "U2-Lemma verified=" << u2_lemma_verified << " failed=" << u2_lemma_failed << "\n";
    cout << "both_have=" << both_have << " cross_pass=" << cross_pass << "/" << both_have << "\n";
    cout << "one_empty=" << one_empty << " (non-indep=" << one_empty_nonindep
         << ": Ds_sf=" << one_empty_d1_sf << ", Ds_has_src=" << one_empty_d1_has_src
         << ", src_is_OK=" << one_empty_d1_src_is_ok << ")\n";
    cout << "full_dp_pass=" << full_dp_pass << "/" << total_sc << "\n";
    return 0;
}
