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

double solve_maxmin_lp(int rows, const vector<vector<double>>& cols) {
    int m = (int)cols.size();
    if (m == 0) return 0.0;
    for (int i = 0; i < rows; i++) {
        bool ok = false;
        for (int j = 0; j < m; j++) if (cols[j][i] > 1e-12) { ok = true; break; }
        if (!ok) return 0.0;
    }
    vector<int> active;
    vector<uint8_t> in_active(m, 0);
    for (int i = 0; i < rows; i++) {
        int best = 0;
        for (int j = 1; j < m; j++) if (cols[j][i] > cols[best][i]) best = j;
        if (!in_active[best]) { in_active[best] = 1; active.push_back(best); }
    }
    vector<double> y(rows, 0.0);
    for (int iter = 0; iter < 300; iter++) {
        int r = (int)active.size();
        vector<vector<double>> T(r + 1, vector<double>(rows + 1, 0.0));
        vector<int> basis(r), nonbasis(rows);
        for (int i = 0; i < r; i++) {
            basis[i] = rows + i;
            for (int j = 0; j < rows; j++) T[i][j] = cols[active[i]][j];
            T[i][rows] = 1.0;
        }
        for (int j = 0; j < rows; j++) { nonbasis[j] = j; T[r][j] = 1.0; }
        for (int piv = 0; piv < 3000; piv++) {
            int enter = -1; double best_c = 1e-11;
            for (int j = 0; j < rows; j++) if (T[r][j] > best_c) { best_c = T[r][j]; enter = j; }
            if (enter == -1) break;
            int leave = -1; double min_ratio = 1e100;
            for (int i = 0; i < r; i++) {
                if (T[i][enter] > 1e-11) {
                    double ratio = T[i][rows] / T[i][enter];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[i] < basis[leave]))) {
                        min_ratio = ratio; leave = i;
                    }
                }
            }
            if (leave == -1) break;
            double inv = 1.0 / T[leave][enter];
            for (int j = 0; j <= rows; j++) if (j != enter) T[leave][j] *= inv;
            T[leave][enter] = inv;
            for (int i = 0; i <= r; i++) {
                if (i == leave) continue;
                double factor = T[i][enter];
                if (fabs(factor) < 1e-15) continue;
                for (int j = 0; j <= rows; j++) if (j != enter) T[i][j] -= factor * T[leave][j];
                T[i][enter] = -factor * inv;
            }
            swap(basis[leave], nonbasis[enter]);
        }
        fill(y.begin(), y.end(), 0.0);
        for (int i = 0; i < r; i++) if (basis[i] < rows) y[basis[i]] = max(0.0, T[i][rows]);
        int worst_j = -1; double worst_val = 1.0 + 1e-9;
        for (int j = 0; j < m; j++) {
            if (in_active[j]) continue;
            double dot = 0.0;
            for (int i = 0; i < rows; i++) dot += cols[j][i] * y[i];
            if (dot > worst_val) { worst_val = dot; worst_j = j; }
        }
        if (worst_j == -1) break;
        in_active[worst_j] = 1; active.push_back(worst_j);
    }
    double sum_y = 0.0;
    for (double v : y) sum_y += v;
    return (sum_y > 1e-12) ? (1.0 / sum_y) : 0.0;
}

double compute_beta_strong_subset(const Digraph& D, const vector<uint32_t>& qks) {
    vector<vector<double>> cols;
    cols.reserve(qks.size());
    for (uint32_t Q : qks) {
        uint32_t c = D.closed_out(Q);
        vector<double> col(2 * D.n);
        for (int v = 0; v < D.n; v++) {
            col[v] = (c >> v) & 1u;
            col[D.n + v] = 1.0 - ((Q >> v) & 1u);
        }
        cols.push_back(move(col));
    }
    return solve_maxmin_lp(2 * D.n, cols);
}

// Find canonical co-components (connected components of complement graph)
vector<uint32_t> co_components(const Digraph& D) {
    vector<uint32_t> comps;
    uint32_t vis = 0;
    uint32_t all = (1u << D.n) - 1u;
    for (int i = 0; i < D.n; i++) {
        if ((vis >> i) & 1u) continue;
        uint32_t comp = 0, q = (1u << i);
        vis |= q;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            comp |= (1u << u);
            uint32_t non_adj = all & ~(D.out[u] | D.in[u] | (1u << u));
            uint32_t nxt = non_adj & ~vis;
            vis |= nxt; q |= nxt;
        }
        comps.push_back(comp);
    }
    return comps;
}

void gen_cograph_rec(int l, int r, bool want_join, vector<vector<int>>& adj, mt19937& rng) {
    int len = r - l;
    if (len <= 1) return;
    int mid = l + 1 + (rng() % (len - 1));
    if (want_join) {
        for (int u = l; u < mid; u++)
            for (int v = mid; v < r; v++)
                adj[u][v] = adj[v][u] = 1;
    }
    gen_cograph_rec(l, mid, !want_join, adj, rng);
    gen_cograph_rec(mid, r, !want_join, adj, rng);
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(8888);

    int total_sc = 0, pass_canon = 0, fail_canon = 0;
    double min_canon = 1.0;

    for (int trial = 0; trial < 4000; trial++) {
        int n = 4 + (trial % 7); // 4..10
        vector<vector<int>> adj(n, vector<int>(n, 0));
        gen_cograph_rec(0, n, true, adj, rng);

        Digraph D(n);
        bool digons = (trial % 3 == 0);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (adj[u][v]) {
                    int r = rng() % (digons ? 5 : 2);
                    if (r == 0 || r == 3) D.add_arc(u, v);
                    else if (r == 1 || r == 4) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
        if (!D.is_sc()) continue;
        total_sc++;

        auto comps = co_components(D);
        uint32_t all = (1u << n) - 1u;
        vector<uint32_t> L;
        for (uint32_t hi : comps) {
            uint32_t rest = all ^ hi;
            vector<int> mp;
            Digraph Hi = D.induced(hi, mp);
            auto qi = get_qks(Hi);
            for (uint32_t ql : qi) {
                uint32_t Qi = 0;
                for (size_t j = 0; j < mp.size(); j++) if ((ql >> j) & 1u) Qi |= (1u << mp[j]);
                uint32_t Si = D.closed_out(Qi) & hi;
                uint32_t U = rest & ~D.closed_out(Si);
                if (U == 0) {
                    L.push_back(Qi);
                } else {
                    vector<int> mpU;
                    Digraph DU = D.induced(U, mpU);
                    auto qU = get_qks(DU);
                    for (uint32_t qul : qU) {
                        uint32_t Qr = 0;
                        for (size_t j = 0; j < mpU.size(); j++) if ((qul >> j) & 1u) Qr |= (1u << mpU[j]);
                        L.push_back(Qr);
                    }
                }
            }
        }
        sort(L.begin(), L.end());
        L.erase(unique(L.begin(), L.end()), L.end());

        double val = compute_beta_strong_subset(D, L);
        if (val >= 0.5 - 1e-7) pass_canon++;
        else {
            fail_canon++;
            if (fail_canon <= 3) {
                cout << "CANON LIFT FAIL! n=" << n << " k=" << comps.size() << " val=" << val << " |L|=" << L.size() << "\n";
            }
        }
        if (val < min_canon) min_canon = val;
    }
    cout << "Canonical Co-Component Lift L_canon on SC cographs: pass=" << pass_canon << "/" << total_sc
         << " fail=" << fail_canon << " min_val=" << min_canon << "\n";
    return 0;
}
