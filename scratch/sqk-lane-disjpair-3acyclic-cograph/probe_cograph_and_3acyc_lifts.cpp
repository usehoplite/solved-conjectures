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

// Compute unique out-kernel of an acyclic induced subdigraph
uint32_t acyclic_ok(const Digraph& D, uint32_t mask) {
    uint32_t K = 0, rem = mask;
    while (rem) {
        int src = -1;
        for (int v = 0; v < D.n; v++) {
            if (((rem >> v) & 1u) && (D.in[v] & rem) == 0) { src = v; break; }
        }
        K |= (1u << src);
        rem &= ~((1u << src) | D.out[src]);
    }
    return K;
}

// Generate random 3-acyclic SC digraph
Digraph gen_3acyc_sc(int n, bool digons, mt19937& rng, uint32_t parts[3]) {
    while (true) {
        parts[0] = parts[1] = parts[2] = 0;
        for (int i = 0; i < n; i++) parts[i % 3] |= (1u << i);
        // Shuffle vertex assignment
        vector<int> cls(n);
        for (int i = 0; i < n; i++) cls[i] = i % 3;
        shuffle(cls.begin(), cls.end(), rng);
        parts[0] = parts[1] = parts[2] = 0;
        for (int i = 0; i < n; i++) parts[cls[i]] |= (1u << i);

        Digraph D(n);
        double p_in = 0.2 + 0.5 * (double)(rng() % 100) / 100.0;
        double p_cross = 0.15 + 0.45 * (double)(rng() % 100) / 100.0;
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                if (cls[u] == cls[v]) {
                    // Acyclic inside class: only u -> v (respecting vertex order)
                    if ((double)(rng() % 1000) / 1000.0 < p_in) D.add_arc(u, v);
                } else {
                    if ((double)(rng() % 1000) / 1000.0 < p_cross) {
                        int r = rng() % (digons ? 3 : 2);
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                        else { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                }
            }
        }
        if (D.is_sc()) return D;
    }
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(4242);

    // 1. Test 3-part Kernel-Plus-2-OKP Lift family on SC 3-acyclic digraphs!
    cout << "=== TEST 1: 3-Part Kernel-Plus-2-OKP Lift Family on SC 3-Acyclic (n=5..10) ===\n";
    int total = 0, pass_lift = 0, fail_lift = 0;
    double min_lift = 1.0;
    for (int trial = 0; trial < 1500; trial++) {
        int n = 5 + (trial % 6);
        uint32_t parts[3];
        Digraph D = gen_3acyc_sc(n, trial % 3 == 0, rng, parts);
        total++;

        vector<uint32_t> lift_qks;
        for (int i = 0; i < 3; i++) {
            uint32_t Ki = acyclic_ok(D, parts[i]);
            uint32_t covK = D.closed_out(Ki);
            uint32_t Ri_mask = ((1u << n) - 1u) & ~covK;
            if (Ri_mask == 0) {
                lift_qks.push_back(Ki);
            } else {
                vector<int> mp;
                Digraph Ri = D.induced(Ri_mask, mp);
                auto qR = get_qks(Ri);
                for (uint32_t ql : qR) {
                    uint32_t Qp = 0;
                    for (size_t j = 0; j < mp.size(); j++) if ((ql >> j) & 1u) Qp |= (1u << mp[j]);
                    uint32_t Q = Qp | (Ki & ~D.closed_out(Qp));
                    lift_qks.push_back(Q);
                }
            }
        }
        sort(lift_qks.begin(), lift_qks.end());
        lift_qks.erase(unique(lift_qks.begin(), lift_qks.end()), lift_qks.end());

        double val = compute_beta_strong_subset(D, lift_qks);
        if (val >= 0.5 - 1e-7) pass_lift++;
        else {
            fail_lift++;
            if (val < min_lift) {
                min_lift = val;
                cout << "  LIFT FAIL: n=" << n << " val=" << val << " |lift_qks|=" << lift_qks.size() << "\n";
            }
        }
        if (val < min_lift) min_lift = val;
    }
    cout << "3-Part Kernel-Plus-2-OKP Lift: pass=" << pass_lift << "/" << total
         << " fail=" << fail_lift << " min_val=" << min_lift << "\n";

    // 2. Also test: does a SINGLE part's Kernel-Plus-2-OKP Lift + {K_i} fail, or what if we also allow
    //    shifted K_i = OK(A_i - N+[K_j])? Wait: let's see if 3-Part Lift already fails or passes 100%!

    // 3. Test Disjoint-Pair StrongSim on P7^{<->} bowtie {x} (n=15) — can an arbitrary SC complete join fail DP?
    cout << "\n=== TEST 2: P7^{<->} bowtie {x} (n=15) — arbitrary SC complete join ===\n";
    {
        Digraph D(15);
        int qr[3] = {1, 2, 4};
        for (int u = 0; u < 7; u++) for (int d : qr) D.add_arc(u, (u + d) % 7);
        for (int i = 0; i < 7; i++) { D.add_arc(i, 7 + i); D.add_arc(7 + i, i); }
        // Connect x=14 to all of 0..13: suppose 14 -> 0..6 and 7..13 -> 14 (SC complete join!)
        for (int i = 0; i < 7; i++) { D.add_arc(14, i); D.add_arc(7 + i, 14); }
        auto qks = get_qks(D);
        int pairs = 0;
        for (size_t i = 0; i < qks.size(); i++)
            for (size_t j = i + 1; j < qks.size(); j++)
                if ((qks[i] & qks[j]) == 0) pairs++;
        cout << "P7^{<->} bowtie {x} (x->P7, Z->x): SC=" << D.is_sc() << " QKs=" << qks.size() << " disj_pairs=" << pairs << "\n";

        // Now flip: P7 -> x and x -> Z? Then {x} is NOT a QK? Wait: x -> Z -> P7! So {x} IS a QK!!
        // What if ONLY 0 -> x, and x -> {1..6, 7..13}? Then x 1-doms {1..6, 7..13} and 2-doms 0! So {x} IS a QK!
        // What if ALL of P7^{<->} -> x EXCEPT x -> 0 (wait: x -> 0, and 1..6, 7..13 -> x)?
        Digraph D2(15);
        for (int u = 0; u < 7; u++) for (int d : qr) D2.add_arc(u, (u + d) % 7);
        for (int i = 0; i < 7; i++) { D2.add_arc(i, 7 + i); D2.add_arc(7 + i, i); }
        D2.add_arc(14, 0);
        for (int i = 1; i < 14; i++) D2.add_arc(i, 14);
        auto qks2 = get_qks(D2);
        int pairs2 = 0;
        for (size_t i = 0; i < qks2.size(); i++)
            for (size_t j = i + 1; j < qks2.size(); j++)
                if ((qks2[i] & qks2[j]) == 0) pairs2++;
        cout << "P7^{<->} bowtie {x} (x->0, rest->x): SC=" << D2.is_sc() << " QKs=" << qks2.size() << " disj_pairs=" << pairs2 << "\n";
    }
    return 0;
}
