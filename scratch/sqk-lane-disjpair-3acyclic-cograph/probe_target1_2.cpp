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
    uint32_t out[24];
    uint32_t in[24];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 24; i++) out[i] = in[i] = 0;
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
    int max_in_deg() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, __builtin_popcount(in[i]));
        return m;
    }
    int max_out_deg() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, __builtin_popcount(out[i]));
        return m;
    }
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

double compute_beta_dp(const Digraph& D, int* nq_out = nullptr, int* np_out = nullptr) {
    auto qks = get_qks(D);
    int k = (int)qks.size();
    if (nq_out) *nq_out = k;
    vector<uint32_t> cov(k);
    for (int i = 0; i < k; i++) cov[i] = D.closed_out(qks[i]);
    vector<uint64_t> keys;
    int pairs = 0;
    for (int i = 0; i < k; i++) {
        for (int j = i + 1; j < k; j++) {
            if ((qks[i] & qks[j]) == 0) {
                pairs++;
                keys.push_back(((uint64_t)(cov[i] & cov[j]) << 32) | (cov[i] | cov[j]));
            }
        }
    }
    if (np_out) *np_out = pairs;
    if (pairs == 0) return 0.0;
    sort(keys.begin(), keys.end());
    keys.erase(unique(keys.begin(), keys.end()), keys.end());
    vector<vector<double>> cols;
    for (uint64_t key : keys) {
        uint32_t both = (uint32_t)(key >> 32), any = (uint32_t)(key & 0xffffffffu);
        vector<double> col(D.n);
        for (int v = 0; v < D.n; v++) col[v] = 0.5 * (((any >> v) & 1u) + ((both >> v) & 1u));
        cols.push_back(move(col));
    }
    return solve_maxmin_lp(D.n, cols);
}

Digraph make_P7() {
    Digraph D(7);
    int qr[3] = {1, 2, 4};
    for (int u = 0; u < 7; u++) for (int d : qr) D.add_arc(u, (u + d) % 7);
    return D;
}

int main() {
    cout << fixed << setprecision(6);
    Digraph P7 = make_P7();

    // 1. Test oriented P_7 + gadget (trying to break oriented SC Disjoint-Pair StrongSim!)
    cout << "=== TEST 1: Oriented P_7-based SC digraphs ===\n";
    {
        // Gadget A: P_7 + 7 C_3s: i -> z_i -> y_i -> i (n=21, oriented SC)
        // Wait: 21 vertices, let's check QK count first
        // Better: P_7 + 1 extra vertex x with some arcs, or P_7 + 7 leaves z_i + 1 collector vertex x:
        // i -> z_i, z_i -> x, x -> P_7 (n=15, ORIENTED SC!!)
        // WAIT A SECOND! If i -> z_i -> x and x -> 0..6, then z_i has ONLY i as in-neighbor!
        // Let's test n=15: i -> z_i -> x, and x -> some subset S of P_7!
        for (int mask = 1; mask < 128; mask++) {
            // Test representative sizes: 1, 2, 3, 7
            int pc = __builtin_popcount(mask);
            if (mask != 1 && mask != 3 && mask != 7 && mask != 127) continue;
            Digraph D(15);
            for (int u = 0; u < 7; u++)
                for (int v = 0; v < 7; v++)
                    if (P7.has_arc(u, v)) D.add_arc(u, v);
            for (int i = 0; i < 7; i++) {
                D.add_arc(i, 7 + i);
                D.add_arc(7 + i, 14);
                if ((mask >> i) & 1) D.add_arc(14, i);
            }
            int nq, np;
            double b = compute_beta_dp(D, &nq, &np);
            cout << "P7+7z+x(out_mask_size=" << pc << "): SC=" << D.is_sc()
                 << " QKs=" << nq << " disj_pairs=" << np << " beta_DP=" << b << "\n";
        }
        // Gadget B: What if x -> z_i? No, then x dominates z_i.
        // What if we have TWO collectors x, y: z_i -> x -> y -> i (so x is at dist 2 from i, y -> i)?
        // Wait: if y -> i, then y 2-dominates z_i! So y is a single vertex that 2-dominates ALL z_i!
        // To prevent x or y from 2-dominating z_i, we must NOT have a vertex with arc to i that is independent of P_7!
        // Wait: in Gadget A with mask=127 (x -> all of P_7), x 2-dominates ALL z_i!
        // What if mask=1 (x -> 0 only)? Then x only 2-dominates z_0!
        // Wait: what if x -> 0, and 0 -> x? No, oriented. What if z_i -> x -> y -> 0 (dist 3 from x to z_0!)?
        {
            Digraph D(16);
            for (int u = 0; u < 7; u++)
                for (int v = 0; v < 7; v++)
                    if (P7.has_arc(u, v)) D.add_arc(u, v);
            for (int i = 0; i < 7; i++) {
                D.add_arc(i, 7 + i);
                D.add_arc(7 + i, 14);
            }
            D.add_arc(14, 15);
            D.add_arc(15, 0);
            int nq, np;
            double b = compute_beta_dp(D, &nq, &np);
            cout << "P7+7z+x->y->0 (n=16 ori SC): SC=" << D.is_sc()
                 << " QKs=" << nq << " disj_pairs=" << np << " beta_DP=" << b << "\n";
        }
        // Gadget C: P_7 + 7 leaves z_i, and z_i -> C_3(14,15,16) -> 0 (still only 1 vertex 16 -> 0, so 16 only 2-doms z_0!)
        // WAIT: What if P_7 has a directed arc from 14 -> 0? No, if 15 -> 0, then Q containing 15 only 2-doms z_0, NOT z_1..z_6!
        // Why did P7+7z+x(out_mask_size=1) have disj_pairs > 0? Because Q1 can contain {0, z_3, z_5, z_6} and Q2 can contain {14, z_0, z_1, z_2, z_4}?!
        // NO! If 14 is in Q2, z_i -> 14 means NO z_i can be in Q2!!
        // Let's check WHY P7+7z+x(mask=1) had beta_DP!
    }

    // 2. Test SC Delta^- <= 3 (both oriented and digons) for Disjoint-Pair StrongSim!
    cout << "\n=== TEST 2: SA for Disjoint-Pair StrongSim on SC Delta^- <= 3 (n=4..12) ===\n";
    mt19937 rng(999);
    for (int mode = 0; mode < 2; mode++) {
        cout << (mode == 0 ? "--- Oriented SC Delta^- <= 3 ---\n" : "--- Digons-allowed SC Delta^- <= 3 ---\n");
        for (int n = 4; n <= 12; n++) {
            double gmin = 1.0;
            int evals = 0;
            int restarts = (n <= 9 ? 40 : 20);
            int steps = (n <= 9 ? 150 : 80);
            for (int r = 0; r < restarts; r++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
                for (int u = 0; u < n; u++) {
                    for (int k = 0; k < 2; k++) {
                        int v = rng() % n;
                        if (v == u) continue;
                        if (mode == 0 && D.has_arc(v, u)) continue;
                        if (__builtin_popcount(D.in[v]) < 3) D.add_arc(u, v);
                    }
                }
                double cur = compute_beta_dp(D);
                evals++;
                if (cur < gmin) gmin = cur;
                for (int s = 0; s < steps; s++) {
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (cand.has_arc(u, v)) cand.del_arc(u, v);
                    else {
                        if (mode == 0 && cand.has_arc(v, u)) continue;
                        if (__builtin_popcount(cand.in[v]) >= 3) continue;
                        cand.add_arc(u, v);
                    }
                    if (!cand.is_sc()) continue;
                    double cr = compute_beta_dp(cand);
                    evals++;
                    if (cr < gmin) gmin = cr;
                    if (cr <= cur || ((double)(rng() % 10000) / 10000.0 < exp(-(cr - cur) / 0.02))) {
                        D = cand; cur = cr;
                    }
                    if (gmin < 0.5 - 1e-6) break;
                }
                if (gmin < 0.5 - 1e-6) break;
            }
            cout << "  n=" << n << " evals=" << evals << " min_beta_DP=" << gmin
                 << (gmin < 0.5 - 1e-6 ? "  <<< CE! >>>" : "") << "\n";
        }
    }

    // 3. Test 6-permutation LP on P_7 (fixed 3-acyclic partition)
    cout << "\n=== TEST 3: 6-permutation LP on P_7 ===\n";
    {
        // P_7 = {0,1,3} U {2,4} U {5,6} (each is transitive/acyclic!)
        // Wait: 0->1, 0->3? In P_7, QR={1,2,4}: 0->1, 0->2, 0->4, 1->2, 1->3, 1->5, 3->4, 3->5, 3->0.
        // Wait: {0,1,3} has 0->1->3->0 (a C_3!!). Acyclic triples in P_7: e.g. {0,1,2} (0->1, 0->2, 1->2)!
        // Partition: A0={0,1,2}, A1={3,4,5}, A2={6} -> all 3 are acyclic!
        int part[7] = {0, 0, 0, 1, 1, 1, 2};
        int perm[3] = {0, 1, 2};
        vector<uint32_t> q6;
        do {
            // Canonical 3-stage out-kernel QK:
            // Stage 1: OK of A_{perm[0]}
            // Stage 2: OK of A_{perm[1]} - N+[K1]
            // Stage 3: OK of A_{perm[2]} - N+[K1 U K2]
            uint32_t Q = 0, cov = 0;
            for (int st = 0; st < 3; st++) {
                uint32_t rem = 0;
                for (int v = 0; v < 7; v++) if (part[v] == perm[st] && !((cov >> v) & 1u)) rem |= (1u << v);
                // Since induced is acyclic, OK is greedy from sources
                uint32_t K = 0;
                while (rem) {
                    int src = -1;
                    for (int v = 0; v < 7; v++) {
                        if (((rem >> v) & 1u) && (P7.in[v] & rem) == 0) { src = v; break; }
                    }
                    K |= (1u << src);
                    rem &= ~((1u << src) | P7.out[src]);
                }
                // Wait: in 3-stage, K might have arcs TO Q! Remove Q cap N-(K) or remove K cap N-(Q)?
                // Standard Lane 102 3-stage: process in reverse or remove N^-[K]?
                // Actually in a tournament, Q is a singleton (just K1!), since K1 is nonempty and every vertex of A2, A3 is either in N+(K1) or N-(K1)!
                // Wait: for stage 1, K1 = {src of A_{perm[0]}}, which is ALREADY a QK of P_7!
                // Because in P_7, every singleton is a QK!
                // Let's check exact canonical Q_pi = OK(A_i) U OK(A_j - N+[K_i]) U ...Wait if K_j has arc to K_i it's not independent unless we delete N-[K_i] too!
                if (st == 0) { Q = K; cov = P7.closed_out(Q); }
            }
            q6.push_back(Q);
        } while (next_permutation(perm, perm + 3));
        sort(q6.begin(), q6.end());
        q6.erase(unique(q6.begin(), q6.end()), q6.end());
        cout << "Unique Q_pi singletons from {0,1,2},{3,4,5},{6}: " << q6.size() << " (sources 0, 3, 6)\n";
        // Notice: {0, 3, 6} only has 3 QKs, and in P_7, N+[0]={0,1,2,4}, N+[3]={3,4,5,0}, N+[6]={6,0,1,3}!
        // Vertex 2 is ONLY covered by 0; vertex 5 is ONLY covered by 3; vertex 6 is ONLY covered by 6!
        // So ANY distribution over {0, 3, 6} has min coverage <= 1/3 < 1/2!
        vector<vector<double>> cols;
        for (uint32_t Q : q6) {
            uint32_t c = P7.closed_out(Q);
            vector<double> col(7);
            for (int v = 0; v < 7; v++) col[v] = (c >> v) & 1u;
            cols.push_back(col);
        }
        cout << "Max-min coverage LP over 6-perm Q_pi on P_7 = " << solve_maxmin_lp(7, cols) << "\n";
    }
    return 0;
}
