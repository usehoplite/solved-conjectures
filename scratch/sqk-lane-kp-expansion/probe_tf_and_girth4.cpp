#include <bits/stdc++.h>
using namespace std;

struct LPSolver {
    int m, n;
    vector<int> B, N;
    vector<vector<double>> D;

    LPSolver(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c)
        : m((int)b.size()), n((int)c.size()), B(m), N(n + 1), D(m + 2, vector<double>(n + 2, 0.0)) {
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) D[i][j] = A[i][j];
            B[i] = n + i;
            D[i][n] = -1.0;
            D[i][n + 1] = b[i];
        }
        for (int j = 0; j < n; j++) {
            N[j] = j;
            D[m][j] = -c[j];
        }
        N[n] = -1;
        D[m + 1][n] = 1.0;
    }

    void pivot(int r, int s) {
        double inv = 1.0 / D[r][s];
        for (int i = 0; i < m + 2; i++) if (i != r && fabs(D[i][s]) > 1e-12) {
            double factor = D[i][s] * inv;
            for (int j = 0; j < n + 2; j++) if (j != s)
                D[i][j] -= factor * D[r][j];
        }
        for (int j = 0; j < n + 2; j++) if (j != s) D[r][j] *= inv;
        for (int i = 0; i < m + 2; i++) if (i != r) D[i][s] *= -inv;
        D[r][s] = inv;
        swap(B[r], N[s]);
    }

    bool simplex(int phase) {
        int x = (phase == 1) ? m + 1 : m;
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || D[x][j] < D[x][s] - 1e-11 || (fabs(D[x][j] - D[x][s]) <= 1e-11 && N[j] < N[s]))
                    s = j;
            }
            if (D[x][s] >= -1e-11) return true;
            int r = -1;
            for (int i = 0; i < m; i++) {
                if (D[i][s] <= 1e-11) continue;
                if (r == -1 || D[i][n + 1] / D[i][s] < D[r][n + 1] / D[r][s] - 1e-11 ||
                    (fabs(D[i][n + 1] / D[i][s] - D[r][n + 1] / D[r][s]) <= 1e-11 && B[i] < B[r]))
                    r = i;
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    }

    double solve(vector<double>& x) {
        int r = 0;
        for (int i = 1; i < m; i++) if (D[i][n + 1] < D[r][n + 1]) r = i;
        if (D[r][n + 1] < -1e-11) {
            pivot(r, n);
            if (!simplex(1) || D[m + 1][n + 1] < -1e-9) return -1e18;
            for (int i = 0; i < m; i++) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; j++)
                    if (s == -1 || D[i][j] < D[i][s] - 1e-11 || (fabs(D[i][j] - D[i][s]) <= 1e-11 && N[j] < N[s]))
                        s = j;
                pivot(i, s);
            }
        }
        if (!simplex(2)) return 1e18;
        x.assign(n, 0.0);
        for (int i = 0; i < m; i++) if (B[i] < n) x[B[i]] = D[i][n + 1];
        return D[m][n + 1];
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
};

void enum_qks_rec(const Digraph& D, uint32_t Vmask, uint32_t avail, uint32_t curQ, uint32_t dom1, vector<uint32_t>& outQ, int limit) {
    if ((int)outQ.size() >= limit) return;
    uint32_t dom2 = dom1 | (D.out_nb(dom1) & Vmask);
    if (dom2 == Vmask) {
        outQ.push_back(curQ);
    }
    if (avail == 0) return;
    uint32_t uncov2 = Vmask & ~dom2;
    if (uncov2) {
        uint32_t reach1 = avail | (D.out_nb(avail) & Vmask);
        uint32_t reach2 = reach1 | (D.out_nb(reach1) & Vmask);
        if ((uncov2 & ~reach2) != 0) return;
    }
    int v = __builtin_ctz(avail);
    uint32_t next_avail = avail & ~(1u << v);
    uint32_t v_block = (1u << v) | D.out[v] | D.in[v];
    enum_qks_rec(D, Vmask, next_avail & ~v_block, curQ | (1u << v), dom1 | (1u << v) | (D.out[v] & Vmask), outQ, limit);
    enum_qks_rec(D, Vmask, next_avail, curQ, dom1, outQ, limit);
}

// For vertex-transitive digraphs: val_LQK(D) = max_{Q in Q(D)} |N^+[Q]| / n !
// Wait: is that ALWAYS true for vertex-transitive digraphs?!
// YES!! By symmetry, the uniform f = (1/n, ..., 1/n) is optimal for min_f max_Q f(N^+[Q])!
// Proof: for any Q, averaging N^+[g(Q)] over g in Aut(D) gives constant coverage |N^+[Q]| / n on every vertex!
// So val_LQK(D) = max_{Q in Q(D)} |N^+[Q]| / n for EVERY vertex-transitive digraph D!

int max_qk_cov(const Digraph& D, int limit = 200000) {
    vector<uint32_t> qks;
    enum_qks_rec(D, (1u << D.n) - 1, (1u << D.n) - 1, 0, 0, qks, limit);
    int best = 0;
    for (uint32_t Q : qks) {
        int c = __builtin_popcount(Q | D.out_nb(Q));
        if (c > best) best = c;
    }
    return best;
}

bool is_triangle_free(const Digraph& D) {
    for (int u = 0; u < D.n; u++) {
        uint32_t nu = D.out[u] | D.in[u];
        for (int v = u + 1; v < D.n; v++) {
            if ((nu >> v) & 1) {
                uint32_t nv = D.out[v] | D.in[v];
                if (nu & nv) return false;
            }
        }
    }
    return true;
}

int main() {
    cout << fixed << setprecision(6);

    // 1. Test ALL triangle-free oriented circulants on n = 10..20!
    // Since they are vertex-transitive, val_LQK(D) = max_Q |N^+[Q]| / n EXACTLY!
    cout << "=== Triangle-free oriented circulants n=10..19 ===" << endl;
    double min_tf_val = 1.0;
    string min_tf_name;
    for (int n = 10; n <= 19; n++) {
        int half = (n - 1) / 2;
        for (uint32_t mask = 1; mask < (1u << half); mask++) {
            int k = __builtin_popcount(mask);
            if (k < 2 || k > 3) continue;
            vector<int> base;
            for (int i = 0; i < half; i++) if ((mask >> i) & 1) base.push_back(i + 1);
            // Check triangle-free on undirected circulant first
            Digraph U(n);
            for (int i = 0; i < n; i++) for (int d : base) { U.add_arc(i, (i + d) % n); U.add_arc(i, (i + n - d) % n); }
            if (!is_triangle_free(U)) continue;
            for (uint32_t sgn = 0; sgn < (1u << (k - 1)); sgn++) {
                vector<int> S;
                for (int i = 0; i < k; i++) {
                    int d = base[i];
                    if (i > 0 && ((sgn >> (i - 1)) & 1)) d = n - d;
                    S.push_back(d);
                }
                Digraph D(n);
                for (int i = 0; i < n; i++) for (int s : S) D.add_arc(i, (i + s) % n);
                int best = max_qk_cov(D, 50000);
                double val = (double)best / n;
                if (val < min_tf_val) {
                    min_tf_val = val;
                    stringstream ss;
                    ss << "C" << n << "(";
                    for (int i = 0; i < k; i++) ss << (i ? "," : "") << S[i];
                    ss << ")";
                    min_tf_name = ss.str();
                }
                if (val < 0.80 - 1e-6) {
                    cout << "  COUNTEREXAMPLE TO 4/5! C" << n << " S=(";
                    for (int i = 0; i < k; i++) cout << (i ? "," : "") << S[i];
                    cout << ") val=" << val << " (" << best << "/" << n << ")" << endl;
                }
            }
        }
    }
    cout << "Min triangle-free circulant val_LQK (n<=19, deg 2..3): " << min_tf_val << " on " << min_tf_name << endl;

    // 2. Test Clebsch graph (n=16, 5-regular, triangle-free, Cayley graph of Z_2^4 with {e1,e2,e3,e4,e1+e2+e3+e4})
    // Wait: Clebsch is 5-regular, vertices 0..15, adjacent iff popcount(x^y) in {1, 4} (cube + antipodal)!
    // Check triangle-free: if popcount(a^b) in {1,4}, popcount(b^c) in {1,4}, then popcount(a^c) is EVEN (0,2,4)
    // Wait: if popcount(a^b)=1 and popcount(b^c)=4, then popcount(a^c)=3 (not 1 or 4). If both 1, popcount=2. If both 4, a=c.
    // So YES, Clebsch is triangle-free, 5-regular, n=16!
    cout << "\n=== Testing Clebsch graph (n=16, 5-regular, triangle-free) ===" << endl;
    vector<pair<int,int>> clebsch_edges;
    for (int u = 0; u < 16; u++)
        for (int v = u + 1; v < 16; v++) {
            int pc = __builtin_popcount(u ^ v);
            if (pc == 1 || pc == 4) clebsch_edges.push_back({u, v});
        }
    mt19937 rng(999);
    double min_cl = 1.0;
    for (int t = 0; t < 25; t++) {
        Digraph D(16);
        for (auto [u, v] : clebsch_edges) {
            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        }
        // Check uniform-weight max QK coverage first (upper bound on val_LQK!)
        int best = max_qk_cov(D, 50000);
        double ub = (double)best / 16.0;
        if (ub < min_cl) min_cl = ub;
        if (ub < 0.80 - 1e-6) {
            cout << "  Clebsch trial " << t << ": max_Q |N^+[Q]|/16 = " << ub << " (" << best << "/16) < 4/5!!" << endl;
        }
    }
    cout << "Clebsch (25 random orientations): min(max_Q |N^+[Q]|/16) = " << min_cl << endl;

    return 0;
}
