#include <bits/stdc++.h>
using namespace std;

double solve_game_lp(const vector<vector<double>>& A, vector<double>* out_w = nullptr) {
    int n = (int)A.size(), m = (int)A[0].size();
    if (m == 0) return 0.0;
    int R = m, C = n + m;
    vector<vector<double>> T(R + 1, vector<double>(C + 1, 0.0));
    for (int j = 0; j < m; ++j) {
        for (int i = 0; i < n; ++i) T[j][i] = A[i][j] + 1.0;
        T[j][n + j] = 1.0; T[j][C] = 1.0;
    }
    for (int i = 0; i < n; ++i) T[R][i] = -1.0;
    vector<int> basis(R);
    for (int j = 0; j < R; ++j) basis[j] = n + j;
    for (int iter = 0; iter < 1500; ++iter) {
        int col = -1; double best = -1e-11;
        for (int c = 0; c < C; ++c) if (T[R][c] < best) { best = T[R][c]; col = c; }
        if (col == -1) break;
        int row = -1; double min_rat = 1e30;
        for (int r = 0; r < R; ++r) if (T[r][col] > 1e-11) {
            double rat = T[r][C] / T[r][col];
            if (rat < min_rat - 1e-12 || (fabs(rat - min_rat) <= 1e-12 && basis[r] < basis[row])) {
                min_rat = rat; row = r;
            }
        }
        if (row == -1) break;
        basis[row] = col;
        double piv = T[row][col];
        for (int c = 0; c <= C; ++c) T[row][c] /= piv;
        for (int r = 0; r <= R; ++r) if (r != row && fabs(T[r][col]) > 1e-14) {
            double f = T[r][col];
            for (int c = 0; c <= C; ++c) T[r][c] -= f * T[row][c];
        }
    }
    double opt = T[R][C];
    if (out_w) {
        out_w->assign(n, 0.0);
        for (int r = 0; r < R; ++r) if (basis[r] < n) (*out_w)[basis[r]] = T[r][C] / opt;
    }
    return (opt > 1e-12) ? (1.0 / opt - 1.0) : 0.0;
}

struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u<<v); in[v] |= (1u<<u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u<<v); in[v] &= ~(1u<<u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_alpha2() const {
        uint32_t full = (1u<<n)-1, na[16];
        for (int i = 0; i < n; ++i) na[i] = full & ~(out[i] | in[i] | (1u<<i));
        for (int i = 0; i < n; ++i)
            for (int j = i+1; j < n; ++j)
                if (((na[i]>>j)&1) && (na[i] & na[j])) return false;
        return true;
    }
};

vector<uint32_t> get_qks(const Digraph& D, uint32_t submask) {
    int verts[16], k = 0;
    for (int i = 0; i < D.n; ++i) if ((submask >> i) & 1) verts[k++] = i;
    vector<uint32_t> qks;
    if (k == 0) { qks.push_back(0); return qks; }
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == k) {
            if (cur == 0) return;
            uint32_t n1 = cur;
            for (int i = 0; i < k; ++i) if ((cur >> verts[i]) & 1) n1 |= (D.out[verts[i]] & submask);
            uint32_t n2 = n1;
            for (int i = 0; i < k; ++i) if ((n1 >> verts[i]) & 1) n2 |= (D.out[verts[i]] & submask);
            if ((n2 & submask) == submask) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!((forb >> v) & 1)) dfs(idx + 1, cur | (1u<<v), forb | D.out[v] | D.in[v] | (1u<<v));
    };
    dfs(0, 0, 0);
    return qks;
}

uint32_t closed_out(const Digraph& D, uint32_t S, uint32_t submask) {
    uint32_t res = S;
    for (int i = 0; i < D.n; ++i) if ((S >> i) & 1) res |= D.out[i];
    return res & submask;
}

double eval_qcl_lp(const Digraph& D, vector<double>* out_w = nullptr) {
    uint32_t full = (1u << D.n) - 1;
    set<uint32_t> liftable;
    for (int v = 0; v < D.n; ++v) {
        uint32_t H = full & ~((1u<<v) | D.out[v]);
        auto qksH = get_qks(D, H);
        for (uint32_t qp : qksH) {
            uint32_t cov = closed_out(D, qp, full);
            uint32_t Q = ((cov >> v) & 1) ? qp : (qp | (1u<<v));
            liftable.insert(Q);
        }
    }
    vector<uint32_t> qv(liftable.begin(), liftable.end());
    vector<vector<double>> A(D.n, vector<double>(qv.size(), 0.0));
    for (int j = 0; j < (int)qv.size(); ++j) {
        uint32_t cov = closed_out(D, qv[j], full);
        for (int i = 0; i < D.n; ++i) if ((cov >> i) & 1) A[i][j] = 1.0;
    }
    return solve_game_lp(A, out_w);
}

int main() {
    mt19937 rng(1337);
    uniform_real_distribution<double> U(0, 1);
    cout << "=== SA on Q_CL(D) Coverage LP (if < 1/2, refutes Existential-over-Q' CL lift!) ===" << endl;
    for (int n : {6, 7, 8, 9, 10}) {
        double best_lp = 1e9;
        Digraph best_D;
        int evals = 0;
        int restarts = (n <= 8 ? 40 : 20);
        int steps = (n <= 8 ? 300 : 150);
        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            bool dig = (r % 2 == 1);
            double p = 0.4 + 0.4 * U(rng);
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
                if (dig) { if (U(rng)<p) D.add_arc(i,j); if (U(rng)<p) D.add_arc(j,i); }
                else if (U(rng)<p) { if (U(rng)<0.5) D.add_arc(i,j); else D.add_arc(j,i); }
            }
            double cur = eval_qcl_lp(D);
            evals++;
            if (cur < best_lp) { best_lp = cur; best_D = D; }
            for (int st = 0; st < steps; ++st) {
                double T = 0.03 * pow(0.01, (double)st / steps);
                Digraph nD = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (dig) { if (nD.has_arc(u,v)) nD.del_arc(u,v); else nD.add_arc(u,v); }
                else {
                    int s = (nD.has_arc(u,v)?1:0) + (nD.has_arc(v,u)?2:0);
                    int ns = (s + 1 + rng()%2) % 3;
                    nD.del_arc(u,v); nD.del_arc(v,u);
                    if (ns == 1) nD.add_arc(u,v); else if (ns == 2) nD.add_arc(v,u);
                }
                double nv = eval_qcl_lp(nD);
                evals++;
                if (nv < cur || U(rng) < exp((cur - nv) / T)) {
                    D = nD; cur = nv;
                    if (cur < best_lp) { best_lp = cur; best_D = D; }
                }
                if (best_lp < 0.5 - 1e-6) break;
            }
            if (best_lp < 0.5 - 1e-6) break;
        }
        cout << "n=" << n << " evals=" << evals << " min_QCL_LP=" << fixed << setprecision(6) << best_lp << endl;
        if (best_lp < 0.5 - 1e-6) {
            vector<double> w; eval_qcl_lp(best_D, &w);
            cout << "  !!! REFUTED EXISTENTIAL CL LIFT at n=" << n << " LP=" << best_lp << " alpha2=" << best_D.is_alpha2() << "\n  w=[";
            for (int i = 0; i < n; ++i) cout << (i?",":"") << setprecision(4) << w[i];
            cout << "]\n  arcs:";
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (best_D.has_arc(i,j)) cout << " " << i << "->" << j;
            cout << endl;
        }
    }
    return 0;
}
