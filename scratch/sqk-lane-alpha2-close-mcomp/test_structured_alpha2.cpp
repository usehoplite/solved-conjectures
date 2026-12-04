#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(adj, 0, sizeof(adj)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
};

uint32_t nplus_closed(const Digraph &D, uint32_t S) {
    uint32_t res = S;
    for (uint32_t x = S; x; x &= x - 1) res |= D.out[__builtin_ctz(x)];
    return res;
}
bool is_qk(const Digraph &D, uint32_t S) {
    uint32_t full = (1u << D.n) - 1;
    for (uint32_t x = S; x; x &= x - 1) if (D.adj[__builtin_ctz(x)] & S) return false;
    uint32_t n1 = nplus_closed(D, S);
    uint32_t n2 = n1;
    for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
    return n2 == full;
}
double weight_of(const vector<double> &w, uint32_t mask) {
    double s = 0;
    for (uint32_t x = mask; x; x &= x - 1) s += w[__builtin_ctz(x)];
    return s;
}

// Compute Canonical S_u best weight, flex_phi best weight, and true Plain WLQK
void eval_all(const Digraph &D, const vector<double> &w, double &canon_all, double &flex_phi, double &true_wlqk) {
    uint32_t full = (1u << D.n) - 1;
    canon_all = 0; flex_phi = 0; true_wlqk = 0;
    for (int u = 0; u < D.n; u++) {
        uint32_t Mu = full & ~((1u << u) | D.adj[u]);
        double phi = weight_of(w, (1u << u) | D.out[u]) + 0.5 * weight_of(w, Mu);
        if (Mu == 0) {
            if (is_qk(D, 1u << u)) {
                double c = weight_of(w, (1u << u) | D.out[u]);
                canon_all = max(canon_all, c);
                true_wlqk = max(true_wlqk, c);
                if (phi >= 0.5 - 1e-12) flex_phi = max(flex_phi, c);
            }
            continue;
        }
        // Check {u} itself for true_wlqk and flex_phi
        if (is_qk(D, 1u << u)) {
            double c = weight_of(w, (1u << u) | D.out[u]);
            true_wlqk = max(true_wlqk, c);
            if (phi >= 0.5 - 1e-12) flex_phi = max(flex_phi, c);
        }
        // Canonical x_u = argmax_{x in Mu} (w(N^+_{Mu}[x]), |N^+_{Mu}[x]|)
        int best_x = -1; double best_wx = -1; int best_dx = -1;
        for (uint32_t m = Mu; m; m &= m - 1) {
            int x = __builtin_ctz(m);
            uint32_t nx = ((1u << x) | D.out[x]) & Mu;
            double wx = weight_of(w, nx); int dx = __builtin_popcount(nx);
            if (wx > best_wx + 1e-12 || (fabs(wx - best_wx) <= 1e-12 && dx > best_dx)) {
                best_wx = wx; best_dx = dx; best_x = x;
            }
            uint32_t Q = (1u << u) | (1u << x);
            if (is_qk(D, Q)) {
                double c = weight_of(w, nplus_closed(D, Q));
                true_wlqk = max(true_wlqk, c);
                if (phi >= 0.5 - 1e-12) flex_phi = max(flex_phi, c);
            }
        }
        uint32_t Su = (1u << u) | (1u << best_x);
        if (is_qk(D, Su)) {
            canon_all = max(canon_all, weight_of(w, nplus_closed(D, Su)));
        }
    }
}

void test_base_nonedge_graph(const string &name, int n, const vector<pair<int,int>> &nonedges, mt19937 &rng) {
    vector<vector<bool>> is_ne(n, vector<bool>(n, false));
    for (auto [u, v] : nonedges) { is_ne[u][v] = is_ne[v][u] = true; }
    // Verify triangle-free
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) if (is_ne[i][j])
            for (int k = j + 1; k < n; k++)
                assert(!(is_ne[i][k] && is_ne[j][k]));

    double min_canon = 1.0, min_flex = 1.0, min_true = 1.0;
    int fail_canon = 0, fail_flex = 0;
    uniform_real_distribution<double> U(0, 1);

    for (int trial = 0; trial < 20000; trial++) {
        Digraph D(n);
        bool dig = (trial % 2 == 1);
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if (is_ne[i][j]) continue;
                if (dig && rng() % 3 == 0) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (rng() & 1) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
        vector<double> w(n);
        double sw = 0;
        int wm = trial % 3;
        for (int i = 0; i < n; i++) {
            w[i] = (wm == 0) ? 1.0 : ((wm == 1) ? ((rng() % 3 == 0) ? 0.0 : (rng() % 20 + 1)) : pow(2.0, (int)(rng() % 7)));
            sw += w[i];
        }
        if (sw == 0) { w[0] = 1; sw = 1; }
        for (double &x : w) x /= sw;

        double c, f, t;
        eval_all(D, w, c, f, t);
        min_canon = min(min_canon, c);
        min_flex = min(min_flex, f);
        min_true = min(min_true, t);
        if (c < 0.5 - 1e-12) fail_canon++;
        if (f < 0.5 - 1e-12) fail_flex++;
    }
    cout << name << " (n=" << n << ", 20k trials): min_canon=" << min_canon << " (fails=" << fail_canon
         << "), min_flex=" << min_flex << " (fails=" << fail_flex << "), min_true=" << min_true << endl;
}

int main() {
    mt19937 rng(31415);
    // Petersen graph (n=10, 15 edges)
    vector<pair<int,int>> petersen = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    test_base_nonedge_graph("Petersen_bar", 10, petersen, rng);

    // Grotzsch graph (n=11, 20 edges)
    vector<pair<int,int>> grotzsch = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,1},{5,4},{6,0},{6,2},{7,1},{7,3},{8,2},{8,4},{9,3},{9,0},
        {10,5},{10,6},{10,7},{10,8},{10,9}
    };
    test_base_nonedge_graph("Grotzsch_bar", 11, grotzsch, rng);

    // K_{5,5} (n=10, 25 edges -> complement is two K_5's!)
    vector<pair<int,int>> k55;
    for (int i = 0; i < 5; i++) for (int j = 5; j < 10; j++) k55.push_back({i, j});
    test_base_nonedge_graph("K55_bar", 10, k55, rng);

    return 0;
}
