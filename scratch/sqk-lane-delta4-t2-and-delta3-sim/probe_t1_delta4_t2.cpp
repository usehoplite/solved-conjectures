#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
#include <string>

using namespace std;

struct Digraph {
    int n;
    vector<vector<int>> out, in;
    vector<vector<char>> adj;
    Digraph(int n_) : n(n_), out(n_), in(n_), adj(n_, vector<char>(n_, 0)) {}
    void add_arc(int u, int v) {
        if (u == v || adj[u][v]) return;
        adj[u][v] = 1;
        out[u].push_back(v);
        in[v].push_back(u);
    }
};

struct T2Result {
    int max_in, min_in, min_out, digons;
    int best_t1, best_t2_is, best_t2_arc;
    int t1_v, is_u, is_v, arc_u, arc_v;
};

int eval_seed(const Digraph& D, const vector<int>& X, bool is_arc) {
    int n = D.n;
    vector<char> in_NX(n, 0);
    for (int x : X) {
        in_NX[x] = 1;
        for (int y : D.out[x]) in_NX[y] = 1;
    }
    vector<int> S;
    for (int s = 0; s < n; ++s) {
        if (in_NX[s]) continue;
        bool all_in = true;
        for (int p : D.in[s]) {
            if (!in_NX[p]) { all_in = false; break; }
        }
        if (all_in) S.push_back(s);
    }
    vector<char> in_U = in_NX;
    vector<char> in_NpS(n, 0);
    for (int s : S) {
        in_U[s] = 1;
        for (int y : D.out[s]) {
            in_U[y] = 1;
            in_NpS[y] = 1;
        }
    }
    int U_sz = 0;
    for (int i = 0; i < n; ++i) if (in_U[i]) ++U_sz;

    int a = 0;
    if (is_arc) {
        bool all_cov = true;
        for (int x : X) if (!in_NpS[x]) { all_cov = false; break; }
        a = all_cov ? 0 : 1;
    } else {
        for (int x : X) if (!in_NpS[x]) ++a;
    }
    return U_sz - 2 * ((int)S.size() + a);
}

T2Result analyze(const Digraph& D) {
    T2Result R;
    R.max_in = 0; R.min_in = 1e9; R.min_out = 1e9; R.digons = 0;
    for (int v = 0; v < D.n; ++v) {
        R.max_in = max(R.max_in, (int)D.in[v].size());
        R.min_in = min(R.min_in, (int)D.in[v].size());
        R.min_out = min(R.min_out, (int)D.out[v].size());
        for (int u : D.out[v]) if (D.adj[u][v]) ++R.digons;
    }
    R.digons /= 2;
    R.best_t1 = -1e9; R.best_t2_is = -1e9; R.best_t2_arc = -1e9;
    R.t1_v = R.is_u = R.is_v = R.arc_u = R.arc_v = -1;

    for (int v = 0; v < D.n; ++v) {
        int m = eval_seed(D, {v}, false);
        if (m > R.best_t1) { R.best_t1 = m; R.t1_v = v; }
    }
    for (int u = 0; u < D.n; ++u) {
        for (int v = u + 1; v < D.n; ++v) {
            if (!D.adj[u][v] && !D.adj[v][u]) {
                int m = eval_seed(D, {u, v}, false);
                if (m > R.best_t2_is) { R.best_t2_is = m; R.is_u = u; R.is_v = v; }
            }
        }
    }
    for (int u = 0; u < D.n; ++u) {
        for (int v : D.out[u]) {
            int m = eval_seed(D, {u, v}, true);
            if (m > R.best_t2_arc) { R.best_t2_arc = m; R.arc_u = u; R.arc_v = v; }
        }
    }
    return R;
}

void report(const string& name, const Digraph& D) {
    auto R = analyze(D);
    int best = max({R.best_t1, R.best_t2_is, R.best_t2_arc});
    cout << name << " (n=" << D.n << ", d-=[" << R.min_in << "," << R.max_in << "]"
         << ", min_d+=" << R.min_out << ", dig=" << R.digons << "): "
         << "t1=" << R.best_t1 << " (v=" << R.t1_v << "), "
         << "t2_is=" << R.best_t2_is << " (" << R.is_u << "," << R.is_v << "), "
         << "t2_arc=" << R.best_t2_arc << " (" << R.arc_u << "->" << R.arc_v << ") "
         << "=> BEST=" << best << (best < 0 ? "  <=== REFUTES t<=2!!" : "") << "\n";
}

Digraph make_ck_is_partner(int k, int s, int m) {
    int H = k * s;
    int n = H * (1 + m);
    Digraph D(n);
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < s; ++j) {
            int h = i * s + j;
            int ni = (i + 1) % k;
            for (int j2 = 0; j2 < s; ++j2) D.add_arc(h, ni * s + j2);
            int partner = i * s + ((j + 1) % s);
            for (int b = 0; b < m; ++b) {
                int lf = H + h * m + b;
                D.add_arc(h, lf);
                D.add_arc(lf, partner);
            }
        }
    }
    return D;
}

Digraph make_rich_absorber(int k, int s, int g_per_h, int m, int r) {
    int H = k * s;
    int G = g_per_h * H;
    int LH = m * H;
    int LG = r * G;
    int n = H + G + LH + LG;
    Digraph D(n);

    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < s; ++j) {
            int h = i * s + j;
            int ni = (i + 1) % k;
            for (int j2 = 0; j2 < s; ++j2) D.add_arc(h, ni * s + j2);
        }
    }
    for (int g = 0; g < G; ++g) {
        int h = g / g_per_h;
        D.add_arc(H + g, h);
    }
    vector<int> abs_in(G, 0);
    int ptr = 0;
    for (int g = 0; g < G; ++g) {
        for (int b = 0; b < r; ++b) {
            int lf = H + G + LH + g * r + b;
            D.add_arc(H + g, lf);
            int target_g = -1;
            for (int t = 1; t < G; ++t) {
                int cand = (g + g_per_h * s + t) % G;
                if (abs_in[cand] < 4 && cand != g) {
                    target_g = cand;
                    break;
                }
            }
            assert(target_g != -1);
            D.add_arc(lf, H + target_g);
            abs_in[target_g]++;
        }
    }
    for (int h = 0; h < H; ++h) {
        int layer = h / s;
        for (int b = 0; b < m; ++b) {
            int lf = H + G + h * m + b;
            D.add_arc(h, lf);
            int target_g = -1;
            for (int t = 0; t < G; ++t) {
                int cand = (ptr + t) % G;
                int cand_h = cand / g_per_h;
                int cand_layer = cand_h / s;
                if (abs_in[cand] < 4 && cand_h != h && cand_layer != (layer + 1) % k) {
                    target_g = cand;
                    ptr = (cand + 1) % G;
                    break;
                }
            }
            if (target_g == -1) {
                for (int t = 0; t < G; ++t) {
                    int cand = (ptr + t) % G;
                    if (abs_in[cand] < 4) { target_g = cand; ptr = (cand + 1) % G; break; }
                }
            }
            assert(target_g != -1);
            D.add_arc(lf, H + target_g);
            abs_in[target_g]++;
        }
    }
    return D;
}

int main() {
    cout << "=== Sanity checks (Lane 101 benchmarks) ===\n";
    report("C3[I2]+2partner", make_ck_is_partner(3, 2, 2));
    report("C4[I2]+2partner", make_ck_is_partner(4, 2, 2));
    report("C4[I3]+2partner (Delta-=5)", make_ck_is_partner(4, 3, 2));

    cout << "\n=== Testing Rich-Hub + Absorber family at Delta^- <= 4 ===\n";
    for (int k : {3, 4, 5}) {
        for (int s : {1, 2, 3}) {
            for (int g_per_h = 1; g_per_h <= 4 - s; ++g_per_h) {
                for (int r : {1, 2}) {
                    for (int m = 2; m <= 6; ++m) {
                        if (m > (4 - r) * g_per_h) continue;
                        int H = k * s, G = g_per_h * H;
                        int n = H + G + m * H + r * G;
                        if (n > 140) continue;
                        auto D = make_rich_absorber(k, s, g_per_h, m, r);
                        auto R = analyze(D);
                        int best = max({R.best_t1, R.best_t2_is, R.best_t2_arc});
                        if (best <= 1 || (k == 4 && s == 2 && g_per_h == 2 && m == 4 && r == 1)) {
                            string name = "RA(k=" + to_string(k) + ",s=" + to_string(s)
                                + ",g=" + to_string(g_per_h) + ",m=" + to_string(m)
                                + ",r=" + to_string(r) + ")";
                            report(name, D);
                        }
                    }
                }
            }
        }
    }
    return 0;
}
