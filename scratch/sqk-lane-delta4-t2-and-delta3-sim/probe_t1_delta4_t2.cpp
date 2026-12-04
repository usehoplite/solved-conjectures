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

// Layered shared-absorber on C_k[I_s] (s=3, so hub->hub d-=3, plus 1 G1 absorber per hub => d-(h)=4):
// Each layer i has s hubs.
// Level-1 absorbers G1: 1 per hub (total H = k*s), G1[h] -> h. Each G1 has r1 private leaves.
// Level-2 absorbers G2: g2_per_g1 per G1 (<= 4), G2 -> G1 (so d-(G1) = g2_per_g1 <= 4). Each G2 has r2 private leaves.
// Hub leaves (m per hub, total s*m per layer) are grouped in blocks of c (<=4) into G2 absorbers of the SAME layer (shared!).
// Remaining in-capacity of G2 absorbs all G1 and G2 leaves!
Digraph make_layered_shared(int k, int s, int m, int g2_per_g1, int r1, int r2) {
    int H = k * s;
    int G1 = H;
    int G2 = g2_per_g1 * G1;
    int LH = m * H;
    int LG1 = r1 * G1;
    int LG2 = r2 * G2;
    int n = H + G1 + G2 + LH + LG1 + LG2;
    Digraph D(n);

    int off_G1 = H;
    int off_G2 = H + G1;
    int off_LH = off_G2 + G2;
    int off_LG1 = off_LH + LH;
    int off_LG2 = off_LG1 + LG1;

    // Hubs: C_k[I_s]
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < s; ++j) {
            int h = i * s + j;
            int ni = (i + 1) % k;
            for (int j2 = 0; j2 < s; ++j2) D.add_arc(h, ni * s + j2);
        }
    // G1 -> H
    for (int h = 0; h < H; ++h) D.add_arc(off_G1 + h, h);
    // G2 -> G1
    for (int g2 = 0; g2 < G2; ++g2) D.add_arc(off_G2 + g2, off_G1 + (g2 / g2_per_g1));

    vector<int> g2_in(G2, 0);
    int g2_per_layer = s * g2_per_g1;

    // Route hub leaves of layer i into G2 of layer i (packing 4 per G2 as tightly as possible!)
    // Wait: if we route hub leaves of layer i into G2 of layer i, could leaf->G2->G1->h create anything bad? No, it's a 4-cycle!
    for (int i = 0; i < k; ++i) {
        int g_start = i * g2_per_layer;
        int cur = 0;
        for (int b = 0; b < m; ++b) {
            for (int j = 0; j < s; ++j) {
                int h = i * s + j;
                int lf = off_LH + h * m + b;
                D.add_arc(h, lf);
                while (cur < g2_per_layer && g2_in[g_start + cur] >= 4) cur++;
                int target = -1;
                if (cur < g2_per_layer) {
                    target = g_start + cur;
                } else {
                    for (int t = 0; t < G2; ++t) if (g2_in[t] < 4) { target = t; break; }
                }
                assert(target != -1);
                D.add_arc(lf, off_G2 + target);
                g2_in[target]++;
            }
        }
    }
    // Route G1 leaves and G2 leaves into remaining G2 slots (avoiding digons!)
    for (int g1 = 0; g1 < G1; ++g1) {
        for (int b = 0; b < r1; ++b) {
            int lf = off_LG1 + g1 * r1 + b;
            D.add_arc(off_G1 + g1, lf);
            int target = -1;
            for (int t = 0; t < G2; ++t) {
                int cand = (g1 * g2_per_g1 + g2_per_layer + t) % G2;
                if (g2_in[cand] < 4) { target = cand; break; }
            }
            assert(target != -1);
            D.add_arc(lf, off_G2 + target);
            g2_in[target]++;
        }
    }
    for (int g2 = 0; g2 < G2; ++g2) {
        for (int b = 0; b < r2; ++b) {
            int lf = off_LG2 + g2 * r2 + b;
            D.add_arc(off_G2 + g2, lf);
            int target = -1;
            for (int t = 1; t < G2; ++t) {
                int cand = (g2 + g2_per_layer + t) % G2;
                if (g2_in[cand] < 4 && cand != g2) { target = cand; break; }
            }
            assert(target != -1);
            D.add_arc(lf, off_G2 + target);
            g2_in[target]++;
        }
    }
    return D;
}

int main() {
    cout << "=== Sanity checks (Lane 101 benchmarks) ===\n";
    report("C3[I2]+2partner", make_ck_is_partner(3, 2, 2));
    report("C4[I2]+2partner", make_ck_is_partner(4, 2, 2));
    report("C4[I3]+2partner (Delta-=5)", make_ck_is_partner(4, 3, 2));

    cout << "\n=== Testing Layered Shared-Absorber C_k[I_3] at Delta^- <= 4 ===\n";
    for (int k : {3, 4, 5}) {
        for (int g2 : {2, 3, 4}) {
            for (int r1 : {1, 2}) {
                for (int r2 : {1, 2}) {
                    for (int m = 4; m <= 10; ++m) {
                        if (m + r1 + r2 * g2 > 4 * g2) continue;
                        int H = k * 3;
                        int n = H * (1 + 1 + g2 + m + r1 + r2 * g2);
                        if (n > 220) continue;
                        auto D = make_layered_shared(k, 3, m, g2, r1, r2);
                        auto R = analyze(D);
                        int best = max({R.best_t1, R.best_t2_is, R.best_t2_arc});
                        if (best <= 1) {
                            string name = "LS(k=" + to_string(k) + ",m=" + to_string(m)
                                + ",g2=" + to_string(g2) + ",r1=" + to_string(r1)
                                + ",r2=" + to_string(r2) + ")";
                            report(name, D);
                        }
                    }
                }
            }
        }
    }
    return 0;
}
