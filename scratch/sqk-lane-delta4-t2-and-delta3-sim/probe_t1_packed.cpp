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

// Tightly packed layered shared absorber:
// H = k*s hubs in C_k[I_s] (s=3, d^-_hub = 3)
// G1 = H level-1 absorbers, G1[h] -> h (so d^-(h) = 4)
// G2 = 4*H level-2 absorbers, 4 per G1: G2[4*h + q] -> G1[h] (so d^-(G1[h]) = 4)
// Capacity of G2 is 4 * 4H = 16H:
//   - Hub h has m=4 leaves: all 4 leaves of h go into G2_hub(h) = G2[4*h + 0] (Wait: or shifted by layer!)
//     Let's shift by layer so no short cycles/overlaps:
//     * Slot q=0 of layer (i+2)%k: receives the 4 leaves of hub h = i*s + j (1 G2 per hub, all 4 leaves share 1 G2!)
//     * Slot q=1 of layer (i+2)%k: receives the 4 leaves of G1[h] (all 4 leaves of G1[h] share 1 G2!)
//     * Slots q=2, 3 of layer (i+2)%k: receive the 2 leaves each of the 4 G2's of h (2 pairs -> 2 G2's, each G2's 2 leaves share 1 G2!)
// WAIT: Check if all 4 leaves of h going to ONE G2 makes that G2 enter S({h})!
// YES! If all 4 leaves of h go to G2*, then for X={h}, G2* is in S({h})!
// Better: split the 4 leaves of h into TWO pairs of 2, or put 3 leaves of h + 1 leaf of another hub?
// Let's test BOTH: (mode 0) 4-block same hub; (mode 1) 2+2 across layer; (mode 2) 3+1 across hubs!
Digraph make_packed(int k, int s, int mode) {
    int H = k * s;
    int G1 = H;
    int G2 = 4 * H;
    int LH = 4 * H;
    int LG1 = 4 * H;
    int LG2 = 2 * G2; // 8*H
    int n = H + G1 + G2 + LH + LG1 + LG2; // 22*H
    Digraph D(n);

    int off_G1 = H;
    int off_G2 = H + G1;
    int off_LH = off_G2 + G2;
    int off_LG1 = off_LH + LH;
    int off_LG2 = off_LG1 + LG1;

    auto g2_id = [&](int h, int q) { return off_G2 + 4 * h + q; };

    for (int i = 0; i < k; ++i)
        for (int j = 0; j < s; ++j) {
            int h = i * s + j;
            int ni = (i + 1) % k;
            for (int j2 = 0; j2 < s; ++j2) D.add_arc(h, ni * s + j2);
        }
    for (int h = 0; h < H; ++h) D.add_arc(off_G1 + h, h);
    for (int h = 0; h < H; ++h)
        for (int q = 0; q < 4; ++q) D.add_arc(g2_id(h, q), off_G1 + h);

    // Route hub leaves (4 per hub) into q=0 slots
    for (int i = 0; i < k; ++i) {
        int ti = (i + 2) % k;
        for (int j = 0; j < s; ++j) {
            int h = i * s + j;
            for (int b = 0; b < 4; ++b) {
                int lf = off_LH + 4 * h + b;
                D.add_arc(h, lf);
                int th;
                if (mode == 0) {
                    th = ti * s + j;
                } else if (mode == 1) {
                    // 2 leaves to (ti, j), 2 leaves to (ti, (j+1)%s)
                    th = ti * s + ((j + (b / 2)) % s);
                } else {
                    // 4 leaves of h -> (ti, j), except shifted
                    th = ((i + 1) % k) * s + j; // into next layer!
                }
                D.add_arc(lf, g2_id(th, 0));
            }
        }
    }
    // Route G1 leaves (4 per G1) into q=1 slots
    for (int i = 0; i < k; ++i) {
        int ti = (i + 2) % k;
        for (int j = 0; j < s; ++j) {
            int h = i * s + j;
            for (int b = 0; b < 4; ++b) {
                int lf = off_LG1 + 4 * h + b;
                D.add_arc(off_G1 + h, lf);
                int th = (mode == 1) ? (ti * s + ((j + (b / 2)) % s)) : (ti * s + j);
                D.add_arc(lf, g2_id(th, 1));
            }
        }
    }
    // Route G2 leaves (2 per G2) into q=2,3 slots:
    // G2(h, 0) & G2(h, 1) -> G2(th, 2); G2(h, 2) & G2(h, 3) -> G2(th, 3)
    for (int i = 0; i < k; ++i) {
        int ti = (i + 2) % k;
        for (int j = 0; j < s; ++j) {
            int h = i * s + j;
            int th = ti * s + j;
            for (int q = 0; q < 4; ++q) {
                int g2 = 4 * h + q;
                int target_q = (q < 2) ? 2 : 3;
                for (int b = 0; b < 2; ++b) {
                    int lf = off_LG2 + 2 * g2 + b;
                    D.add_arc(off_G2 + g2, lf);
                    D.add_arc(lf, g2_id(th, target_q));
                }
            }
        }
    }
    return D;
}

int main() {
    for (int k : {3, 4}) {
        for (int mode : {0, 1, 2}) {
            auto D = make_packed(k, 3, mode);
            int max_in = 0, min_in = 1e9, min_out = 1e9, dig = 0;
            for (int v = 0; v < D.n; ++v) {
                max_in = max(max_in, (int)D.in[v].size());
                min_in = min(min_in, (int)D.in[v].size());
                min_out = min(min_out, (int)D.out[v].size());
                for (int u : D.out[v]) if (D.adj[u][v]) ++dig;
            }
            int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
            int t1v = -1, isu = -1, isv = -1, au = -1, av = -1;
            for (int v = 0; v < D.n; ++v) {
                int m = eval_seed(D, {v}, false);
                if (m > best_t1) { best_t1 = m; t1v = v; }
            }
            for (int u = 0; u < D.n; ++u) {
                for (int v : D.out[u]) {
                    int m = eval_seed(D, {u, v}, true);
                    if (m > best_t2_arc) { best_t2_arc = m; au = u; av = v; }
                }
            }
            for (int u = 0; u < D.n; ++u) {
                for (int v = u + 1; v < D.n; ++v) {
                    if (!D.adj[u][v] && !D.adj[v][u]) {
                        int m = eval_seed(D, {u, v}, false);
                        if (m > best_t2_is) { best_t2_is = m; isu = u; isv = v; }
                    }
                }
            }
            int best = max({best_t1, best_t2_is, best_t2_arc});
            cout << "Packed(k=" << k << ",mode=" << mode << ",n=" << D.n
                 << ",d-=[" << min_in << "," << max_in << "],d+>=" << min_out << ",dig=" << dig/2 << "): "
                 << "t1=" << best_t1 << "(v=" << t1v << "), "
                 << "t2_is=" << best_t2_is << "(" << isu << "," << isv << "), "
                 << "t2_arc=" << best_t2_arc << "(" << au << "->" << av << ") => BEST=" << best
                 << (best < 0 ? "  <=== REFUTES t<=2 AT DELTA^-=4!!" : "") << "\n";
        }
    }
    return 0;
}
