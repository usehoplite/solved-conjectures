#include <bits/stdc++.h>
using namespace std;

// Exact Theorem 2.1+ evaluator for arbitrary digraphs (up to N <= 128 using two uint64_t)
struct Digraph {
    int n;
    vector<uint64_t> out0, out1, in0, in1;
    vector<int> dout, din;

    Digraph(int n_ = 0) : n(n_), out0(n_, 0), out1(n_, 0), in0(n_, 0), in1(n_, 0), dout(n_, 0), din(n_, 0) {}

    inline bool has_arc(int u, int v) const {
        return (v < 64) ? ((out0[u] >> v) & 1ULL) : ((out1[u] >> (v - 64)) & 1ULL);
    }
    inline void add_arc(int u, int v) {
        if (u == v || has_arc(u, v)) return;
        if (v < 64) out0[u] |= (1ULL << v); else out1[u] |= (1ULL << (v - 64));
        if (u < 64) in0[v] |= (1ULL << u); else in1[v] |= (1ULL << (u - 64));
        dout[u]++; din[v]++;
    }
    inline void del_arc(int u, int v) {
        if (!has_arc(u, v)) return;
        if (v < 64) out0[u] &= ~(1ULL << v); else out1[u] &= ~(1ULL << (v - 64));
        if (u < 64) in0[v] &= ~(1ULL << u); else in1[v] &= ~(1ULL << (u - 64));
        dout[u]--; din[v]--;
    }

    // Compute M(v) = |S_iso(v)| - d^+(v) - (|R0| - 2|Q0|) - |I_cov(v)|
    // Theorem 2.1+ requires M(v) >= 2 + (n % 2 == 0 ? 1 : 0) for all non-sinks v.
    int eval_M(int v) const {
        if (dout[v] == 0) return 999; // sink
        uint64_t rem0 = (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        uint64_t rem1 = (n > 64) ? ((n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL)) : 0ULL;

        uint64_t del0 = out0[v], del1 = out1[v];
        if (v < 64) del0 |= (1ULL << v); else del1 |= (1ULL << (v - 64));
        rem0 &= ~del0;
        rem1 &= ~del1;

        uint64_t sv0 = 0, sv1 = 0;
        uint64_t x = rem0;
        while (x) {
            int u = __builtin_ctzll(x);
            x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv0 |= (1ULL << u);
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x);
            x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv1 |= (1ULL << (u - 64));
        }

        int q0_cnt = 0, p0_cnt = 0;
        while (true) {
            int pick = -1;
            x = rem0;
            while (x) {
                int u = __builtin_ctzll(x);
                x &= x - 1;
                if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                    if ((out0[u] & rem0) != 0 || (out1[u] & rem1) != 0) {
                        pick = u;
                        break;
                    }
                }
            }
            if (pick == -1) {
                x = rem1;
                while (x) {
                    int u = 64 + __builtin_ctzll(x);
                    x &= x - 1;
                    if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                        if ((out0[u] & rem0) != 0 || (out1[u] & rem1) != 0) {
                            pick = u;
                            break;
                        }
                    }
                }
            }
            if (pick == -1) break;
            q0_cnt++;
            uint64_t o0 = out0[pick] & rem0;
            uint64_t o1 = out1[pick] & rem1;
            p0_cnt += __builtin_popcountll(o0) + __builtin_popcountll(o1);
            rem0 &= ~o0;
            rem1 &= ~o1;
            if (pick < 64) rem0 &= ~(1ULL << pick); else rem1 &= ~(1ULL << (pick - 64));
        }

        int s_iso = 0, i_cov = 0;
        x = rem0;
        while (x) {
            int u = __builtin_ctzll(x);
            x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                if ((sv0 >> u) & 1ULL) s_iso++;
                else i_cov++;
            }
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x);
            x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                if ((sv1 >> (u - 64)) & 1ULL) s_iso++;
                else i_cov++;
            }
        }
        return s_iso - dout[v] - (p0_cnt - q0_cnt) - i_cov;
    }

    int eval_weak(int v) const {
        if (dout[v] == 0) return 999;
        uint64_t rem0 = (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        uint64_t rem1 = (n > 64) ? ((n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL)) : 0ULL;
        uint64_t del0 = out0[v], del1 = out1[v];
        if (v < 64) del0 |= (1ULL << v); else del1 |= (1ULL << (v - 64));
        rem0 &= ~del0; rem1 &= ~del1;
        int sv = 0;
        uint64_t x = rem0;
        while (x) {
            int u = __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv++;
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv++;
        }
        return sv - dout[v];
    }

    pair<int,int> score_thm21plus() const {
        int req = 2 + (n % 2 == 0 ? 1 : 0);
        int deficit = 0, min_margin = 999;
        for (int v = 0; v < n; v++) {
            int m = eval_M(v) - req;
            if (m < min_margin) min_margin = m;
            if (m < 0) deficit += -m;
        }
        return {deficit, min_margin};
    }

    pair<int,int> score_weak() const {
        int req = 2 + (n % 2 == 0 ? 1 : 0);
        int deficit = 0, min_margin = 999;
        for (int v = 0; v < n; v++) {
            int m = eval_weak(v) - req;
            if (m < min_margin) min_margin = m;
            if (m < 0) deficit += -m;
        }
        return {deficit, min_margin};
    }
};

Digraph build_G(int k, int m, int L) {
    int per_layer = m + m * L;
    int n = k * per_layer;
    Digraph D(n);
    auto hub = [&](int c, int j) { return ((c % k + k) % k) * per_layer + j; };
    auto leaf = [&](int c, int j, int t) { return ((c % k + k) % k) * per_layer + m + j * L + t; };
    for (int c = 0; c < k; c++) {
        for (int j = 0; j < m; j++) {
            int h = hub(c, j);
            for (int j2 = 0; j2 < m; j2++) D.add_arc(h, hub(c + 1, j2));
            for (int t = 0; t < L; t++) {
                int lf = leaf(c, j, t);
                D.add_arc(h, lf);
                for (int j2 = 0; j2 < m; j2++) if (j2 != j) D.add_arc(lf, hub(c, j2));
            }
        }
    }
    return D;
}

void run_sa(const string& label, int n, int max_dout, int max_din, bool allow_digons, bool weak_only, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_def = 1e9, best_minm = -999;
    Digraph best_D;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        int extra = (int)(rng() % (n * 2 + 1));
        for (int e = 0; e < extra; e++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v)) continue;
            if (!allow_digons && D.has_arc(v, u)) continue;
            if (D.dout[u] >= max_dout || D.din[v] >= max_din) continue;
            D.add_arc(u, v);
        }

        auto eval = [&](const Digraph& G) -> pair<int,int> {
            return weak_only ? G.score_weak() : G.score_thm21plus();
        };
        auto cur = eval(D);
        if (cur.first < best_def || (cur.first == best_def && cur.second > best_minm)) {
            best_def = cur.first; best_minm = cur.second; best_D = D;
        }
        if (best_def == 0) break;

        double T0 = 4.0, T1 = 0.05;
        for (int s = 0; s < steps; s++) {
            double T = T0 * pow(T1 / T0, (double)s / steps);
            int move = rng() % 3;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (move == 0) {
                if (D.has_arc(u, v)) {
                    if (D.dout[u] <= 1 || D.din[v] <= 1) continue;
                    D.del_arc(u, v);
                    auto nxt = eval(D);
                    int diff = nxt.first - cur.first;
                    if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                        cur = nxt;
                    } else {
                        D.add_arc(u, v);
                    }
                } else {
                    if (!allow_digons && D.has_arc(v, u)) continue;
                    if (D.dout[u] >= max_dout || D.din[v] >= max_din) continue;
                    D.add_arc(u, v);
                    auto nxt = eval(D);
                    int diff = nxt.first - cur.first;
                    if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                        cur = nxt;
                    } else {
                        D.del_arc(u, v);
                    }
                }
            } else if (move == 1) {
                if (!D.has_arc(u, v) || D.din[v] <= 1) continue;
                int w = rng() % n;
                if (w == u || w == v || D.has_arc(u, w)) continue;
                if (!allow_digons && D.has_arc(w, u)) continue;
                if (D.din[w] >= max_din) continue;
                D.del_arc(u, v); D.add_arc(u, w);
                auto nxt = eval(D);
                int diff = nxt.first - cur.first;
                if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                    cur = nxt;
                } else {
                    D.del_arc(u, w); D.add_arc(u, v);
                }
            } else {
                if (!D.has_arc(u, v) || D.has_arc(v, u)) continue;
                if (D.dout[u] <= 1 || D.din[v] <= 1) continue;
                if (D.dout[v] >= max_dout || D.din[u] >= max_din) continue;
                D.del_arc(u, v); D.add_arc(v, u);
                auto nxt = eval(D);
                int diff = nxt.first - cur.first;
                if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                    cur = nxt;
                } else {
                    D.del_arc(v, u); D.add_arc(u, v);
                }
            }
            if (cur.first < best_def || (cur.first == best_def && cur.second > best_minm)) {
                best_def = cur.first; best_minm = cur.second; best_D = D;
                if (best_def == 0) break;
            }
        }
        if (best_def == 0) break;
    }
    cout << "[" << label << "] n=" << n << " D+<=" << max_dout << " D-<=" << max_din
         << " dig=" << allow_digons << " weak=" << weak_only
         << " => best_def=" << best_def << " best_minM_margin=" << best_minm << "\n";
    if (best_def == 0) {
        cout << "  FOUND WITNESS! arcs:";
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (best_D.has_arc(u, v)) cout << " (" << u << "," << v << ")";
        cout << "\n";
    }
}

int main() {
    for (auto [k, m, L] : vector<tuple<int,int,int>>{{3,3,4}, {3,4,4}, {3,3,6}, {3,3,3}, {3,4,2}, {3,2,4}}) {
        auto G = build_G(k, m, L);
        auto [def, mm] = G.score_thm21plus();
        int max_do = *max_element(G.dout.begin(), G.dout.end());
        int max_di = *max_element(G.din.begin(), G.din.end());
        cout << "Sanity G(" << k << "," << m << "," << L << ") n=" << G.n
             << " D+=" << max_do << " D-=" << max_di
             << " def=" << def << " min_margin=" << mm << "\n";
    }

    cout << "\n--- Target 1A: SA on Oriented SF Delta+<=6 (Thm 2.1+) ---\n";
    for (int n : {25, 31, 35, 39, 45, 51, 57, 63, 75}) {
        run_sa("OriSF_D+6", n, 6, n, false, false, 6, 6000, 1000 + n);
    }

    cout << "\n--- Target 1B: SA on Odd SF Delta-<=5 (Weak 2.1 & Thm 2.1+, oriented and digons) ---\n";
    for (int n : {15, 19, 21, 25, 29, 35, 45}) {
        run_sa("DigSF_D-5_Weak", n, n, 5, true, true, 10, 8000, 2000 + n);
        run_sa("DigSF_D-5_21+", n, n, 5, true, false, 10, 8000, 3000 + n);
        run_sa("OriSF_D-5_Weak", n, n, 5, false, true, 10, 8000, 4000 + n);
    }
    return 0;
}
