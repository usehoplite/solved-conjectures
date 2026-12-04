#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool is_sf_sinkfree_delta4(bool oriented) const {
        for (int i = 0; i < n; i++) {
            if (in[i] == 0 || out[i] == 0) return false;
            if (__builtin_popcountll(out[i]) > 4) return false;
            if (oriented && (out[i] & in[i])) return false;
        }
        return true;
    }
};

struct EvalRes {
    int best_t1;
    int best_t2_is;
    int best_t2_arc;
    int best_argmin_sd;
    int min_sd;
};

EvalRes evaluate(const Digraph& D, bool do_t2 = true) {
    int n = D.n;
    int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
    int min_sd = 1e9, best_argmin_sd = -1e9;

    for (int v = 0; v < n; v++) {
        uint64_t np = (1ULL << v) | D.out[v];
        uint64_t S = 0;
        for (int u = 0; u < n; u++) {
            if (!((np >> u) & 1ULL) && (D.in[u] & ~np) == 0) S |= (1ULL << u);
        }
        uint64_t nps = 0, tmp = S;
        while (tmp) {
            int s = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            nps |= D.out[s];
        }
        uint64_t U = np | S | nps;
        int a = ((nps >> v) & 1ULL) ? 0 : 1;
        int sc = __builtin_popcountll(S);
        int margin = __builtin_popcountll(U) - 2 * (sc + a);
        best_t1 = max(best_t1, margin);
        int d_out = __builtin_popcountll(D.out[v]);
        int sd = sc - d_out;
        if (sd < min_sd) { min_sd = sd; best_argmin_sd = margin; }
        else if (sd == min_sd) best_argmin_sd = min(best_argmin_sd, margin);
    }

    if (do_t2) {
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                bool uv = (D.out[u] >> v) & 1ULL;
                bool vu = (D.out[v] >> u) & 1ULL;
                uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
                uint64_t S = 0;
                for (int w = 0; w < n; w++) {
                    if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
                }
                uint64_t nps = 0, tmp = S;
                while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
                uint64_t U = np | S | nps;
                int sc = __builtin_popcountll(S);
                int uc = __builtin_popcountll(U);
                if (!uv && !vu) {
                    int a = (((nps >> u) & 1ULL) ? 0 : 1) + (((nps >> v) & 1ULL) ? 0 : 1);
                    best_t2_is = max(best_t2_is, uc - 2 * (sc + a));
                } else {
                    int a = (((nps >> u) & 1ULL) && ((nps >> v) & 1ULL)) ? 0 : 1;
                    best_t2_arc = max(best_t2_arc, uc - 2 * (sc + a));
                }
            }
        }
    }
    return {best_t1, best_t2_is, best_t2_arc, best_argmin_sd, min_sd};
}

void test_structured() {
    cout << "=== Structured Delta^+ <= 4 Families ===\n";
    for (int k : {3, 4, 5, 6}) {
        for (int r : {2, 3}) {
            for (int m = 0; m <= 4 - r; m++) {
                int n = k * r * (1 + m);
                if (n > 60) continue;
                for (int mode = 0; mode < 2; mode++) {
                    Digraph D(n);
                    auto core = [&](int i, int a) { return i * r + a; };
                    auto leaf = [&](int i, int a, int l) { return k * r + (i * r + a) * m + l; };
                    for (int i = 0; i < k; i++) {
                        int ni = (i + 1) % k, n2 = (i + 2) % k;
                        for (int a = 0; a < r; a++) {
                            for (int b = 0; b < r; b++) D.add_arc(core(i, a), core(ni, b));
                            for (int l = 0; l < m; l++) {
                                D.add_arc(core(i, a), leaf(i, a, l));
                                if (mode == 0) {
                                    for (int b = 0; b < r; b++) D.add_arc(leaf(i, a, l), core(n2, b));
                                } else {
                                    D.add_arc(leaf(i, a, l), core(n2, a));
                                }
                            }
                        }
                    }
                    if (!D.is_sf_sinkfree_delta4(true)) continue;
                    auto res = evaluate(D, true);
                    if (res.best_t1 <= 0 || res.best_argmin_sd < 0) {
                        cout << "C_" << k << "[I_" << r << "]+" << m << "lf mode=" << mode << " n=" << n
                             << ": t1=" << res.best_t1 << " t2_is=" << res.best_t2_is
                             << " t2_arc=" << res.best_t2_arc << " argmin_sd=" << res.best_argmin_sd
                             << " min_sd=" << res.min_sd << "\n";
                    }
                }
            }
        }
    }

    for (int n0 : {5, 7, 9, 11}) {
        vector<vector<int>> sets;
        if (n0 == 5) sets = {{1, 2}};
        if (n0 == 7) sets = {{1, 2, 4}, {1, 2, 3}};
        if (n0 == 9) sets = {{1, 2, 3, 4}, {1, 2, 4}};
        if (n0 == 11) sets = {{1, 3, 4, 5}, {1, 2, 3, 4}};
        for (auto S : sets) {
            int m_max = 4 - (int)S.size();
            for (int m = 0; m <= m_max; m++) {
                int n = n0 * (1 + m);
                if (n > 60) continue;
                for (int shift = 1; shift < n0; shift++) {
                    Digraph D(n);
                    for (int i = 0; i < n0; i++) {
                        for (int s : S) D.add_arc(i, (i + s) % n0);
                        for (int l = 0; l < m; l++) {
                            int lf = n0 + i * m + l;
                            D.add_arc(i, lf);
                            D.add_arc(lf, (i + shift) % n0);
                        }
                    }
                    if (!D.is_sf_sinkfree_delta4(true)) continue;
                    auto res = evaluate(D, true);
                    if (res.best_t1 <= 0 || res.best_argmin_sd < 0) {
                        cout << "Circ(n0=" << n0 << ",|S|=" << S.size() << ")+" << m << "lf sh=" << shift
                             << " n=" << n << ": t1=" << res.best_t1 << " t2_is=" << res.best_t2_is
                             << " t2_arc=" << res.best_t2_arc << " argmin_sd=" << res.best_argmin_sd << "\n";
                    }
                }
            }
        }
    }
}

void run_sa(bool oriented, int n, int restarts, int steps, mt19937& rng) {
    int global_min_t1 = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        for (int i = 0; i < n; i++) {
            D.add_arc(i, (i + 1) % n);
            int deg = 2 + (rng() % 3);
            int tries = 0;
            while (__builtin_popcountll(D.out[i]) < deg && tries++ < 50) {
                int j = rng() % n;
                if (j == i || ((D.out[i] >> j) & 1ULL)) continue;
                if (oriented && ((D.out[j] >> i) & 1ULL)) continue;
                D.add_arc(i, j);
            }
        }
        if (!D.is_sf_sinkfree_delta4(oriented)) continue;
        auto cur = evaluate(D, false);
        double cur_obj = cur.best_t1 * 100.0 + cur.best_argmin_sd * 5.0;
        for (int st = 0; st < steps; st++) {
            double temp = 30.0 * pow(0.02, (double)st / steps);
            int u = rng() % n;
            int du = __builtin_popcountll(D.out[u]);
            int op = rng() % 3;
            Digraph D2 = D;
            if (op == 0 && du >= 1) {
                vector<int> outs;
                for (int j = 0; j < n; j++) if ((D.out[u] >> j) & 1ULL) outs.push_back(j);
                int v = outs[rng() % outs.size()];
                int w = rng() % n;
                if (w == u || w == v || ((D.out[u] >> w) & 1ULL)) continue;
                if (oriented && ((D.out[w] >> u) & 1ULL)) continue;
                D2.out[u] ^= (1ULL << v) | (1ULL << w);
                D2.in[v] ^= (1ULL << u);
                D2.in[w] |= (1ULL << u);
            } else if (op == 1 && du < 4) {
                int w = rng() % n;
                if (w == u || ((D.out[u] >> w) & 1ULL)) continue;
                if (oriented && ((D.out[w] >> u) & 1ULL)) continue;
                D2.add_arc(u, w);
            } else if (op == 2 && du > 1) {
                vector<int> outs;
                for (int j = 0; j < n; j++) if ((D.out[u] >> j) & 1ULL) outs.push_back(j);
                int v = outs[rng() % outs.size()];
                D2.out[u] ^= (1ULL << v);
                D2.in[v] ^= (1ULL << u);
            } else continue;
            if (!D2.is_sf_sinkfree_delta4(oriented)) continue;
            auto nxt = evaluate(D2, false);
            double nxt_obj = nxt.best_t1 * 100.0 + nxt.best_argmin_sd * 5.0;
            if (nxt_obj <= cur_obj || (double)(rng() % 10000) / 10000.0 < exp((cur_obj - nxt_obj) / temp)) {
                D = D2; cur = nxt; cur_obj = nxt_obj;
                if (cur.best_t1 < global_min_t1) {
                    global_min_t1 = cur.best_t1;
                    bestD = D;
                }
            }
        }
    }
    if (bestD.n > 0) {
        auto full = evaluate(bestD, true);
        cout << "SA ori=" << oriented << " n=" << n << ": min_t1=" << full.best_t1
             << " (t2_is=" << full.best_t2_is << ", t2_arc=" << full.best_t2_arc
             << ", argmin_sd=" << full.best_argmin_sd << ", min_sd=" << full.min_sd << ")\n";
        if (full.best_t1 < 0) {
            cout << "  CE FOUND! out=[";
            for (int i = 0; i < n; i++) cout << bestD.out[i] << (i + 1 < n ? "," : "");
            cout << "]\n";
        }
    }
}

int main() {
    test_structured();
    mt19937 rng(2026);
    cout << "=== SA on Sink-Free Delta^+ <= 4 ===\n";
    for (int ori : {1, 0}) {
        for (int n : {10, 12, 14, 16, 18, 20, 24}) {
            run_sa(ori == 1, n, 12, 8000, rng);
        }
    }
    return 0;
}
