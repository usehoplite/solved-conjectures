#include <bits/stdc++.h>
using namespace std;

// Fast bitmask digraph (n <= 30)
struct Digraph {
    int n;
    vector<uint32_t> out; // out[v] = bitmask of N^+(v)
    vector<uint32_t> in;  // in[v]  = bitmask of N^-(v)
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
};

// Check if induced subgraph D[mask] is acyclic (Kahn's algorithm with bitmasks)
bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sources = 0;
        uint32_t tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        if (sources == 0) return false;
        rem &= ~sources;
    }
    return true;
}

// Compute unique 1-kernel K(S) of acyclic induced subgraph D[S]
uint32_t dag_kernel(const Digraph& D, uint32_t S) {
    uint32_t rem = S;
    uint32_t K = 0;
    while (rem) {
        uint32_t sources = 0;
        uint32_t tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        K |= sources;
        uint32_t dom = sources;
        tmp = sources;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            dom |= D.out[v];
        }
        rem &= ~dom;
    }
    return K;
}

void enum_max_acyc_dfs(const Digraph& D, uint32_t S, uint32_t cand, uint32_t excl, vector<uint32_t>& kernels) {
    uint32_t valid_cand = 0;
    uint32_t tmp = cand;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (is_acyclic(D, S | (1u << v))) valid_cand |= (1u << v);
    }
    if (valid_cand == 0) {
        uint32_t t2 = excl;
        while (t2) {
            int v = __builtin_ctz(t2);
            t2 &= t2 - 1;
            if (is_acyclic(D, S | (1u << v))) return; // not maximal
        }
        kernels.push_back(dag_kernel(D, S));
        return;
    }
    uint32_t cur_cand = valid_cand;
    uint32_t cur_excl = excl;
    while (cur_cand) {
        int v = __builtin_ctz(cur_cand);
        cur_cand &= cur_cand - 1;
        enum_max_acyc_dfs(D, S | (1u << v), cur_cand, cur_excl, kernels);
        cur_excl |= (1u << v);
    }
}

vector<uint32_t> get_Q_maxAcyc(const Digraph& D) {
    vector<uint32_t> kernels;
    uint32_t all = (1u << D.n) - 1;
    enum_max_acyc_dfs(D, 0, all, 0, kernels);
    sort(kernels.begin(), kernels.end());
    kernels.erase(unique(kernels.begin(), kernels.end()), kernels.end());
    return kernels;
}

uint32_t closed_out(const Digraph& D, uint32_t K) {
    uint32_t res = K;
    uint32_t tmp = K;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        res |= D.out[v];
    }
    return res;
}

struct LPResult {
    double val;
    vector<double> f;
};

LPResult solve_game_val(int n, const vector<uint32_t>& cov_masks) {
    vector<uint32_t> masks = cov_masks;
    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    vector<uint32_t> nd;
    for (size_t i = 0; i < masks.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < masks.size(); ++j) {
            if (i != j && (masks[i] & masks[j]) == masks[i]) {
                dom = true;
                break;
            }
        }
        if (!dom) nd.push_back(masks[i]);
    }
    int m = (int)nd.size();
    vector<vector<double>> T(m + 1, vector<double>(n + 1, 0.0));
    vector<int> B(m), N(n);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            if ((nd[i] >> j) & 1u) T[i][j] = 1.0;
        }
        T[i][n] = 1.0;
        B[i] = n + i;
    }
    for (int j = 0; j < n; ++j) {
        T[m][j] = -1.0;
        N[j] = j;
    }
    T[m][n] = 0.0;

    auto pivot = [&](int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i <= m; ++i) if (i != r) {
            double factor = T[i][s] * inv;
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= n; ++j) if (j != s) {
                T[i][j] -= factor * T[r][j];
            }
        }
        for (int j = 0; j <= n; ++j) if (j != s) T[r][j] *= inv;
        for (int i = 0; i <= m; ++i) if (i != r) T[i][s] *= -inv;
        T[r][s] = inv;
        swap(B[r], N[s]);
    };

    int iters = 0;
    while (iters < 50000) {
        iters++;
        int s = -1;
        for (int j = 0; j < n; ++j) {
            if (T[m][j] < -1e-11) {
                if (s == -1 || N[j] < N[s]) s = j;
            }
        }
        if (s == -1) break;
        int r = -1;
        double best = 1e100;
        for (int i = 0; i < m; ++i) {
            if (T[i][s] > 1e-11) {
                double ratio = T[i][n] / T[i][s];
                if (ratio < best - 1e-12 || (fabs(ratio - best) <= 1e-12 && (r == -1 || B[i] < B[r]))) {
                    best = ratio;
                    r = i;
                }
            }
        }
        if (r == -1) break;
        pivot(r, s);
    }

    vector<double> x(n, 0.0);
    for (int i = 0; i < m; ++i) {
        if (B[i] < n) x[B[i]] = max(0.0, T[i][n]);
    }
    double sumx = 0;
    for (double v : x) sumx += v;
    vector<double> f(n, 0.0);
    if (sumx > 1e-12) {
        for (int j = 0; j < n; ++j) f[j] = x[j] / sumx;
    }
    double max_cov = 0.0;
    for (uint32_t mask : nd) {
        double s = 0;
        for (int j = 0; j < n; ++j) if ((mask >> j) & 1u) s += f[j];
        if (s > max_cov) max_cov = s;
    }
    return {max_cov, f};
}

double eval_maxAcyc(const Digraph& D, LPResult* out_lp = nullptr) {
    auto K = get_Q_maxAcyc(D);
    vector<uint32_t> cov;
    cov.reserve(K.size());
    for (uint32_t k : K) cov.push_back(closed_out(D, k));
    auto res = solve_game_val(D.n, cov);
    if (out_lp) *out_lp = res;
    return res.val;
}

Digraph paley(int p) {
    Digraph D(p);
    vector<bool> qr(p, false);
    for (int x = 1; x < p; ++x) qr[(x * x) % p] = true;
    for (int u = 0; u < p; ++u)
        for (int v = 0; v < p; ++v)
            if (u != v && qr[(v - u + p) % p]) D.add_arc(u, v);
    return D;
}

int main() {
    mt19937 rng(42);

    // 1. Test Paley_7, Paley_11, and our missing-king T_7
    {
        auto P7 = paley(7);
        auto K7 = get_Q_maxAcyc(P7);
        cout << "Paley_7: |Q_maxAcyc|=" << K7.size() << " val=" << fixed << setprecision(6) << eval_maxAcyc(P7) << "\n";

        auto P11 = paley(11);
        auto K11 = get_Q_maxAcyc(P11);
        cout << "Paley_11: |Q_maxAcyc|=" << K11.size() << " val=" << eval_maxAcyc(P11) << "\n";

        // Missing-king T_7: 0=v, 1..3=a,b,c, 4..6=ua,ub,uc
        Digraph T7(7);
        for (int i = 1; i <= 3; ++i) T7.add_arc(0, i);
        for (int i = 4; i <= 6; ++i) T7.add_arc(i, 0);
        T7.add_arc(1, 2); T7.add_arc(2, 3); T7.add_arc(3, 1);
        T7.add_arc(4, 5); T7.add_arc(5, 6); T7.add_arc(6, 4);
        for (int i = 0; i < 3; ++i) {
            T7.add_arc(1 + i, 4 + i);
            T7.add_arc(4 + i, 1 + (i + 1) % 3);
            T7.add_arc(4 + i, 1 + (i + 2) % 3);
        }
        auto KT7 = get_Q_maxAcyc(T7);
        cout << "Missing-king T_7: |Q_maxAcyc|=" << KT7.size() << " (contains v=0? "
             << (find(KT7.begin(), KT7.end(), 1u) != KT7.end()) << ") val=" << eval_maxAcyc(T7) << "\n";
    }

    // 2. Test random tournaments n=7..12
    for (int n : {7, 8, 9, 10, 11, 12}) {
        int trials = (n <= 9 ? 500 : (n <= 11 ? 200 : 80));
        double minv = 1.0;
        int missing_king_cnt = 0;
        for (int t = 0; t < trials; ++t) {
            Digraph T(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (rng() & 1) T.add_arc(u, v); else T.add_arc(v, u);
                }
            auto K = get_Q_maxAcyc(T);
            int kings = 0;
            uint32_t all = (1u << n) - 1;
            for (int v = 0; v < n; ++v) {
                uint32_t reach = closed_out(T, closed_out(T, 1u << v));
                if (reach == all) kings++;
            }
            if ((int)K.size() < kings) missing_king_cnt++;
            double val = eval_maxAcyc(T);
            if (val < minv) minv = val;
        }
        cout << "Random tournaments n=" << n << " (" << trials << "): min val=" << minv
             << ", #with missing kings=" << missing_king_cnt << "\n";
    }

    // 3. Test random oriented graphs and general digraphs (with 2-cycles) n=6..10
    for (int mode = 0; mode < 2; ++mode) {
        for (int n : {6, 7, 8, 9, 10}) {
            int trials = (n <= 8 ? 500 : (n == 9 ? 300 : 150));
            double minv = 1.0;
            for (int t = 0; t < trials; ++t) {
                Digraph D(n);
                double p = 0.2 + 0.6 * ((double)(rng() % 1000) / 1000.0);
                if (mode == 0) {
                    for (int u = 0; u < n; ++u)
                        for (int v = u + 1; v < n; ++v) {
                            double r = (double)(rng() % 10000) / 10000.0;
                            if (r < p / 2) D.add_arc(u, v);
                            else if (r < p) D.add_arc(v, u);
                        }
                } else {
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v) if (u != v) {
                            double r = (double)(rng() % 10000) / 10000.0;
                            if (r < p) D.add_arc(u, v);
                        }
                }
                double val = eval_maxAcyc(D);
                if (val < minv) minv = val;
            }
            cout << (mode == 0 ? "Oriented" : "General ") << " n=" << n << " (" << trials
                 << "): min val=" << minv << "\n";
        }
    }

    // 4. Simulated Annealing directly minimizing val(Q_maxAcyc(D))
    for (int kind = 0; kind < 3; ++kind) { // 0=tournament, 1=oriented, 2=general
        for (int n : {7, 8, 9, 10, 11}) {
            if (kind != 0 && n == 11) continue;
            double global_min = 1.0;
            Digraph global_best;
            LPResult global_lp;
            int restarts = (n <= 9 ? 8 : 4);
            int steps = (n <= 8 ? 600 : (n == 9 ? 300 : 150));
            for (int rs = 0; rs < restarts; ++rs) {
                Digraph D(n);
                if (kind == 0) {
                    for (int u = 0; u < n; ++u)
                        for (int v = u + 1; v < n; ++v)
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                } else if (kind == 1) {
                    for (int u = 0; u < n; ++u)
                        for (int v = u + 1; v < n; ++v) {
                            int r = rng() % 3;
                            if (r == 0) D.add_arc(u, v);
                            else if (r == 1) D.add_arc(v, u);
                        }
                } else {
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if (u != v && (rng() % 2 == 0)) D.add_arc(u, v);
                }
                LPResult cur_lp;
                double cur = eval_maxAcyc(D, &cur_lp);
                if (cur < global_min) { global_min = cur; global_best = D; global_lp = cur_lp; }
                for (int st = 0; st < steps; ++st) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (kind == 0) {
                        if (D2.has_arc(u, v)) {
                            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                            D2.add_arc(v, u);
                        } else {
                            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                            D2.add_arc(u, v);
                        }
                    } else if (kind == 1) {
                        int r = rng() % 3;
                        D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                        D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                        if (r == 0) D2.add_arc(u, v);
                        else if (r == 1) D2.add_arc(v, u);
                    } else {
                        if (D2.has_arc(u, v)) {
                            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                        } else {
                            D2.add_arc(u, v);
                        }
                    }
                    LPResult lp2;
                    double nxt = eval_maxAcyc(D2, &lp2);
                    double temp = 0.05 * (1.0 - (double)st / steps) + 1e-4;
                    if (nxt < cur || ((double)(rng() % 10000) / 10000.0) < exp((cur - nxt) / temp)) {
                        D = D2; cur = nxt; cur_lp = lp2;
                        if (cur < global_min) { global_min = cur; global_best = D; global_lp = cur_lp; }
                    }
                }
            }
            const char* kname = (kind == 0 ? "SA-Tourn" : (kind == 1 ? "SA-Orien" : "SA-Gener"));
            cout << kname << " n=" << n << ": min val=" << global_min;
            if (global_min < 0.5 - 1e-7) {
                cout << "  <--- COUNTEREXAMPLE FOUND!!";
            }
            cout << "\n";
            if (global_min < 0.5 - 1e-7) {
                cout << "  Edges: ";
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (global_best.has_arc(u, v)) cout << u << "->" << v << " ";
                cout << "\n  f: ";
                for (int u = 0; u < n; ++u) cout << global_lp.f[u] << " ";
                cout << "\n";
            }
        }
    }
    return 0;
}
