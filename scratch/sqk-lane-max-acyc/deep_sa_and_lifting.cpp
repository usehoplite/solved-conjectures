#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sources = 0, tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        if (!sources) return false;
        rem &= ~sources;
    }
    return true;
}

uint32_t dag_kernel(const Digraph& D, uint32_t S) {
    uint32_t rem = S, K = 0;
    while (rem) {
        uint32_t sources = 0, tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        K |= sources;
        uint32_t dom = sources;
        tmp = sources;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; dom |= D.out[v]; }
        rem &= ~dom;
    }
    return K;
}

void enum_max_acyc_sets(const Digraph& D, uint32_t S, uint32_t cand, uint32_t excl, vector<uint32_t>& out_sets) {
    uint32_t valid_cand = 0, tmp = cand;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (is_acyclic(D, S | (1u << v))) valid_cand |= (1u << v);
    }
    if (!valid_cand) {
        uint32_t t2 = excl;
        while (t2) {
            int v = __builtin_ctz(t2); t2 &= t2 - 1;
            if (is_acyclic(D, S | (1u << v))) return;
        }
        out_sets.push_back(S);
        return;
    }
    uint32_t cur_cand = valid_cand, cur_excl = excl;
    while (cur_cand) {
        int v = __builtin_ctz(cur_cand); cur_cand &= cur_cand - 1;
        enum_max_acyc_sets(D, S | (1u << v), cur_cand, cur_excl, out_sets);
        cur_excl |= (1u << v);
    }
}

uint32_t closed_out(const Digraph& D, uint32_t K) {
    uint32_t res = K, tmp = K;
    while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= D.out[v]; }
    return res;
}

double solve_game_val(int n, const vector<uint32_t>& cov_masks) {
    vector<uint32_t> masks = cov_masks;
    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    vector<uint32_t> nd;
    for (size_t i = 0; i < masks.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < masks.size(); ++j)
            if (i != j && (masks[i] & masks[j]) == masks[i]) { dom = true; break; }
        if (!dom) nd.push_back(masks[i]);
    }
    int m = (int)nd.size();
    vector<vector<double>> T(m + 1, vector<double>(n + 1, 0.0));
    vector<int> B(m), N(n);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) if ((nd[i] >> j) & 1u) T[i][j] = 1.0;
        T[i][n] = 1.0; B[i] = n + i;
    }
    for (int j = 0; j < n; ++j) { T[m][j] = -1.0; N[j] = j; }
    auto pivot = [&](int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i <= m; ++i) if (i != r) {
            double f = T[i][s] * inv;
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= n; ++j) if (j != s) T[i][j] -= f * T[r][j];
        }
        for (int j = 0; j <= n; ++j) if (j != s) T[r][j] *= inv;
        for (int i = 0; i <= m; ++i) if (i != r) T[i][s] *= -inv;
        T[r][s] = inv;
        swap(B[r], N[s]);
    };
    for (int it = 0; it < 50000; ++it) {
        int s = -1;
        for (int j = 0; j < n; ++j) if (T[m][j] < -1e-11 && (s == -1 || N[j] < N[s])) s = j;
        if (s == -1) break;
        int r = -1; double best = 1e100;
        for (int i = 0; i < m; ++i) if (T[i][s] > 1e-11) {
            double ratio = T[i][n] / T[i][s];
            if (ratio < best - 1e-12 || (fabs(ratio - best) <= 1e-12 && (r == -1 || B[i] < B[r]))) {
                best = ratio; r = i;
            }
        }
        if (r == -1) break;
        pivot(r, s);
    }
    vector<double> x(n, 0.0);
    for (int i = 0; i < m; ++i) if (B[i] < n) x[B[i]] = max(0.0, T[i][n]);
    double sumx = 0; for (double v : x) sumx += v;
    double max_cov = 0.0;
    for (uint32_t mask : nd) {
        double s = 0;
        for (int j = 0; j < n; ++j) if ((mask >> j) & 1u) s += x[j] / sumx;
        if (s > max_cov) max_cov = s;
    }
    return max_cov;
}

double eval_maxAcyc(const Digraph& D) {
    vector<uint32_t> sets;
    enum_max_acyc_sets(D, 0, (1u << D.n) - 1, 0, sets);
    vector<uint32_t> cov;
    cov.reserve(sets.size());
    for (uint32_t S : sets) cov.push_back(closed_out(D, dag_kernel(D, S)));
    return solve_game_val(D.n, cov);
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(88888);

    // 1. Deeper SA on Oriented and General digraphs (n = 8, 9, 10)
    for (int kind = 0; kind < 2; ++kind) { // 0=oriented, 1=general
        for (int n : {8, 9, 10}) {
            double gmin = 1.0;
            int restarts = (n <= 9 ? 10 : 5);
            int steps = (n == 8 ? 1000 : (n == 9 ? 500 : 200));
            for (int rs = 0; rs < restarts; ++rs) {
                Digraph D(n);
                // Start near dense/tournament-like or medium density
                double p = (rs % 2 == 0) ? 0.8 : 0.5;
                if (kind == 0) {
                    for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
                        double r = (double)(rng()%10000)/10000.0;
                        if (r < p/2) D.add_arc(u, v); else if (r < p) D.add_arc(v, u);
                    }
                } else {
                    for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (u != v) {
                        if ((double)(rng()%10000)/10000.0 < p/2) D.add_arc(u, v);
                    }
                }
                double cur = eval_maxAcyc(D);
                if (cur < gmin) gmin = cur;
                for (int st = 0; st < steps; ++st) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (kind == 0) {
                        int r = rng() % 3;
                        D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u);
                        D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v);
                        if (r == 0) D2.add_arc(u, v); else if (r == 1) D2.add_arc(v, u);
                    } else {
                        if (D2.has_arc(u, v)) { D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u); }
                        else D2.add_arc(u, v);
                    }
                    double nxt = eval_maxAcyc(D2);
                    double temp = 0.04 * (1.0 - (double)st / steps) + 1e-4;
                    if (nxt < cur || ((double)(rng()%10000)/10000.0) < exp((cur - nxt)/temp)) {
                        D = D2; cur = nxt;
                        if (cur < gmin) gmin = cur;
                    }
                }
            }
            cout << "Deep SA " << (kind == 0 ? "Oriented" : "General ") << " n=" << n
                 << ": min val(Q_maxAcyc)=" << gmin << "\n";
        }
    }

    // 2. Test Vertex-Deletion Lifting Q_maxAcyc(D - v) -> Q_maxAcyc(D)
    // Question: For a digraph D and vertex v, let F_v(D) = { K(lift_v(S')) : S' max acyc in D-v } subset Q_maxAcyc(D).
    // Does val(F_v(D)) >= 1/2 for EVERY v? Or at least for SOME v?
    // And even stronger: if we fix v and take the union over ALL S' max acyc in D-v, how does val(F_v(D)) compare to 1/2?
    for (int kind = 0; kind < 3; ++kind) {
        double min_over_all_v = 1.0;
        double min_of_max_v = 1.0;
        int fail_some_v = 0, fail_all_v = 0;
        int total = 400;
        for (int t = 0; t < total; ++t) {
            int n = 6 + (t % 3); // n=6,7,8
            Digraph D(n);
            if (kind == 0) {
                for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            } else if (kind == 1) {
                double p = 0.3 + 0.6 * ((double)(rng()%1000)/1000.0);
                for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
                    double r = (double)(rng()%10000)/10000.0;
                    if (r < p/2) D.add_arc(u, v); else if (r < p) D.add_arc(v, u);
                }
            } else {
                double p = 0.3 + 0.5 * ((double)(rng()%1000)/1000.0);
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (u != v)
                    if ((double)(rng()%10000)/10000.0 < p) D.add_arc(u, v);
            }
            double best_v_val = 0.0;
            for (int v = 0; v < n; ++v) {
                uint32_t mask_minus_v = ((1u << n) - 1) ^ (1u << v);
                vector<uint32_t> sets_v;
                enum_max_acyc_sets(D, 0, mask_minus_v, 0, sets_v);
                vector<uint32_t> cov;
                for (uint32_t Sp : sets_v) {
                    uint32_t lifted = is_acyclic(D, Sp | (1u << v)) ? (Sp | (1u << v)) : Sp;
                    cov.push_back(closed_out(D, dag_kernel(D, lifted)));
                }
                double val = solve_game_val(n, cov);
                if (val < min_over_all_v) min_over_all_v = val;
                if (val < 0.5 - 1e-7) fail_some_v++;
                if (val > best_v_val) best_v_val = val;
            }
            if (best_v_val < min_of_max_v) min_of_max_v = best_v_val;
            if (best_v_val < 0.5 - 1e-7) fail_all_v++;
        }
        const char* kname = (kind == 0 ? "Tourn" : (kind == 1 ? "Orien" : "Gener"));
        cout << "Lift_v(Q_maxAcyc(D-v)) " << kname << " (n=6..8, 400): "
             << "min_all_v=" << min_over_all_v << " (fails=" << fail_some_v << "), "
             << "min_best_v=" << min_of_max_v << " (fails=" << fail_all_v << ")\n";
    }
    return 0;
}
