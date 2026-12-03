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

// For a TOURNAMENT, check if vertex v is in Q_maxAcyc(T)!
// Recall: v in Q_maxAcyc(T) iff there exists a transitive subtournament S' subset N^+(v)
// such that N^-(v) subset N^+(S') (i.e. union_{w in S'} out[w] covers in[v]).
// We can check this MUCH faster than enumerating all maximal transitive subtournaments!
bool has_dom_trans_dfs(const Digraph& T, uint32_t cand, uint32_t uncov) {
    if (uncov == 0) return true;
    if (cand == 0) return false;
    // Upper bound check: can all of cand together cover uncov?
    uint32_t can_cov = 0, tmp = cand;
    while (tmp) {
        int w = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        can_cov |= T.out[w];
    }
    if ((can_cov & uncov) != uncov) return false;

    // Branch on the next element of the transitive subtournament (in topological order!):
    // Wait: if we pick the FIRST element w of the remaining transitive set S',
    // every later element must be in cand & T.out[w]!
    // That avoids checking acyclicity completely and visits each transitive set ONCE!
    tmp = cand;
    while (tmp) {
        int w = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (has_dom_trans_dfs(T, cand & T.out[w], uncov & ~T.out[w])) return true;
    }
    return false;
}

bool is_in_Q_maxAcyc_tourn(const Digraph& T, int v) {
    return has_dom_trans_dfs(T, T.out[v], T.in[v]);
}

vector<int> get_Q_maxAcyc_tourn(const Digraph& T) {
    vector<int> res;
    for (int v = 0; v < T.n; ++v) {
        if (is_in_Q_maxAcyc_tourn(T, v)) res.push_back(v);
    }
    return res;
}

double solve_game_val(int n, const vector<uint32_t>& cov_masks, vector<double>* out_f = nullptr) {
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
    vector<double> f(n, 0.0);
    if (sumx > 1e-12) for (int j = 0; j < n; ++j) f[j] = x[j] / sumx;
    if (out_f) *out_f = f;
    double max_cov = 0.0;
    for (uint32_t mask : nd) {
        double s = 0;
        for (int j = 0; j < n; ++j) if ((mask >> j) & 1u) s += f[j];
        if (s > max_cov) max_cov = s;
    }
    return max_cov;
}

double eval_tourn_maxAcyc(const Digraph& T, vector<double>* out_f = nullptr) {
    auto Q = get_Q_maxAcyc_tourn(T);
    vector<uint32_t> cov;
    for (int v : Q) cov.push_back(T.out[v] | (1u << v));
    return solve_game_val(T.n, cov, out_f);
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
    cout << fixed << setprecision(6);
    mt19937 rng(777);

    // 1. Test Paley_7 + U construction:
    // A = Paley_7 (0..6). Find all 21 transitive triangles of Paley_7.
    Digraph P7 = paley(7);
    vector<uint32_t> tris;
    for (int a = 0; a < 7; ++a)
        for (int b = 0; b < 7; ++b) if (P7.has_arc(a, b))
            for (int c = 0; c < 7; ++c) if (P7.has_arc(a, c) && P7.has_arc(b, c))
                tris.push_back((1u<<a)|(1u<<b)|(1u<<c));
    cout << "Paley_7 has " << tris.size() << " transitive triangles.\n";

    // Try U of size 7, 14, 21 with random orientations on U, where each u in U beats a transitive triangle of A!
    for (int m : {7, 14, 21}) {
        int n = 7 + m;
        int min_A_in_Q = 7;
        double min_val = 1.0;
        for (int t = 0; t < (m == 21 ? 50 : 200); ++t) {
            Digraph T(n);
            for (int u = 0; u < 7; ++u)
                for (int v = 0; v < 7; ++v) if (P7.has_arc(u, v)) T.add_arc(u, v);
            for (int i = 0; i < m; ++i) {
                uint32_t tri = tris[i % 21];
                for (int a = 0; a < 7; ++a) {
                    if ((tri >> a) & 1u) T.add_arc(7 + i, a);
                    else T.add_arc(a, 7 + i);
                }
            }
            for (int i = 0; i < m; ++i)
                for (int j = i + 1; j < m; ++j) {
                    if (rng() & 1) T.add_arc(7 + i, 7 + j);
                    else T.add_arc(7 + j, 7 + i);
                }
            int A_in_Q = 0;
            for (int a = 0; a < 7; ++a) if (is_in_Q_maxAcyc_tourn(T, a)) A_in_Q++;
            if (A_in_Q < min_A_in_Q) min_A_in_Q = A_in_Q;
            if (A_in_Q == 0) {
                double v = eval_tourn_maxAcyc(T);
                if (v < min_val) min_val = v;
            }
        }
        cout << "Paley_7 + U(" << m << "): min |A cap Q_maxAcyc| = " << min_A_in_Q;
        if (min_A_in_Q == 0) cout << "  !!! COUNTEREXAMPLE val=" << min_val;
        cout << "\n";
    }

    // 2. Now run SA on U (m=14, 21) specifically minimizing |A cap Q_maxAcyc|!
    for (int m : {10, 14, 21}) {
        int n = 7 + m;
        Digraph T(n);
        for (int u = 0; u < 7; ++u)
            for (int v = 0; v < 7; ++v) if (P7.has_arc(u, v)) T.add_arc(u, v);
        for (int i = 0; i < m; ++i) {
            uint32_t tri = tris[i % 21];
            for (int a = 0; a < 7; ++a) {
                if ((tri >> a) & 1u) T.add_arc(7 + i, a);
                else T.add_arc(a, 7 + i);
            }
        }
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j)
                if (rng() & 1) T.add_arc(7 + i, 7 + j); else T.add_arc(7 + j, 7 + i);

        auto count_A = [&](const Digraph& G) {
            int c = 0;
            for (int a = 0; a < 7; ++a) if (is_in_Q_maxAcyc_tourn(G, a)) c++;
            return c;
        };
        int cur = count_A(T), best = cur;
        for (int st = 0; st < 2000 && best > 0; ++st) {
            int i = 7 + (rng() % m), j = 7 + (rng() % m);
            if (i == j) continue;
            Digraph T2 = T;
            if (T2.has_arc(i, j)) {
                T2.out[i] &= ~(1u << j); T2.in[j] &= ~(1u << i); T2.add_arc(j, i);
            } else {
                T2.out[j] &= ~(1u << i); T2.in[i] &= ~(1u << j); T2.add_arc(i, j);
            }
            int nxt = count_A(T2);
            if (nxt <= cur || (rng() % 100) < 5) {
                T = T2; cur = nxt;
                if (cur < best) best = cur;
            }
        }
        cout << "SA on Paley_7 + U(" << m << "): min |A cap Q_maxAcyc| = " << best << "\n";
    }

    // 3. Fast SA directly minimizing val(Q_maxAcyc(T)) on tournaments n = 10, 12, 14, 16, 18!
    for (int n : {10, 12, 14, 16}) {
        double gmin = 1.0;
        int restarts = (n <= 12 ? 10 : 5);
        int steps = (n <= 12 ? 1500 : (n == 14 ? 600 : 250));
        for (int rs = 0; rs < restarts; ++rs) {
            Digraph T(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (rng() & 1) T.add_arc(u, v); else T.add_arc(v, u);
            double cur = eval_tourn_maxAcyc(T);
            if (cur < gmin) gmin = cur;
            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph T2 = T;
                if (T2.has_arc(u, v)) {
                    T2.out[u] &= ~(1u << v); T2.in[v] &= ~(1u << u); T2.add_arc(v, u);
                } else {
                    T2.out[v] &= ~(1u << u); T2.in[u] &= ~(1u << v); T2.add_arc(u, v);
                }
                double nxt = eval_tourn_maxAcyc(T2);
                double temp = 0.03 * (1.0 - (double)st / steps) + 1e-4;
                if (nxt < cur || ((double)(rng()%10000)/10000.0) < exp((cur - nxt)/temp)) {
                    T = T2; cur = nxt;
                    if (cur < gmin) gmin = cur;
                }
            }
        }
        cout << "Fast SA-Tourn n=" << n << ": min val(Q_maxAcyc)=" << gmin << "\n";
    }
    return 0;
}
