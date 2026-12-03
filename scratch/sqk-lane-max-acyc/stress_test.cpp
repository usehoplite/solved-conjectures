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
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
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
    uint32_t valid_cand = 0, tmp = cand;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (is_acyclic(D, S | (1u << v))) valid_cand |= (1u << v);
    }
    if (!valid_cand) {
        uint32_t t2 = excl;
        while (t2) {
            int v = __builtin_ctz(t2);
            t2 &= t2 - 1;
            if (is_acyclic(D, S | (1u << v))) return;
        }
        kernels.push_back(dag_kernel(D, S));
        return;
    }
    uint32_t cur_cand = valid_cand, cur_excl = excl;
    while (cur_cand) {
        int v = __builtin_ctz(cur_cand);
        cur_cand &= cur_cand - 1;
        enum_max_acyc_dfs(D, S | (1u << v), cur_cand, cur_excl, kernels);
        cur_excl |= (1u << v);
    }
}

vector<uint32_t> get_Q_maxAcyc(const Digraph& D) {
    vector<uint32_t> kernels;
    enum_max_acyc_dfs(D, 0, (1u << D.n) - 1, 0, kernels);
    sort(kernels.begin(), kernels.end());
    kernels.erase(unique(kernels.begin(), kernels.end()), kernels.end());
    return kernels;
}

uint32_t closed_out(const Digraph& D, uint32_t K) {
    uint32_t res = K, tmp = K;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        res |= D.out[v];
    }
    return res;
}

// Enumerate ALL quasi-kernels of D (for small n <= 14)
void enum_all_qk_dfs(const Digraph& D, int idx, uint32_t K, uint32_t forbidden, vector<uint32_t>& out_qks) {
    if (idx == D.n) {
        uint32_t all = (1u << D.n) - 1;
        uint32_t c1 = closed_out(D, K);
        if (closed_out(D, c1) == all) out_qks.push_back(K);
        return;
    }
    enum_all_qk_dfs(D, idx + 1, K, forbidden, out_qks);
    if (!((forbidden >> idx) & 1u)) {
        enum_all_qk_dfs(D, idx + 1, K | (1u << idx), forbidden | D.out[idx] | D.in[idx] | (1u << idx), out_qks);
    }
}

vector<uint32_t> get_all_Q(const Digraph& D) {
    vector<uint32_t> qks;
    enum_all_qk_dfs(D, 0, 0, 0, qks);
    return qks;
}

double solve_game_val(int n, const vector<uint32_t>& cov_masks) {
    vector<uint32_t> masks = cov_masks;
    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    vector<uint32_t> nd;
    for (size_t i = 0; i < masks.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < masks.size(); ++j) {
            if (i != j && (masks[i] & masks[j]) == masks[i]) { dom = true; break; }
        }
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

double eval_family(const Digraph& D, const vector<uint32_t>& fam) {
    vector<uint32_t> cov;
    cov.reserve(fam.size());
    for (uint32_t k : fam) cov.push_back(closed_out(D, k));
    return solve_game_val(D.n, cov);
}

Digraph circulant(int n, const vector<int>& S) {
    Digraph D(n);
    for (int u = 0; u < n; ++u) for (int s : S) D.add_arc(u, (u + s) % n);
    return D;
}

Digraph lex_prod(const Digraph& A, const Digraph& B) {
    Digraph D(A.n * B.n);
    for (int i = 0; i < A.n; ++i)
        for (int j = 0; j < A.n; ++j)
            for (int x = 0; x < B.n; ++x)
                for (int y = 0; y < B.n; ++y) {
                    if (i == j && B.has_arc(x, y)) D.add_arc(i * B.n + x, j * B.n + y);
                    if (i != j && A.has_arc(i, j)) D.add_arc(i * B.n + x, j * B.n + y);
                }
    return D;
}

int main() {
    cout << fixed << setprecision(6);

    // 1. ALL 32,768 labeled tournaments on n=6
    {
        int n = 6;
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) pairs.push_back({u,v});
        double minv = 1.0, max_gap = 0.0;
        int missing_kings = 0, gap_cnt = 0;
        for (int mask = 0; mask < (1 << 15); ++mask) {
            Digraph T(n);
            for (int e = 0; e < 15; ++e) {
                if ((mask >> e) & 1) T.add_arc(pairs[e].first, pairs[e].second);
                else T.add_arc(pairs[e].second, pairs[e].first);
            }
            auto Kma = get_Q_maxAcyc(T);
            auto Kall = get_all_Q(T);
            if (Kma.size() < Kall.size()) missing_kings++;
            double vma = eval_family(T, Kma);
            double vall = eval_family(T, Kall);
            if (vma < minv) minv = vma;
            if (vall - vma > 1e-7) {
                gap_cnt++;
                if (vall - vma > max_gap) max_gap = vall - vma;
            }
        }
        cout << "ALL n=6 tournaments (32768): min val(Q_maxAcyc)=" << minv
             << ", #missing_kings=" << missing_kings
             << ", #strict_gap=" << gap_cnt << ", max_gap=" << max_gap << "\n";
    }

    // 2. Structured circulants and blow-ups
    vector<pair<string, Digraph>> structured = {
        {"C9(1,4)", circulant(9, {1,4})},
        {"C10(2,7)", circulant(10, {2,7})},
        {"C11(1,3,4,5)", circulant(11, {1,3,4,5})},
        {"C11(1,2,3,4,5)", circulant(11, {1,2,3,4,5})},
        {"C13(1,2,4,5,7,10)", circulant(13, {1,2,4,5,7,10})},
        {"C15(1,2,4,8)", circulant(15, {1,2,4,8})},
        {"C3[C3]", lex_prod(circulant(3, {1}), circulant(3, {1}))},
        {"C3[K3<->]", lex_prod(circulant(3, {1}), circulant(3, {1,2}))},
        {"C3[I3]", lex_prod(circulant(3, {1}), Digraph(3))},
        {"C5[C3]", lex_prod(circulant(5, {1,2}), circulant(3, {1}))},
    };
    for (auto& [name, D] : structured) {
        auto Kma = get_Q_maxAcyc(D);
        double vma = eval_family(D, Kma);
        double vall = -1;
        size_t qall = 0;
        if (D.n <= 13) {
            auto Kall = get_all_Q(D);
            qall = Kall.size();
            vall = eval_family(D, Kall);
        }
        cout << name << " (n=" << D.n << "): |Q_maxAcyc|=" << Kma.size()
             << " val_maxAcyc=" << vma;
        if (vall >= 0) cout << " |Q|=" << qall << " val_Q=" << vall << " gap=" << (vall - vma);
        cout << "\n";
    }

    // 3. Compare val(Q_maxAcyc) vs val(Q) on 2000 random digraphs (n=7,8,9) to see if strict gap ever occurs!
    mt19937 rng(12345);
    for (int kind = 0; kind < 3; ++kind) {
        double max_gap = 0.0, min_vma = 1.0;
        int gap_cnt = 0;
        for (int t = 0; t < 600; ++t) {
            int n = 7 + (t % 3);
            Digraph D(n);
            if (kind == 0) {
                for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            } else if (kind == 1) {
                double p = 0.25 + 0.6 * ((double)(rng()%1000)/1000.0);
                for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
                    double r = (double)(rng()%10000)/10000.0;
                    if (r < p/2) D.add_arc(u, v); else if (r < p) D.add_arc(v, u);
                }
            } else {
                double p = 0.25 + 0.6 * ((double)(rng()%1000)/1000.0);
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (u != v) {
                    if ((double)(rng()%10000)/10000.0 < p) D.add_arc(u, v);
                }
            }
            auto Kma = get_Q_maxAcyc(D);
            auto Kall = get_all_Q(D);
            double vma = eval_family(D, Kma);
            double vall = eval_family(D, Kall);
            if (vma < min_vma) min_vma = vma;
            if (vall - vma > 1e-7) {
                gap_cnt++;
                if (vall - vma > max_gap) max_gap = vall - vma;
            }
        }
        const char* kname = (kind == 0 ? "RandTourn" : (kind == 1 ? "RandOrien" : "RandGener"));
        cout << kname << " n=7..9 (600): min_vma=" << min_vma << " #strict_gap=" << gap_cnt << " max_gap=" << max_gap << "\n";
    }
    return 0;
}
