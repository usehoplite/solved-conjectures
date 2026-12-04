#include <bits/stdc++.h>
using namespace std;

static inline void compute_npp_in(int n, const uint32_t* adj, uint32_t* in_adj, uint32_t* npp) {
    for (int i = 0; i < n; ++i) in_adj[i] = 0;
    for (int u = 0; u < n; ++u) {
        uint32_t a = adj[u];
        while (a) {
            int v = __builtin_ctz(a);
            in_adj[v] |= (1u << u);
            a &= a - 1;
        }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t m = (1u << u) | adj[u];
        uint32_t a = adj[u];
        while (a) {
            int v = __builtin_ctz(a);
            m |= adj[v];
            a &= a - 1;
        }
        npp[u] = m;
    }
}

static void enum_qks_rec(int idx, int n, uint32_t full, uint32_t cur, uint32_t blocked, uint32_t dom,
                         const uint32_t* adj_both, const uint32_t* npp, const uint32_t* suf_npp,
                         vector<uint32_t>& out, int limit = 2048) {
    if ((int)out.size() >= limit) return;
    if ((dom | suf_npp[idx]) != full) return;
    if (idx == n) {
        if (dom == full) out.push_back(cur);
        return;
    }
    if (!((blocked >> idx) & 1u)) {
        enum_qks_rec(idx + 1, n, full, cur | (1u << idx), blocked | adj_both[idx],
                     dom | npp[idx], adj_both, npp, suf_npp, out, limit);
    }
    enum_qks_rec(idx + 1, n, full, cur, blocked, dom, adj_both, npp, suf_npp, out, limit);
}

static vector<uint32_t> get_mcomp(int n, const uint32_t* adj) {
    uint32_t full = (1u << n) - 1;
    uint32_t in_adj[20], npp[20];
    compute_npp_in(n, adj, in_adj, npp);

    vector<uint32_t> res;
    res.reserve(64);
    uint32_t sub_adj[20], sub_in[20], sub_npp[20], sub_both[20], suf_npp[21];
    int verts[20];
    vector<uint32_t> sub_qks;

    for (int u = 0; u < n; ++u) {
        uint32_t M_mask = full ^ ((1u << u) | adj[u] | in_adj[u]);
        int k = 0;
        uint32_t tmp = M_mask;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            verts[k++] = v;
            tmp &= tmp - 1;
        }
        if (k == 0) {
            if (npp[u] == full) res.push_back(1u << u);
            continue;
        }
        for (int i = 0; i < k; ++i) {
            uint32_t m = 0;
            uint32_t av = adj[verts[i]];
            for (int j = 0; j < k; ++j) {
                if ((av >> verts[j]) & 1u) m |= (1u << j);
            }
            sub_adj[i] = m;
        }
        compute_npp_in(k, sub_adj, sub_in, sub_npp);
        for (int i = 0; i < k; ++i) sub_both[i] = (1u << i) | sub_adj[i] | sub_in[i];
        suf_npp[k] = 0;
        for (int i = k - 1; i >= 0; --i) suf_npp[i] = suf_npp[i + 1] | sub_npp[i];
        sub_qks.clear();
        enum_qks_rec(0, k, (1u << k) - 1, 0, 0, 0, sub_both, sub_npp, suf_npp, sub_qks, 1024);
        for (uint32_t sq : sub_qks) {
            uint32_t Q = (1u << u);
            uint32_t dom = npp[u];
            uint32_t t = sq;
            while (t) {
                int i = __builtin_ctz(t);
                int v = verts[i];
                Q |= (1u << v);
                dom |= npp[v];
                t &= t - 1;
            }
            if (dom == full) res.push_back(Q);
        }
    }
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    return res;
}

static double exact_wlqk_lp(int n, const uint32_t* adj, const vector<uint32_t>& mcomp, bool& has_kernel) {
    has_kernel = false;
    int m0 = (int)mcomp.size();
    if (m0 == 0) return 0.0;
    vector<uint32_t> cov;
    cov.reserve(m0);
    uint32_t full = (1u << n) - 1;
    uint32_t union_cov = 0;
    for (int j = 0; j < m0; ++j) {
        uint32_t Q = mcomp[j];
        uint32_t npQ = Q;
        uint32_t t = Q;
        while (t) {
            int u = __builtin_ctz(t);
            npQ |= adj[u];
            t &= t - 1;
        }
        if (npQ == full) { has_kernel = true; return 1.0; }
        cov.push_back(npQ);
        union_cov |= npQ;
    }
    if (union_cov != full) return 0.0;

    sort(cov.begin(), cov.end());
    cov.erase(unique(cov.begin(), cov.end()), cov.end());
    vector<uint32_t> max_cov;
    for (size_t i = 0; i < cov.size(); ++i) {
        bool dominated = false;
        for (size_t j = 0; j < cov.size(); ++j) {
            if (i != j && (cov[i] & cov[j]) == cov[i]) { dominated = true; break; }
        }
        if (!dominated) max_cov.push_back(cov[i]);
    }
    int m = (int)max_cov.size();
    if (m <= 1) return 0.0;

    const double EPS = 1e-11;
    vector<vector<double>> T(m + 1, vector<double>(n + 1, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) if ((max_cov[i] >> j) & 1u) T[i][j] = 1.0;
        T[i][n] = 1.0;
    }
    for (int j = 0; j < n; ++j) T[m][j] = -1.0;

    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r][c];
        for (int i = 0; i <= m; ++i) if (i != r) {
            double f = T[i][c];
            if (fabs(f) < 1e-15) continue;
            double fi = f * inv;
            for (int j = 0; j <= n; ++j) if (j != c) T[i][j] -= fi * T[r][j];
            T[i][c] = -fi;
        }
        for (int j = 0; j <= n; ++j) if (j != c) T[r][j] *= inv;
        T[r][c] = inv;
    };

    for (int iter = 0; iter < 500; ++iter) {
        int c = -1; double best = -EPS;
        for (int j = 0; j < n; ++j) if (T[m][j] < best) { best = T[m][j]; c = j; }
        if (c == -1) break;
        int r = -1; double min_ratio = 1e100;
        for (int i = 0; i < m; ++i) {
            if (T[i][c] > EPS) {
                double ratio = T[i][n] / T[i][c];
                if (ratio < min_ratio - 1e-12) { min_ratio = ratio; r = i; }
            }
        }
        if (r == -1) return 0.0;
        pivot(r, c);
    }
    double opt_sum = T[m][n];
    return (opt_sum <= 1e-12) ? 1.0 : 1.0 / opt_sum;
}

static bool is_source_free(int n, const uint32_t* adj) {
    uint32_t has_in = 0;
    for (int u = 0; u < n; ++u) has_in |= adj[u];
    return has_in == ((1u << n) - 1);
}

static bool is_girth4(int n, const uint32_t* adj) {
    // no digon and no directed 3-cycle
    for (int u = 0; u < n; ++u) {
        uint32_t a = adj[u];
        while (a) {
            int v = __builtin_ctz(a);
            if ((adj[v] >> u) & 1u) return false; // 2-cycle
            uint32_t b = adj[v];
            while (b) {
                int w = __builtin_ctz(b);
                if ((adj[w] >> u) & 1u) return false; // 3-cycle
                b &= b - 1;
            }
            a &= a - 1;
        }
    }
    return true;
}

int main() {
    mt19937 rng(2026);

    // 1. Hunt for minimal |M-Comp| among non-kernel digraphs (n=6..12, ori & dig)
    cout << "=== 1. Hunting small |M-Comp| (non-kernel) ===" << endl;
    for (int allow_dig = 0; allow_dig <= 1; ++allow_dig) {
        for (int n = 6; n <= 12; ++n) {
            int best_mc = 999;
            double best_val = 1.0;
            uint32_t best_adj[20] = {0};
            for (int r = 0; r < 30; ++r) {
                uint32_t adj[20] = {0};
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        int x = rng() % 3;
                        if (allow_dig) {
                            if (rng() % 3 == 0) adj[i] |= (1u << j);
                            if (rng() % 3 == 0) adj[j] |= (1u << i);
                        } else {
                            if (x == 0) adj[i] |= (1u << j);
                            else if (x == 1) adj[j] |= (1u << i);
                        }
                    }
                for (int v = 0; v < n; ++v) {
                    bool has = false;
                    for (int u = 0; u < n; ++u) if ((adj[u] >> v) & 1u) has = true;
                    if (!has) { int u = (v + 1) % n; adj[u] |= (1u << v); if (!allow_dig) adj[v] &= ~(1u << u); }
                }
                auto eval = [&](const uint32_t* a, int& mc_sz, double& val, bool& hk) -> double {
                    auto mc = get_mcomp(n, a);
                    mc_sz = (int)mc.size();
                    val = exact_wlqk_lp(n, a, mc, hk);
                    if (val < 0.499999) return -1000.0 + val;
                    if (hk) return 50.0 + mc_sz;
                    return (double)mc_sz + 2.0 * val;
                };
                int cmc; double cv; bool chk;
                double cobj = eval(adj, cmc, cv, chk);
                for (int s = 0; s < 800; ++s) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    uint32_t ou = adj[u], ov = adj[v];
                    if (!allow_dig) {
                        int mv = rng() % 3;
                        bool uv = (adj[u] >> v) & 1u, vu = (adj[v] >> u) & 1u;
                        if (mv == 0) { if (uv) adj[u] &= ~(1u << v); else { adj[u] |= (1u << v); adj[v] &= ~(1u << u); } }
                        else if (mv == 1) { if (vu) adj[v] &= ~(1u << u); else { adj[v] |= (1u << u); adj[u] &= ~(1u << v); } }
                        else { if (uv) { adj[u] &= ~(1u << v); adj[v] |= (1u << u); } else if (vu) { adj[v] &= ~(1u << u); adj[u] |= (1u << v); } else adj[u] |= (1u << v); }
                    } else adj[u] ^= (1u << v);
                    if (!is_source_free(n, adj)) { adj[u] = ou; adj[v] = ov; continue; }
                    int nmc; double nv; bool nhk;
                    double nobj = eval(adj, nmc, nv, nhk);
                    double temp = 0.5 * pow(0.02, (double)s / 800);
                    if (nobj <= cobj || ((rng() % 1000000) / 1000000.0 < exp((cobj - nobj) / temp))) {
                        cobj = nobj; cmc = nmc; cv = nv; chk = nhk;
                        if (!nhk && (nmc < best_mc || (nmc == best_mc && nv < best_val))) {
                            best_mc = nmc; best_val = nv;
                            memcpy(best_adj, adj, sizeof(adj));
                        }
                        if (nv < 0.499999) {
                            cout << "!!! CE FOUND! dig=" << allow_dig << " n=" << n << " val=" << nv << " |MC|=" << nmc << endl;
                            return 0;
                        }
                    } else { adj[u] = ou; adj[v] = ov; }
                }
            }
            cout << "dig=" << allow_dig << " n=" << n << " min_nonkernel_|MComp|=" << best_mc
                 << " val=" << fixed << setprecision(5) << best_val << " adj=[";
            for (int i = 0; i < n; ++i) cout << best_adj[i] << (i + 1 == n ? "" : ",");
            cout << "]" << endl;
        }
    }

    // 2. Z_k-symmetric digraphs (k=3,4,5, B=3,4,5, n<=16)
    cout << "=== 2. Z_k-symmetric digraphs ===" << endl;
    vector<pair<int,int>> zk_params = {{3,3},{3,4},{3,5},{4,3},{4,4},{5,3}};
    for (auto [K, B] : zk_params) {
        int n = K * B;
        double best_val = 1.0;
        int best_mc = 999;
        uint32_t best_adj[20] = {0};
        int evals = 0;
        for (int r = 0; r < 40; ++r) {
            // Represent by orbits: for (b1, b2, shift) where shift in 0..K-1
            // (b1, s) -> (b2, (s+shift)%K)
            uint32_t adj[20] = {0};
            auto set_orbit = [&](int b1, int b2, int sh, bool on) {
                for (int s = 0; s < K; ++s) {
                    int u = b1 * K + s;
                    int v = b2 * K + (s + sh) % K;
                    if (on) adj[u] |= (1u << v);
                    else adj[u] &= ~(1u << v);
                }
            };
            for (int b1 = 0; b1 < B; ++b1)
                for (int b2 = 0; b2 < B; ++b2)
                    for (int sh = 0; sh < K; ++sh) {
                        if (b1 == b2 && sh == 0) continue;
                        if (rng() % 3 == 0) {
                            // avoid digon for oriented if r < 25
                            if (r < 25 && ((adj[b2 * K + sh] >> (b1 * K)) & 1u)) continue;
                            set_orbit(b1, b2, sh, true);
                        }
                    }
            for (int b = 0; b < B; ++b) {
                bool has = false;
                for (int u = 0; u < n; ++u) if ((adj[u] >> (b * K)) & 1u) has = true;
                if (!has) set_orbit(b, b, 1, true);
            }
            bool hk;
            auto mc = get_mcomp(n, adj);
            double cv = exact_wlqk_lp(n, adj, mc, hk);
            evals++;
            for (int s = 0; s < 400; ++s) {
                int b1 = rng() % B, b2 = rng() % B, sh = rng() % K;
                if (b1 == b2 && sh == 0) continue;
                bool cur_on = (adj[b1 * K] >> (b2 * K + sh)) & 1u;
                uint32_t backup[20];
                memcpy(backup, adj, sizeof(adj));
                set_orbit(b1, b2, sh, !cur_on);
                if (!cur_on && r < 25) set_orbit(b2, b1, (K - sh) % K, false);
                if (!is_source_free(n, adj)) { memcpy(adj, backup, sizeof(adj)); continue; }
                auto nmc = get_mcomp(n, adj);
                double nv = exact_wlqk_lp(n, adj, nmc, hk);
                evals++;
                double temp = 0.05 * pow(0.02, (double)s / 400);
                if (nv <= cv || ((rng() % 1000000) / 1000000.0 < exp((cv - nv) / temp))) {
                    cv = nv;
                    if (nv < best_val) {
                        best_val = nv; best_mc = (int)nmc.size();
                        memcpy(best_adj, adj, sizeof(adj));
                        if (nv < 0.499999) {
                            cout << "!!! Z_k CE FOUND! K=" << K << " B=" << B << " val=" << nv << endl;
                            return 0;
                        }
                    }
                } else memcpy(adj, backup, sizeof(adj));
            }
        }
        cout << "Z_" << K << "x" << B << " (n=" << n << ") evals=" << evals << " best_val=" << fixed << setprecision(6)
             << best_val << " |MComp|=" << best_mc << endl;
    }

    // 3. High-girth (girth >= 4) source-free digraphs n=8..13
    cout << "=== 3. Girth >= 4 source-free digraphs ===" << endl;
    for (int n = 8; n <= 13; ++n) {
        double best_val = 1.0;
        int best_mc = 999, evals = 0;
        for (int r = 0; r < 20; ++r) {
            uint32_t adj[20] = {0};
            for (int i = 0; i < n; ++i) adj[i] = (1u << ((i + 1) % n)); // C_n has girth n >= 8
            bool hk;
            auto mc = get_mcomp(n, adj);
            double cv = exact_wlqk_lp(n, adj, mc, hk);
            evals++;
            for (int s = 0; s < 400; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                uint32_t ou = adj[u];
                adj[u] ^= (1u << v);
                if (!is_source_free(n, adj) || !is_girth4(n, adj)) { adj[u] = ou; continue; }
                auto nmc = get_mcomp(n, adj);
                double nv = exact_wlqk_lp(n, adj, nmc, hk);
                evals++;
                double temp = 0.05 * pow(0.02, (double)s / 400);
                if (nv <= cv || ((rng() % 1000000) / 1000000.0 < exp((cv - nv) / temp))) {
                    cv = nv;
                    if (nv < best_val) { best_val = nv; best_mc = (int)nmc.size(); }
                    if (nv < 0.499999) {
                        cout << "!!! GIRTH4 CE FOUND! n=" << n << " val=" << nv << endl;
                        return 0;
                    }
                } else adj[u] = ou;
            }
        }
        cout << "girth>=4 n=" << n << " evals=" << evals << " best_val=" << fixed << setprecision(6)
             << best_val << " |MComp|=" << best_mc << endl;
    }
    return 0;
}
