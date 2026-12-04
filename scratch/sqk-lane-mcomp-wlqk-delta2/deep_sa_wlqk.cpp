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

// Exact Simplex for: minimize t = sum_{v=0}^{n-1} x_v
// subject to: sum_{v in cov[j]} x_v <= 1 for all j, x_v >= 0.
// Wait: we want max_{w in Delta} min? No:
// min_{w in Delta(V)} max_j sum_{v in cov[j]} w_v
// Let x_v = w_v / t (t > 0). Then sum_v x_v = 1/t, and sum_{v in cov[j]} x_v <= 1 for all j!
// So MAXIMIZE sum_v x_v subject to A x <= 1, x >= 0!
// Then optimal value of WLQK is t = 1 / (max sum_v x_v)!
// Since 0 <= x is feasible and all RHS = 1 >= 0, this is standard Phase-2 Simplex directly!
static double exact_wlqk_lp(int n, const uint32_t* adj, const vector<uint32_t>& mcomp, int& min_cov_cnt, int& unique_cov_cnt) {
    int m0 = (int)mcomp.size();
    if (m0 == 0) { min_cov_cnt = 0; unique_cov_cnt = 0; return 0.0; }
    vector<uint32_t> cov;
    cov.reserve(m0);
    uint32_t full = (1u << n) - 1;
    int cnt[20] = {0};
    for (int j = 0; j < m0; ++j) {
        uint32_t Q = mcomp[j];
        uint32_t npQ = Q;
        uint32_t t = Q;
        while (t) {
            int u = __builtin_ctz(t);
            npQ |= adj[u];
            t &= t - 1;
        }
        if (npQ == full) {
            // 1-dominating kernel! WLQK = 1.0 immediately!
            // Still compute min_cov_cnt for diagnostics if needed
            min_cov_cnt = 1;
            unique_cov_cnt = m0;
            return 1.0;
        }
        cov.push_back(npQ);
        for (int v = 0; v < n; ++v) if ((npQ >> v) & 1u) cnt[v]++;
    }
    min_cov_cnt = m0;
    for (int v = 0; v < n; ++v) min_cov_cnt = min(min_cov_cnt, cnt[v]);
    if (min_cov_cnt == 0) { unique_cov_cnt = (int)cov.size(); return 0.0; }

    // Deduplicate and remove dominated constraints (if cov[a] <= cov[b], constraint a is redundant!)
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
    unique_cov_cnt = m;
    if (m == 1) return 0.0; // since none is full, m=1 means some vertex uncovered (already caught above)

    // Simplex tableau: m rows + 1 objective row, n cols + 1 RHS col
    // Standard form: maximize c^T x s.t. A x <= b (b=1), x >= 0.
    // Use compact tableau of size (m+1) x (n+1) with basis tracking (nonbasic cols = n)
    const double EPS = 1e-11;
    vector<vector<double>> T(m + 1, vector<double>(n + 1, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            if ((max_cov[i] >> j) & 1u) T[i][j] = 1.0;
        }
        T[i][n] = 1.0;
    }
    for (int j = 0; j < n; ++j) T[m][j] = -1.0;
    T[m][n] = 0.0;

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
        int c = -1;
        double best = -EPS;
        for (int j = 0; j < n; ++j) {
            if (T[m][j] < best) { best = T[m][j]; c = j; }
        }
        if (c == -1) break;
        int r = -1;
        double min_ratio = 1e100;
        for (int i = 0; i < m; ++i) {
            if (T[i][c] > EPS) {
                double ratio = T[i][n] / T[i][c];
                if (ratio < min_ratio - 1e-12) { min_ratio = ratio; r = i; }
            }
        }
        if (r == -1) return 0.0; // unbounded => WLQK = 0
        pivot(r, c);
    }
    double opt_sum = T[m][n];
    if (opt_sum <= 1e-12) return 1.0;
    return 1.0 / opt_sum;
}

static bool is_source_free(int n, const uint32_t* adj) {
    uint32_t has_in = 0;
    for (int u = 0; u < n; ++u) has_in |= adj[u];
    return has_in == ((1u << n) - 1);
}

static int min_indeg(int n, const uint32_t* adj) {
    int deg[20] = {0};
    for (int u = 0; u < n; ++u) {
        uint32_t a = adj[u];
        while (a) { deg[__builtin_ctz(a)]++; a &= a - 1; }
    }
    int mn = n;
    for (int i = 0; i < n; ++i) mn = min(mn, deg[i]);
    return mn;
}

static bool is_alpha2(int n, const uint32_t* adj) {
    uint32_t undir[20] = {0};
    for (int u = 0; u < n; ++u) {
        undir[u] |= adj[u];
        uint32_t a = adj[u];
        while (a) {
            int v = __builtin_ctz(a);
            undir[v] |= (1u << u);
            a &= a - 1;
        }
    }
    uint32_t full = (1u << n) - 1;
    for (int i = 0; i < n; ++i) {
        uint32_t non_i = (full ^ (undir[i] | (1u << i))) & ~((1u << (i + 1)) - 1);
        while (non_i) {
            int j = __builtin_ctz(non_i);
            non_i &= non_i - 1;
            if (non_i & ~undir[j]) return false;
        }
    }
    return true;
}

int main(int argc, char** argv) {
    int task = (argc > 1) ? atoi(argv[1]) : 0;
    mt19937 rng(1000 + task * 97);

    auto run_sa = [&](int n, bool allow_digons, int constraint, int mode, int restarts, int steps, const char* label) {
        // constraint: 0 = general sf, 1 = alpha<=2 sf, 2 = delta^-<=2 sf
        double best_val = 1.0;
        uint32_t best_adj[20] = {0};
        int best_mc = 999, best_cov = 999;
        long long evals = 0;

        for (int r = 0; r < restarts; ++r) {
            uint32_t adj[20] = {0};
            if (constraint == 1) {
                // Start from random tournament, then remove some arcs preserving alpha<=2
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) adj[i] |= (1u << j); else adj[j] |= (1u << i);
                for (int t = 0; t < n * 2; ++t) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    uint32_t ou = adj[u], ov = adj[v];
                    adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                    if (!is_alpha2(n, adj) || !is_source_free(n, adj)) { adj[u] = ou; adj[v] = ov; }
                }
            } else {
                double p = 0.20 + 0.40 * ((r % 5) / 4.0);
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        double x = (rng() % 10000) / 10000.0;
                        if (allow_digons) {
                            if (x < p) adj[i] |= (1u << j);
                            if ((rng() % 10000) / 10000.0 < p) adj[j] |= (1u << i);
                        } else {
                            if (x < p) adj[i] |= (1u << j);
                            else if (x < 2 * p) adj[j] |= (1u << i);
                        }
                    }
                }
                if (constraint == 2) {
                    // ensure vertex 0 has in-degree <= 2
                    vector<int> ins;
                    for (int u = 1; u < n; ++u) if (adj[u] & 1u) ins.push_back(u);
                    while ((int)ins.size() > 2) {
                        int idx = rng() % ins.size();
                        adj[ins[idx]] &= ~1u;
                        ins.erase(ins.begin() + idx);
                    }
                }
                for (int v = 0; v < n; ++v) {
                    bool has = false;
                    for (int u = 0; u < n; ++u) if ((adj[u] >> v) & 1u) { has = true; break; }
                    if (!has) {
                        int u = (v + 1 + rng() % (n - 1)) % n;
                        adj[u] |= (1u << v);
                        if (!allow_digons) adj[v] &= ~(1u << u);
                    }
                }
            }

            auto eval_obj = [&](const uint32_t* a, double& val, int& mc_sz, int& min_cov) -> double {
                evals++;
                auto mc = get_mcomp(n, a);
                mc_sz = (int)mc.size();
                int ucov = 0;
                val = exact_wlqk_lp(n, a, mc, min_cov, ucov);
                if (val < 0.499999) return -1000.0 + val;
                if (mode == 0) return val;
                if (mode == 1) return val + 0.004 * ucov;
                return (double)min_cov / max(1, mc_sz) + 0.1 * val;
            };

            double cv; int cmc, ccov;
            double cobj = eval_obj(adj, cv, cmc, ccov);
            if (cv < best_val) {
                best_val = cv; best_mc = cmc; best_cov = ccov;
                memcpy(best_adj, adj, sizeof(adj));
                if (cv < 0.499999) {
                    cout << "!!! COUNTEREXAMPLE [" << label << "] n=" << n << " val=" << fixed << setprecision(6) << cv
                         << " |MComp|=" << cmc << " min_cov=" << ccov << " adj=[";
                    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 == n ? "" : ",");
                    cout << "]" << endl;
                    return;
                }
            }

            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                uint32_t ou = adj[u], ov = adj[v];
                if (!allow_digons) {
                    int mv = rng() % 3;
                    bool uv = (adj[u] >> v) & 1u, vu = (adj[v] >> u) & 1u;
                    if (mv == 0) { if (uv) adj[u] &= ~(1u << v); else { adj[u] |= (1u << v); adj[v] &= ~(1u << u); } }
                    else if (mv == 1) { if (vu) adj[v] &= ~(1u << u); else { adj[v] |= (1u << u); adj[u] &= ~(1u << v); } }
                    else { if (uv) { adj[u] &= ~(1u << v); adj[v] |= (1u << u); } else if (vu) { adj[v] &= ~(1u << u); adj[u] |= (1u << v); } else adj[u] |= (1u << v); }
                } else {
                    adj[u] ^= (1u << v);
                }
                if (!is_source_free(n, adj)) { adj[u] = ou; adj[v] = ov; continue; }
                if (constraint == 1 && !is_alpha2(n, adj)) { adj[u] = ou; adj[v] = ov; continue; }
                if (constraint == 2 && min_indeg(n, adj) > 2) { adj[u] = ou; adj[v] = ov; continue; }

                double nv; int nmc, ncov;
                double nobj = eval_obj(adj, nv, nmc, ncov);
                double temp = 0.06 * pow(0.02, (double)s / steps);
                if (nobj <= cobj || ((rng() % 1000000) / 1000000.0 < exp((cobj - nobj) / temp))) {
                    cobj = nobj; cv = nv; cmc = nmc; ccov = ncov;
                    if (nv < best_val) {
                        best_val = nv; best_mc = nmc; best_cov = ncov;
                        memcpy(best_adj, adj, sizeof(adj));
                        if (nv < 0.499999) {
                            cout << "!!! COUNTEREXAMPLE [" << label << "] n=" << n << " val=" << fixed << setprecision(6) << nv
                                 << " |MComp|=" << nmc << " min_cov=" << ncov << " adj=[";
                            for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 == n ? "" : ",");
                            cout << "]" << endl;
                            return;
                        }
                    }
                } else {
                    adj[u] = ou; adj[v] = ov;
                }
            }
        }
        cout << "[" << label << "] n=" << n << " evals=" << evals << " best_val=" << fixed << setprecision(6) << best_val
             << " |MComp|=" << best_mc << " min_cov=" << best_cov << " adj=[";
        for (int i = 0; i < n; ++i) cout << best_adj[i] << (i + 1 == n ? "" : ",");
        cout << "]" << endl;
    };

    if (task == 0) {
        for (int n = 7; n <= 12; ++n) {
            run_sa(n, false, 0, 0, 40, 1000, ("gen_ori_n" + to_string(n)).c_str());
            run_sa(n, true,  0, 1, 40, 1000, ("gen_dig_n" + to_string(n)).c_str());
        }
    } else if (task == 1) {
        for (int n = 7; n <= 12; ++n) {
            run_sa(n, false, 1, 0, 40, 1000, ("alpha2_ori_n" + to_string(n)).c_str());
            run_sa(n, true,  1, 0, 40, 1000, ("alpha2_dig_n" + to_string(n)).c_str());
        }
    } else if (task == 2) {
        for (int n = 7; n <= 12; ++n) {
            run_sa(n, false, 2, 0, 40, 1000, ("delta2_ori_n" + to_string(n)).c_str());
            run_sa(n, true,  2, 1, 40, 1000, ("delta2_dig_n" + to_string(n)).c_str());
        }
    } else if (task == 3) {
        for (int n = 13; n <= 14; ++n) {
            run_sa(n, false, 0, 0, 20, 800, ("gen_ori_n" + to_string(n)).c_str());
            run_sa(n, false, 1, 0, 20, 800, ("alpha2_ori_n" + to_string(n)).c_str());
            run_sa(n, false, 2, 0, 20, 800, ("delta2_ori_n" + to_string(n)).c_str());
        }
    }
    return 0;
}
