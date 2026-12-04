#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int v) const { return __builtin_popcountll(out[v]); }
    int d_in(int v) const { return __builtin_popcountll(in[v]); }
};

struct Res {
    double max_r13 = -1e9, max_r123 = -1e9;
    int best_v = -1;
    int max_t1 = -1e9;
    bool thm11_ok = true; // L indep AND |S_1(v)| >= 2 for every leaf target v
    vector<double> phi0, p13, p123;
    vector<int> a1, lh_pen, qv1, qnv1;
    vector<uint64_t> A_mask, Tinv_mask;
};

Res eval_all(const Digraph& D) {
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    Res res;
    res.phi0.assign(n, 0.0);
    res.a1.assign(n, 1);
    res.lh_pen.assign(n, 0);
    res.qv1.assign(n, 0);
    res.qnv1.assign(n, 0);
    res.A_mask.assign(n, 0);
    res.Tinv_mask.assign(n, 0);

    vector<uint64_t> S_mask(n, 0), U_mask(n, 0);
    for (int v = 0; v < n; ++v) {
        uint64_t Npv = D.out[v];
        uint64_t Npv_c = Npv | (1ULL << v);
        uint64_t Rv = all & ~Npv_c;
        uint64_t Sv = 0, r = Rv;
        while (r) {
            int s = __builtin_ctzll(r);
            r &= r - 1;
            if ((D.in[s] & ~Npv) == 0 && D.in[s] != 0) Sv |= (1ULL << s);
        }
        uint64_t NpS = 0, sm = Sv;
        while (sm) {
            int s = __builtin_ctzll(sm);
            sm &= sm - 1;
            NpS |= D.out[s];
        }
        uint64_t Tv = NpS & ~(Npv_c | Sv);
        res.a1[v] = ((Sv & D.in[v]) == 0) ? 1 : 0;
        S_mask[v] = Sv;
        U_mask[v] = Npv_c | Sv | Tv;
        int m = __builtin_popcountll(Npv) + __builtin_popcountll(Tv) - __builtin_popcountll(Sv) - 1 + 2 * (1 - res.a1[v]);
        res.max_t1 = max(res.max_t1, m);
        sm = Sv;
        while (sm) {
            int s = __builtin_ctzll(sm);
            sm &= sm - 1;
            res.A_mask[s] |= (1ULL << v);
        }
        uint64_t tm = Tv;
        while (tm) {
            int t = __builtin_ctzll(tm);
            tm &= tm - 1;
            res.Tinv_mask[t] |= (1ULL << v);
        }
    }

    // Check Thm 1.1: for each u in L (u -> v), d^+(v) >= 2 and |S_1(v)| >= 2
    vector<int> s1_cnt(n, 0);
    for (int x = 0; x < n; ++x) {
        if (D.d_in(x) == 1) {
            int p = __builtin_ctzll(D.in[x]);
            s1_cnt[p]++;
        }
    }
    for (int u = 0; u < n; ++u) {
        if (D.d_out(u) != 1) continue;
        int v = __builtin_ctzll(D.out[u]);
        if (D.d_out(v) == 1 || s1_cnt[v] < 2) res.thm11_ok = false;
        if (D.d_in(u) == 1) res.qv1[v]++;
        else res.qnv1[v]++;
        if (res.a1[v] == 1 && !((U_mask[v] >> u) & 1ULL)) res.lh_pen[v] = 1;
    }

    for (int v = 0; v < n; ++v) {
        double s = 0.0;
        uint64_t inv = D.in[v];
        while (inv) {
            int u = __builtin_ctzll(inv);
            inv &= inv - 1;
            s += (double)__builtin_popcountll(res.A_mask[u]) / (double)D.d_out(u);
        }
        res.phi0[v] = s - D.d_in(v) - __builtin_popcountll(res.Tinv_mask[v]) - 2.0 * (1 - res.a1[v]) - res.lh_pen[v];
    }

    // Rule 1 + Rule 3
    res.p13 = res.phi0;
    for (int u = 0; u < n; ++u) {
        if (D.d_out(u) == 1 && res.phi0[u] < 0) {
            int v = __builtin_ctzll(D.out[u]);
            res.p13[v] += res.phi0[u];
            res.p13[u] -= res.phi0[u];
        } else if (D.d_out(u) >= 2 && D.d_in(u) == 1 && res.phi0[u] < 0) {
            int p = __builtin_ctzll(D.in[u]);
            res.p13[p] += res.phi0[u];
            res.p13[u] -= res.phi0[u];
        }
    }
    for (int v = 0; v < n; ++v) res.max_r13 = max(res.max_r13, res.p13[v]);

    // Rule 2: parent p with p13[p] < 0 sends negative surplus equally along outgoing L-paths p -> u -> v
    res.p123 = res.p13;
    for (int p = 0; p < n; ++p) {
        if (res.p13[p] >= 0) continue;
        vector<int> targets;
        uint64_t np = D.out[p];
        while (np) {
            int u = __builtin_ctzll(np);
            np &= np - 1;
            if (D.d_out(u) == 1) {
                int v = __builtin_ctzll(D.out[u]);
                targets.push_back(v);
            }
        }
        if (!targets.empty()) {
            double share = res.p13[p] / (double)targets.size();
            res.p123[p] = 0.0;
            for (int v : targets) res.p123[v] += share;
        }
    }
    for (int v = 0; v < n; ++v) {
        if (res.p123[v] > res.max_r123) {
            res.max_r123 = res.p123[v];
            res.best_v = v;
        }
    }
    return res;
}

int main() {
    mt19937_64 rng(20261209);
    auto run_sa = [&](const string& name, bool require_thm11, int restarts, int steps) {
        double best = -1e9;
        Digraph best_D;
        Res best_R;
        int evals = 0, valid_cnt = 0;
        for (int rep = 0; rep < restarts; ++rep) {
            int n = 8 + (rng() % 18);
            Digraph D(n);
            for (int v = 0; v < n; ++v) {
                int din = 1 + (rng() % 4);
                int tries = 0;
                while (D.d_in(v) < din && tries < 50) {
                    ++tries;
                    int u = rng() % n;
                    if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u)) D.add_arc(u, v);
                }
            }
            for (int u = 0; u < n; ++u) {
                if (D.d_out(u) == 0) {
                    for (int v = 0; v < n; ++v) {
                        if (u != v && D.d_in(v) < 4 && !D.has_arc(v, u)) { D.add_arc(u, v); break; }
                    }
                }
            }
            auto cur = eval_all(D);
            double cur_sc = cur.max_r123 - (require_thm11 && !cur.thm11_ok ? 5.0 : 0.0);
            for (int st = 0; st < steps; ++st) {
                Digraph D2 = D;
                int op = rng() % 3;
                int v = rng() % n;
                if (op == 0 && D2.d_in(v) < 4) {
                    int u = rng() % n;
                    if (u != v && !D2.has_arc(u, v) && !D2.has_arc(v, u)) D2.add_arc(u, v);
                } else if (op == 1 && D2.d_in(v) > 1) {
                    vector<int> ins;
                    for (int u = 0; u < n; ++u) if (D2.has_arc(u, v) && D2.d_out(u) > 1) ins.push_back(u);
                    if (!ins.empty()) D2.del_arc(ins[rng() % ins.size()], v);
                } else {
                    vector<int> ins;
                    for (int u = 0; u < n; ++u) if (D2.has_arc(u, v) && D2.d_out(u) > 1) ins.push_back(u);
                    if (!ins.empty()) {
                        int u = ins[rng() % ins.size()];
                        int w = rng() % n;
                        if (w != u && w != v && !D2.has_arc(w, v) && !D2.has_arc(v, w)) {
                            D2.del_arc(u, v); D2.add_arc(w, v);
                        }
                    }
                }
                bool ok = true;
                for (int i = 0; i < n; ++i)
                    if (D2.d_in(i) < 1 || D2.d_in(i) > 4 || D2.d_out(i) < 1) { ok = false; break; }
                if (!ok) continue;
                ++evals;
                auto r2 = eval_all(D2);
                if (!require_thm11 || r2.thm11_ok) {
                    ++valid_cnt;
                    if (r2.max_r123 > best) {
                        best = r2.max_r123;
                        best_D = D2;
                        best_R = r2;
                    }
                }
                double sc2 = r2.max_r123 - (require_thm11 && !r2.thm11_ok ? 5.0 : 0.0);
                double temp = 1.0 * (1.0 - (double)st / steps) + 0.03;
                if (sc2 >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((sc2 - cur_sc) / temp)) {
                    D = move(D2);
                    cur_sc = sc2;
                }
            }
        }
        cout << "[" << name << "] evals=" << evals << " valid=" << valid_cnt
             << " max_r123=" << best << "\n";
        if (best > 1e-9) {
            int v = best_R.best_v;
            cout << "  CE (n=" << best_D.n << ", max_t1=" << best_R.max_t1 << ", thm11=" << best_R.thm11_ok
                 << ") at v=" << v << " d_in=" << best_D.d_in(v) << " d_out=" << best_D.d_out(v)
                 << " qv1=" << best_R.qv1[v] << " qnv1=" << best_R.qnv1[v]
                 << " a1=" << best_R.a1[v] << " lh_pen=" << best_R.lh_pen[v]
                 << " phi0=" << best_R.phi0[v] << " p13=" << best_R.p13[v] << " p123=" << best_R.p123[v]
                 << " |T^-1|=" << __builtin_popcountll(best_R.Tinv_mask[v]) << "\n";
            for (int u = 0; u < best_D.n; ++u) {
                if (best_D.has_arc(u, v)) {
                    cout << "    in u=" << u << " d_in=" << best_D.d_in(u) << " d_out=" << best_D.d_out(u)
                         << " |A(u)|=" << __builtin_popcountll(best_R.A_mask[u])
                         << " phi0(u)=" << best_R.phi0[u] << " p13(u)=" << best_R.p13[u] << "\n";
                    if (best_D.d_out(u) == 1) {
                        for (int p = 0; p < best_D.n; ++p) {
                            if (best_D.has_arc(p, u)) {
                                cout << "      parent p=" << p << " d_in=" << best_D.d_in(p) << " d_out=" << best_D.d_out(p)
                                     << " |A(p)|=" << __builtin_popcountll(best_R.A_mask[p])
                                     << " p13(p)=" << best_R.p13[p] << "\n";
                            }
                        }
                    }
                }
            }
        }
    };
    run_sa("Unconstrained", false, 80, 1200);
    run_sa("Thm 1.1 (L indep + |S_1(v)|>=2)", true, 120, 1500);
    return 0;
}
