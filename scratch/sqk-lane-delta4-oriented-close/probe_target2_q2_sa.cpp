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

struct PhiInfo {
    int max_t1 = -1e9;
    int max_lh = -1e9;
    int sum_pos_t1 = 0;
    double max_phi_star_net = -1e9;
    int best_v = -1;
    vector<double> phi_loc, phi_star, phi_net;
    vector<int> a1, q_v1, q_nv1, lh_pen;
    vector<uint64_t> A_mask, Tinv_mask;
};

PhiInfo eval_phi(const Digraph& D) {
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    PhiInfo res;
    res.phi_loc.assign(n, 0.0);
    res.phi_star.assign(n, 0.0);
    res.phi_net.assign(n, 0.0);
    res.a1.assign(n, 1);
    res.q_v1.assign(n, 0);
    res.q_nv1.assign(n, 0);
    res.lh_pen.assign(n, 0);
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
        int a1v = ((Sv & D.in[v]) == 0) ? 1 : 0;
        res.a1[v] = a1v;
        S_mask[v] = Sv;
        U_mask[v] = Npv_c | Sv | Tv;
        int m = __builtin_popcountll(Npv) + __builtin_popcountll(Tv) - __builtin_popcountll(Sv) - 1 + 2 * (1 - a1v);
        res.max_t1 = max(res.max_t1, m);
        if (m >= 0) res.sum_pos_t1 += (m + 1);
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

    for (int u = 0; u < n; ++u) {
        if (D.d_out(u) != 1) continue;
        int v = __builtin_ctzll(D.out[u]);
        uint64_t base = (1ULL << u) | D.out[u] | (1ULL << v) | D.out[v];
        uint64_t Np_uv = D.out[u] | D.out[v];
        uint64_t R = all & ~base;
        uint64_t S = 0, r = R;
        while (r) {
            int s = __builtin_ctzll(r);
            r &= r - 1;
            if ((D.in[s] & ~Np_uv) == 0 && D.in[s] != 0) S |= (1ULL << s);
        }
        uint64_t NpS = 0, sm = S;
        while (sm) {
            int s = __builtin_ctzll(sm);
            sm &= sm - 1;
            NpS |= D.out[s];
        }
        uint64_t U = base | S | NpS;
        int a_arc = (((S & D.in[u]) != 0) && ((S & D.in[v]) != 0)) ? 0 : 1;
        int m = __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a_arc);
        res.max_lh = max(res.max_lh, m);
        if (D.d_in(u) == 1) res.q_v1[v]++;
        else res.q_nv1[v]++;
        if (res.a1[v] == 1 && !((U_mask[v] >> u) & 1ULL)) {
            res.lh_pen[v] = 1;
        }
    }

    for (int v = 0; v < n; ++v) {
        double s = 0.0;
        uint64_t inv = D.in[v];
        while (inv) {
            int u = __builtin_ctzll(inv);
            inv &= inv - 1;
            s += (double)__builtin_popcountll(res.A_mask[u]) / (double)D.d_out(u);
        }
        res.phi_loc[v] = s - D.d_in(v) - __builtin_popcountll(res.Tinv_mask[v]);
    }
    res.phi_star = res.phi_loc;
    for (int u = 0; u < n; ++u) {
        if (D.d_out(u) == 1 && D.d_in(u) == 1) {
            int v = __builtin_ctzll(D.out[u]);
            res.phi_star[u] += 1.0;
            res.phi_star[v] -= 1.0;
        }
    }
    for (int v = 0; v < n; ++v) {
        res.phi_net[v] = res.phi_star[v] - 2.0 * (1 - res.a1[v]) - res.lh_pen[v];
        if (res.phi_net[v] > res.max_phi_star_net) {
            res.max_phi_star_net = res.phi_net[v];
            res.best_v = v;
        }
    }
    return res;
}

Digraph build_C3I2_2p() {
    int k = 3, n = 6 * k;
    Digraph D(n);
    auto hub = [&](int i, int a) { return 2 * (i % k) + a; };
    auto leaf = [&](int i, int a, int b) { return 2 * k + 4 * (i % k) + 2 * a + b; };
    for (int i = 0; i < k; ++i) {
        for (int a = 0; a < 2; ++a) {
            int h = hub(i, a);
            D.add_arc(h, hub(i + 1, 0));
            D.add_arc(h, hub(i + 1, 1));
            for (int b = 0; b < 2; ++b) {
                int l = leaf(i, a, b);
                D.add_arc(h, l);
                D.add_arc(l, hub(i, 1 - a));
            }
        }
    }
    return D;
}

int main() {
    {
        auto D = build_C3I2_2p();
        auto r = eval_phi(D);
        cout << "C3[I2]+2p: max_t1=" << r.max_t1 << " max_lh=" << r.max_lh
             << " max_phi_net=" << r.max_phi_star_net << " (at v=" << r.best_v
             << ", phi_star=" << r.phi_star[r.best_v] << ", q_v1=" << r.q_v1[r.best_v] << ")\n";
    }

    mt19937_64 rng(20261206);
    double global_max_phi_net = -1e9;
    Digraph best_D;
    PhiInfo best_R;
    int t1_fail_found = 0;
    int evals = 0;

    for (int rep = 0; rep < 60; ++rep) {
        Digraph D = build_C3I2_2p();
        if (rep >= 30) {
            int n = 12 + (rng() % 13);
            D = Digraph(n);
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
        }
        int n = D.n;
        auto cur = eval_phi(D);
        double cur_sc = -cur.sum_pos_t1 * 10.0 + cur.max_phi_star_net;
        for (int st = 0; st < 1000; ++st) {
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
                        D2.del_arc(u, v);
                        D2.add_arc(w, v);
                    }
                }
            }
            bool ok = true;
            for (int i = 0; i < n; ++i)
                if (D2.d_in(i) < 1 || D2.d_in(i) > 4 || D2.d_out(i) < 1) { ok = false; break; }
            if (!ok) continue;
            ++evals;
            auto r2 = eval_phi(D2);
            double sc2 = -r2.sum_pos_t1 * 10.0 + r2.max_phi_star_net;
            if (r2.max_t1 < 0) {
                ++t1_fail_found;
                if (r2.max_phi_star_net > global_max_phi_net) {
                    global_max_phi_net = r2.max_phi_star_net;
                    best_D = D2;
                    best_R = r2;
                }
            }
            double temp = 1.5 * (1.0 - (double)st / 1000.0) + 0.05;
            if (sc2 >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((sc2 - cur_sc) / temp)) {
                D = move(D2);
                cur_sc = sc2;
            }
        }
    }
    cout << "SA done: evals=" << evals << " t1_fails=" << t1_fail_found
         << " global_max_phi_net=" << global_max_phi_net << "\n";
    if (t1_fail_found > 0) {
        int v = best_R.best_v;
        cout << "Best t1-fail graph (n=" << best_D.n << "): max_t1=" << best_R.max_t1
             << " max_lh=" << best_R.max_lh << " best_v=" << v
             << " d_in(v)=" << best_D.d_in(v) << " d_out(v)=" << best_D.d_out(v)
             << " q_v1=" << best_R.q_v1[v] << " q_nv1=" << best_R.q_nv1[v]
             << " a1=" << best_R.a1[v] << " lh_pen=" << best_R.lh_pen[v]
             << " phi_star=" << best_R.phi_star[v] << " phi_net=" << best_R.phi_net[v]
             << " |T^-1(v)|=" << __builtin_popcountll(best_R.Tinv_mask[v]) << "\n";
        cout << "In-neighbors of v=" << v << ":\n";
        for (int u = 0; u < best_D.n; ++u) {
            if (best_D.has_arc(u, v)) {
                cout << "  u=" << u << " d_in=" << best_D.d_in(u) << " d_out=" << best_D.d_out(u)
                     << " |A(u)|=" << __builtin_popcountll(best_R.A_mask[u])
                     << " phi_star(u)=" << best_R.phi_star[u] << "\n";
            }
        }
    }
    return 0;
}
