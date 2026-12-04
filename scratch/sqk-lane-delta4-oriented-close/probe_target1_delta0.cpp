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
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int v) const { return __builtin_popcountll(out[v]); }
    int d_in(int v) const { return __builtin_popcountll(in[v]); }
};

struct EvalResult {
    int min_t1 = 1e9, max_t1 = -1e9;
    int delta_star = 1e9;
    int max_t2_arc = -1e9;
    int max_local_t2_arc = -1e9;
    vector<int> m1, delta, s_size;
    vector<uint64_t> S_mask, T_mask;
};

EvalResult evaluate(const Digraph& D, bool compute_t2 = true) {
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    EvalResult res;
    res.m1.assign(n, 0);
    res.delta.assign(n, 0);
    res.s_size.assign(n, 0);
    res.S_mask.assign(n, 0);
    res.T_mask.assign(n, 0);

    for (int v = 0; v < n; ++v) {
        uint64_t Npv = D.out[v];
        uint64_t Npv_c = Npv | (1ULL << v);
        uint64_t Rv = all & ~Npv_c;
        uint64_t Sv = 0;
        uint64_t r = Rv;
        while (r) {
            int s = __builtin_ctzll(r);
            r &= r - 1;
            if ((D.in[s] & ~Npv) == 0 && D.in[s] != 0) {
                Sv |= (1ULL << s);
            }
        }
        uint64_t NpS = 0;
        uint64_t sm = Sv;
        while (sm) {
            int s = __builtin_ctzll(sm);
            sm &= sm - 1;
            NpS |= D.out[s];
        }
        uint64_t Tv = NpS & ~(Npv_c | Sv);
        int a1 = ((Sv & D.in[v]) == 0) ? 1 : 0;
        int dp = __builtin_popcountll(Npv);
        int ss = __builtin_popcountll(Sv);
        int ts = __builtin_popcountll(Tv);
        int m = dp + ts - ss - 1 + 2 * (1 - a1);
        res.m1[v] = m;
        res.delta[v] = ss - dp;
        res.s_size[v] = ss;
        res.S_mask[v] = Sv;
        res.T_mask[v] = Tv;
        res.min_t1 = min(res.min_t1, m);
        res.max_t1 = max(res.max_t1, m);
        res.delta_star = min(res.delta_star, ss - dp);
    }

    if (!compute_t2) return res;

    uint64_t local_verts = 0;
    for (int v = 0; v < n; ++v) {
        if (res.delta[v] == res.delta_star) {
            local_verts |= (1ULL << v) | D.out[v] | res.S_mask[v];
        }
    }

    for (int u = 0; u < n; ++u) {
        uint64_t nu = D.out[u];
        while (nu) {
            int v = __builtin_ctzll(nu);
            nu &= nu - 1;
            uint64_t base = (1ULL << u) | D.out[u] | (1ULL << v) | D.out[v];
            uint64_t Np_uv = D.out[u] | D.out[v];
            uint64_t R = all & ~base;
            uint64_t S = 0;
            uint64_t r = R;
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
            res.max_t2_arc = max(res.max_t2_arc, m);
            if (((local_verts >> u) & 1ULL) && ((local_verts >> v) & 1ULL)) {
                res.max_local_t2_arc = max(res.max_local_t2_arc, m);
            }
        }
    }
    return res;
}

Digraph build_G_dig2(int k) {
    int n = 6 * k;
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
                D.add_arc(l, hub(i, 0));
                D.add_arc(l, hub(i, 1));
            }
        }
    }
    return D;
}

Digraph build_G18_ori(int k) {
    int n = 6 * k;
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
        auto D = build_G_dig2(3);
        auto r = evaluate(D);
        cout << "G_18^{dig,2} (2<=d+<=4, digons): max_t1=" << r.max_t1
             << " delta*=" << r.delta_star
             << " max_t2_arc=" << r.max_t2_arc
             << " max_local_t2_arc=" << r.max_local_t2_arc << "\n";
    }
    {
        auto D = build_G18_ori(3);
        auto r = evaluate(D);
        cout << "G_18^{ori} (1<=d+<=4, oriented): max_t1=" << r.max_t1
             << " delta*=" << r.delta_star
             << " max_t2_arc=" << r.max_t2_arc
             << " max_local_t2_arc=" << r.max_local_t2_arc << "\n";
    }

    mt19937_64 rng(20261204);
    auto run_sa = [&](const string& name, bool oriented, int min_dp, int n_min, int n_max, int restarts, int steps) {
        int best_t1 = 1e9, best_t2 = 1e9, best_loc_t2 = 1e9;
        int max_dstar_t1fail = -1e9;
        int t1_fail_count = 0;
        int total_evals = 0;
        for (int rep = 0; rep < restarts; ++rep) {
            int n = n_min + (rng() % (n_max - n_min + 1));
            Digraph D(n);
            for (int u = 0; u < n; ++u) {
                int target = min_dp + (rng() % (4 - min_dp + 1));
                int tries = 0;
                while (D.d_out(u) < target && tries < 50) {
                    ++tries;
                    int v = rng() % n;
                    if (v == u || D.has_arc(u, v)) continue;
                    if (oriented && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
            }
            for (int v = 0; v < n; ++v) {
                if (D.d_in(v) == 0) {
                    for (int u = 0; u < n; ++u) {
                        if (u != v && D.d_out(u) < 4 && (!oriented || !D.has_arc(v, u))) {
                            D.add_arc(u, v);
                            break;
                        }
                    }
                }
            }
            auto cur = evaluate(D, false);
            double cur_score = cur.max_t1 * 10.0 - cur.delta_star * 2.0;
            for (int st = 0; st < steps; ++st) {
                Digraph D2 = D;
                int op = rng() % 3;
                int u = rng() % n;
                if (op == 0 && D2.d_out(u) < 4) {
                    int v = rng() % n;
                    if (v != u && !D2.has_arc(u, v) && (!oriented || !D2.has_arc(v, u))) {
                        D2.add_arc(u, v);
                    }
                } else if (op == 1 && D2.d_out(u) > min_dp) {
                    vector<int> outs;
                    for (int v = 0; v < n; ++v) if (D2.has_arc(u, v) && D2.d_in(v) > 1) outs.push_back(v);
                    if (!outs.empty()) {
                        int v = outs[rng() % outs.size()];
                        D2.out[u] &= ~(1ULL << v);
                        D2.in[v] &= ~(1ULL << u);
                    }
                } else {
                    vector<int> outs;
                    for (int v = 0; v < n; ++v) if (D2.has_arc(u, v) && D2.d_in(v) > 1) outs.push_back(v);
                    if (!outs.empty()) {
                        int v = outs[rng() % outs.size()];
                        int w = rng() % n;
                        if (w != u && w != v && !D2.has_arc(u, w) && (!oriented || !D2.has_arc(w, u))) {
                            D2.out[u] &= ~(1ULL << v);
                            D2.in[v] &= ~(1ULL << u);
                            D2.add_arc(u, w);
                        }
                    }
                }
                bool ok = true;
                for (int i = 0; i < n; ++i) {
                    int dout = D2.d_out(i), din = D2.d_in(i);
                    if (dout < min_dp || dout > 4 || din < 1) { ok = false; break; }
                }
                if (!ok) continue;
                ++total_evals;
                auto r2 = evaluate(D2, false);
                double sc2 = r2.max_t1 * 10.0 - r2.delta_star * 2.0;
                if (r2.max_t1 < 0) {
                    ++t1_fail_count;
                    max_dstar_t1fail = max(max_dstar_t1fail, r2.delta_star);
                    auto rfull = evaluate(D2, true);
                    best_t2 = min(best_t2, max(rfull.max_t1, rfull.max_t2_arc));
                    best_loc_t2 = min(best_loc_t2, max(rfull.max_t1, rfull.max_local_t2_arc));
                    sc2 = max(rfull.max_t1, rfull.max_local_t2_arc) * 10.0 - 50.0;
                }
                best_t1 = min(best_t1, r2.max_t1);
                double temp = 1.5 * (1.0 - (double)st / steps) + 0.05;
                if (sc2 <= cur_score || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_score - sc2) / temp)) {
                    D = move(D2);
                    cur_score = sc2;
                }
            }
        }
        cout << "[" << name << "] evals=" << total_evals
             << " t1_fails=" << t1_fail_count
             << " min_max_t1=" << best_t1
             << " max_dstar_on_fail=" << max_dstar_t1fail
             << " min_max(t1,t2_arc)=" << best_t2
             << " min_max(t1,local_t2_arc)=" << best_loc_t2 << "\n";
    };

    run_sa("Digons 2<=d+<=4", false, 2, 10, 24, 60, 800);
    run_sa("Oriented 1<=d+<=4", true, 1, 12, 24, 60, 800);
    return 0;
}
