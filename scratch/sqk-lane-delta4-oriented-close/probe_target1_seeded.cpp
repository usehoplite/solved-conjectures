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

struct EvalResult {
    int max_t1 = -1e9;
    int sum_pos_t1 = 0;
    int delta_star = 1e9;
    int max_t2_arc = -1e9;
    int max_local_t2_arc = -1e9;
    int max_single_min_t2_arc = -1e9;
    vector<int> m1, delta;
    vector<uint64_t> S_mask;
};

EvalResult evaluate(const Digraph& D, bool compute_t2 = true) {
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    EvalResult res;
    res.m1.assign(n, 0);
    res.delta.assign(n, 0);
    res.S_mask.assign(n, 0);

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
        int a1 = ((Sv & D.in[v]) == 0) ? 1 : 0;
        int dp = __builtin_popcountll(Npv);
        int ss = __builtin_popcountll(Sv);
        int ts = __builtin_popcountll(Tv);
        int m = dp + ts - ss - 1 + 2 * (1 - a1);
        res.m1[v] = m;
        res.delta[v] = ss - dp;
        res.S_mask[v] = Sv;
        res.max_t1 = max(res.max_t1, m);
        if (m >= 0) res.sum_pos_t1 += (m + 1);
        res.delta_star = min(res.delta_star, ss - dp);
    }
    if (!compute_t2) return res;

    vector<vector<int>> t2m(n, vector<int>(n, -1000));
    for (int u = 0; u < n; ++u) {
        uint64_t nu = D.out[u];
        while (nu) {
            int v = __builtin_ctzll(nu);
            nu &= nu - 1;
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
            t2m[u][v] = m;
            res.max_t2_arc = max(res.max_t2_arc, m);
        }
    }

    res.max_single_min_t2_arc = 1e9;
    for (int v = 0; v < n; ++v) {
        if (res.delta[v] != res.delta_star) continue;
        uint64_t loc = (1ULL << v) | D.out[v] | res.S_mask[v];
        int best_v = -1e9;
        for (int u = 0; u < n; ++u) {
            if (!((loc >> u) & 1ULL)) continue;
            uint64_t nu = D.out[u] & loc;
            while (nu) {
                int w = __builtin_ctzll(nu);
                nu &= nu - 1;
                best_v = max(best_v, t2m[u][w]);
            }
        }
        res.max_local_t2_arc = max(res.max_local_t2_arc, best_v);
        res.max_single_min_t2_arc = min(res.max_single_min_t2_arc, best_v);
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
    mt19937_64 rng(20261205);
    auto run_seeded = [&](const string& name, Digraph seed, bool oriented, int min_dp, int restarts, int steps) {
        int evals = 0, t1_fails = 0;
        int min_t2 = 1e9, min_loc_t2 = 1e9, min_single_loc_t2 = 1e9;
        for (int rep = 0; rep < restarts; ++rep) {
            Digraph D = seed;
            int n = D.n;
            for (int p = 0; p < (rep % 10); ++p) {
                int u = rng() % n;
                vector<int> outs;
                for (int v = 0; v < n; ++v) if (D.has_arc(u, v) && D.d_in(v) > 1) outs.push_back(v);
                if (!outs.empty()) {
                    int v = outs[rng() % outs.size()];
                    int w = rng() % n;
                    if (w != u && w != v && !D.has_arc(u, w) && (!oriented || !D.has_arc(w, u))) {
                        D.del_arc(u, v);
                        D.add_arc(u, w);
                    }
                }
            }
            auto cur = evaluate(D, true);
            double cur_sc = cur.sum_pos_t1 * 5.0 + (cur.max_t1 < 0 ? cur.max_single_min_t2_arc : 20.0);
            for (int st = 0; st < steps; ++st) {
                Digraph D2 = D;
                int op = rng() % 3;
                int u = rng() % n;
                if (op == 0 && D2.d_out(u) < 4) {
                    int v = rng() % n;
                    if (v != u && !D2.has_arc(u, v) && (!oriented || !D2.has_arc(v, u))) D2.add_arc(u, v);
                } else if (op == 1 && D2.d_out(u) > min_dp) {
                    vector<int> outs;
                    for (int v = 0; v < n; ++v) if (D2.has_arc(u, v) && D2.d_in(v) > 1) outs.push_back(v);
                    if (!outs.empty()) D2.del_arc(u, outs[rng() % outs.size()]);
                } else {
                    vector<int> outs;
                    for (int v = 0; v < n; ++v) if (D2.has_arc(u, v) && D2.d_in(v) > 1) outs.push_back(v);
                    if (!outs.empty()) {
                        int v = outs[rng() % outs.size()];
                        int w = rng() % n;
                        if (w != u && w != v && !D2.has_arc(u, w) && (!oriented || !D2.has_arc(w, u))) {
                            D2.del_arc(u, v);
                            D2.add_arc(u, w);
                        }
                    }
                }
                bool ok = true;
                for (int i = 0; i < n; ++i)
                    if (D2.d_out(i) < min_dp || D2.d_out(i) > 4 || D2.d_in(i) < 1) { ok = false; break; }
                if (!ok) continue;
                ++evals;
                auto r2 = evaluate(D2, false);
                double sc2 = r2.sum_pos_t1 * 5.0 + 20.0;
                if (r2.max_t1 < 0) {
                    ++t1_fails;
                    auto rf = evaluate(D2, true);
                    min_t2 = min(min_t2, rf.max_t2_arc);
                    min_loc_t2 = min(min_loc_t2, rf.max_local_t2_arc);
                    min_single_loc_t2 = min(min_single_loc_t2, rf.max_single_min_t2_arc);
                    sc2 = rf.max_single_min_t2_arc;
                }
                double temp = 1.0 * (1.0 - (double)st / steps) + 0.05;
                if (sc2 <= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - sc2) / temp)) {
                    D = move(D2);
                    cur_sc = sc2;
                }
            }
        }
        cout << "[" << name << "] evals=" << evals << " t1_fails=" << t1_fails
             << " min_t2_arc=" << min_t2
             << " min_loc_t2_arc=" << min_loc_t2
             << " min_single_min_t2_arc=" << min_single_loc_t2 << "\n";
    };

    run_seeded("Seeded G_18^{dig,2} (2<=d+<=4, digons)", build_G_dig2(3), false, 2, 40, 1000);
    run_seeded("Seeded G_24^{dig,2} (2<=d+<=4, digons)", build_G_dig2(4), false, 2, 30, 800);
    run_seeded("Seeded G_18^{ori} (1<=d+<=4, oriented)", build_G18_ori(3), true, 1, 40, 1000);
    run_seeded("Seeded G_24^{ori} (1<=d+<=4, oriented)", build_G18_ori(4), true, 1, 30, 800);
    return 0;
}
