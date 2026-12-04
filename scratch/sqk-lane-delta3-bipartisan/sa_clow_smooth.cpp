#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n=0): n(n), out(n,0), in(n,0) {}
    void add_arc(int u, int v) { if (u!=v) { out[u] |= (1u<<v); in[v] |= (1u<<u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u<<v); in[v] &= ~(1u<<u); }
};

// Returns {max_margin, count_nonneg, sum_pos}
tuple<int,int,int> eval_smooth(const Digraph& D) {
    int n = D.n;
    int max_m = -1e9, cnt = 0, sum_p = 0;
    for (int v = 0; v < n; v++) {
        if (D.out[v] == 0) continue; // sinks have E=S=empty, margin=-1 (never pass)
        u32 Npv = (1u << v) | D.out[v];
        u32 Sv = 0;
        for (int u = 0; u < n; u++) {
            if ((Npv >> u) & 1) continue;
            if ((D.in[u] & ~Npv) == 0) Sv |= (1u << u);
        }
        u32 NpSv = 0;
        for (u32 m = Sv; m; m &= m - 1) NpSv |= D.out[__builtin_ctz(m)];
        u32 Ev = D.out[v] | NpSv;
        int need = ((NpSv >> v) & 1) ? 0 : 1;
        int margin = __builtin_popcount(Ev) - __builtin_popcount(Sv) - need;
        if (margin > max_m) max_m = margin;
        if (margin >= 0) { cnt++; sum_p += (margin + 1); }
    }
    return {max_m, cnt, sum_p};
}

void run_sa(int n, bool allow_digons, bool sink_free, int restarts, int steps, mt19937& rng) {
    int best_max = 1000, best_cnt = 1000, best_sum = 1000;
    long long best_sc = 1e18;
    Digraph bestD;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        int n_core = sink_free ? n : uniform_int_distribution<int>(max(3, n/3), n)(rng);
        for (int i = 0; i < n_core; i++) D.add_arc(i, (i+1)%n_core);
        for (int s = n_core; s < n; s++) {
            vector<int> cands;
            for (int u = 0; u < n_core; u++) if (__builtin_popcount(D.out[u]) < 3) cands.push_back(u);
            if (cands.empty()) {
                // make s part of core
                D.add_arc(s, 0);
                int u = uniform_int_distribution<int>(0, n_core-1)(rng);
                // steal an arc if needed
                continue;
            }
            int u = cands[uniform_int_distribution<int>(0, (int)cands.size()-1)(rng)];
            D.add_arc(u, s);
        }
        for (int u = 0; u < n_core; u++) {
            int tgt = uniform_int_distribution<int>(1, 3)(rng);
            for (int t = 0; t < 15 && __builtin_popcount(D.out[u]) < tgt; t++) {
                int v = uniform_int_distribution<int>(0, n-1)(rng);
                if (u == v || ((D.out[u]>>v)&1)) continue;
                if (!allow_digons && ((D.out[v]>>u)&1)) continue;
                D.add_arc(u, v);
            }
        }
        bool ok = true;
        for (int i = 0; i < n; i++) if (D.in[i] == 0) ok = false;
        if (!ok) continue;

        auto [cm, cc, cs] = eval_smooth(D);
        auto score = [&](int m, int c, int s) -> long long { return 1LL * m * 100000 + 1LL * c * 1000 + s; };
        long long cur_sc = score(cm, cc, cs);
        if (cur_sc < best_sc) {
            best_sc = cur_sc; best_max = cm; best_cnt = cc; best_sum = cs; bestD = D;
        }
        if (best_max < 0) break;

        double T = 200.0;
        for (int st = 0; st < steps; st++) {
            int u = uniform_int_distribution<int>(0, n-1)(rng);
            int v = uniform_int_distribution<int>(0, n-1)(rng);
            if (u == v) continue;
            int mv = uniform_int_distribution<int>(0, 2)(rng);
            int a1=-1, b1=-1, a2=-1, b2=-1;
            if (mv == 0) {
                if (!((D.out[u]>>v)&1) && __builtin_popcount(D.out[u]) < 3) {
                    if (allow_digons || !((D.out[v]>>u)&1)) { D.add_arc(u, v); a1=u; b1=v; }
                }
            } else if (mv == 1) {
                if (((D.out[u]>>v)&1) && __builtin_popcount(D.in[v]) >= 2) {
                    if (!sink_free || __builtin_popcount(D.out[u]) >= 2) { D.rem_arc(u, v); a2=u; b2=v; }
                }
            } else {
                if (D.out[u] != 0 && !((D.out[u]>>v)&1)) {
                    if (allow_digons || !((D.out[v]>>u)&1)) {
                        vector<int> outs;
                        for (u32 m = D.out[u]; m; m &= m - 1) outs.push_back(__builtin_ctz(m));
                        int w = outs[uniform_int_distribution<int>(0, (int)outs.size()-1)(rng)];
                        if (__builtin_popcount(D.in[w]) >= 2) {
                            D.rem_arc(u, w); D.add_arc(u, v);
                            a1=u; b1=v; a2=u; b2=w;
                        }
                    }
                }
            }
            if (a1 == -1 && a2 == -1) continue;
            auto [nm, nc, ns] = eval_smooth(D);
            long long nxt_sc = score(nm, nc, ns);
            long long diff = nxt_sc - cur_sc;
            if (diff <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-diff / T)) {
                cur_sc = nxt_sc;
                if (cur_sc < best_sc) {
                    best_sc = cur_sc; best_max = nm; best_cnt = nc; best_sum = ns; bestD = D;
                    if (best_max < 0) break;
                }
            } else {
                if (a1 != -1) D.rem_arc(a1, b1);
                if (a2 != -1) D.add_arc(a2, b2);
            }
            T *= 0.9992;
        }
        if (best_max < 0) break;
    }
    cout << "[n=" << n << " digons=" << allow_digons << " sf=" << sink_free
         << "] best_max=" << best_max << " cnt_nonneg=" << best_cnt;
    if (best_max <= 0) {
        cout << " adj=[";
        for (int i = 0; i < n; i++) cout << bestD.out[i] << (i+1<n?",":"");
        cout << "]";
    }
    cout << endl;
}

int main() {
    mt19937 rng(424242);
    for (int n : {6, 8, 10, 12, 15, 18, 22, 26}) {
        run_sa(n, false, false, 60, 6000, rng);
        run_sa(n, true, false, 60, 6000, rng);
    }
    return 0;
}
