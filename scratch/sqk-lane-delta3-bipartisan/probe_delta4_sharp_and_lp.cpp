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

// Check min_r (|S(r)| - d^+(r) - 1) on sink-free source-free Delta^- <= 4
// We want to MAXIMIZE min_r (|S(r)| - d^+(r) - 1) to reach >= 0!
tuple<int,int,int> eval_sr_bound(const Digraph& D) {
    int n = D.n;
    int min_m = 1e9, cnt_neg = 0, sum_neg = 0;
    for (int r = 0; r < n; r++) {
        u32 Npr = (1u << r) | D.out[r];
        int sr = 0;
        for (int s = 0; s < n; s++) {
            if ((Npr >> s) & 1) continue;
            if ((D.in[s] & ~Npr) == 0) sr++;
        }
        int margin = sr - __builtin_popcount(D.out[r]) - 1;
        if (margin < min_m) min_m = margin;
        if (margin < 0) { cnt_neg++; sum_neg += (-margin); }
    }
    return {min_m, cnt_neg, sum_neg};
}

void sa_delta_minus_4(int n, bool allow_digons, int restarts, int steps, mt19937& rng) {
    int best_min = -1e9, best_cnt = 1e9, best_sum = 1e9;
    long long best_sc = 1e18;
    Digraph bestD;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i+1)%n);
        for (int v = 0; v < n; v++) {
            int tgt = uniform_int_distribution<int>(1, 4)(rng);
            for (int t = 0; t < 15 && __builtin_popcount(D.in[v]) < tgt; t++) {
                int u = uniform_int_distribution<int>(0, n-1)(rng);
                if (u == v || ((D.out[u]>>v)&1)) continue;
                if (!allow_digons && ((D.out[v]>>u)&1)) continue;
                D.add_arc(u, v);
            }
        }
        auto [cm, cc, cs] = eval_sr_bound(D);
        auto score = [&](int m, int c, int s) -> long long { return -1LL * m * 100000 + 1LL * c * 1000 + s; };
        long long cur_sc = score(cm, cc, cs);
        if (cur_sc < best_sc) { best_sc = cur_sc; best_min = cm; best_cnt = cc; best_sum = cs; bestD = D; }
        if (best_min >= 0) break;

        double T = 300.0;
        for (int st = 0; st < steps; st++) {
            int u = uniform_int_distribution<int>(0, n-1)(rng);
            int v = uniform_int_distribution<int>(0, n-1)(rng);
            if (u == v) continue;
            int mv = uniform_int_distribution<int>(0, 2)(rng);
            int a1=-1, b1=-1, a2=-1, b2=-1;
            if (mv == 0) {
                if (!((D.out[u]>>v)&1) && __builtin_popcount(D.in[v]) < 4) {
                    if (allow_digons || !((D.out[v]>>u)&1)) { D.add_arc(u, v); a1=u; b1=v; }
                }
            } else if (mv == 1) {
                if (((D.out[u]>>v)&1) && __builtin_popcount(D.in[v]) >= 2 && __builtin_popcount(D.out[u]) >= 2) {
                    D.rem_arc(u, v); a2=u; b2=v;
                }
            } else {
                // rewire an in-arc of v: replace w->v by u->v
                if (D.in[v] != 0 && !((D.out[u]>>v)&1)) {
                    if (allow_digons || !((D.out[v]>>u)&1)) {
                        vector<int> ins;
                        for (u32 m = D.in[v]; m; m &= m - 1) ins.push_back(__builtin_ctz(m));
                        int w = ins[uniform_int_distribution<int>(0, (int)ins.size()-1)(rng)];
                        if (__builtin_popcount(D.out[w]) >= 2) {
                            D.rem_arc(w, v); D.add_arc(u, v); a1=u; b1=v; a2=w; b2=v;
                        }
                    }
                }
            }
            if (a1 == -1 && a2 == -1) continue;
            auto [nm, nc, ns] = eval_sr_bound(D);
            long long nxt_sc = score(nm, nc, ns);
            long long diff = nxt_sc - cur_sc;
            if (diff <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-diff / T)) {
                cur_sc = nxt_sc;
                if (cur_sc < best_sc) {
                    best_sc = cur_sc; best_min = nm; best_cnt = nc; best_sum = ns; bestD = D;
                    if (best_min >= 0) break;
                }
            } else {
                if (a1 != -1) D.rem_arc(a1, b1);
                if (a2 != -1) D.add_arc(a2, b2);
            }
            T *= 0.9992;
        }
        if (best_min >= 0) break;
    }
    cout << "[Delta^-<=4 sf n=" << n << " digons=" << allow_digons
         << "] max_min_margin=" << best_min << " cnt_neg=" << best_cnt;
    if (best_min >= 0) {
        cout << "  *** WITNESS FOUND! *** adj=[";
        for (int i = 0; i < n; i++) cout << bestD.out[i] << (i+1<n?",":"");
        cout << "]";
    }
    cout << endl;
}

int main() {
    mt19937 rng(2026);
    cout << "=== Testing sharpness of Theorem 1.1 at Delta^- = 4 (sink-free) ===" << endl;
    for (int n : {10, 12, 15, 18, 22, 26}) {
        sa_delta_minus_4(n, false, 40, 5000, rng);
        sa_delta_minus_4(n, true, 40, 5000, rng);
    }
    return 0;
}
