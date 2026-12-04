#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    u64 N2(u64 S) const {
        u64 r = S;
        for (u64 t = S; t; t &= t - 1) {
            int u = __builtin_ctzll(t);
            r |= out[u];
            for (u64 s = out[u]; s; s &= s - 1) r |= out[__builtin_ctzll(s)];
        }
        return r;
    }
    bool alpha_le_2() const {
        u64 all = (1ULL << n) - 1;
        for (int u = 0; u < n; u++) {
            u64 M = all & ~(out[u] | in[u] | (1ULL << u));
            for (u64 t = M; t; t &= t - 1) {
                int v = __builtin_ctzll(t);
                if (M & ~(out[v] | in[v] | (1ULL << v))) return false;
            }
        }
        return true;
    }
    bool is_sc() const {
        u64 all = (1ULL << n) - 1;
        auto reach = [&](const vector<u64>& g) {
            u64 vis = 1ULL, q = 1ULL;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                u64 nxt = g[u] & ~vis; vis |= nxt; q |= nxt;
            }
            return vis == all;
        };
        return reach(out) && reach(in);
    }
    pair<int,int> alpha2_mcomp_stats(int u) const {
        u64 all = (1ULL << n) - 1;
        u64 Bu = in[u] & ~N2(1ULL << u);
        if (!Bu) return {1, 1};
        u64 Mu = all & ~(out[u] | in[u] | (1ULL << u));
        if (!Mu) return {0, 0};
        int vcnt = 0, tcnt = 0;
        for (u64 t = Mu; t; t &= t - 1) {
            int x = __builtin_ctzll(t);
            u64 om = out[x] & Mu;
            u64 r = (1ULL << x) | om;
            for (u64 s = om; s; s &= s - 1) r |= (out[__builtin_ctzll(s)] & Mu);
            if ((r & Mu) != Mu) continue;
            tcnt++;
            if ((N2(1ULL << x) & Bu) == Bu) vcnt++;
        }
        return {vcnt, tcnt};
    }
};

int main() {
    mt19937_64 rng(202612041);
    // 1. Deep smooth-energy SA on king-free SC alpha<=2 digraphs (n = 10, 12, 14, 16, 18)
    for (int allow_dig : {0, 1}) {
        for (int n : {10, 12, 14, 16}) {
            int best_valid = n;
            vector<u64> best_adj;
            long long total_evals = 0;
            for (int restart = 0; restart < 250 && best_valid > 0; restart++) {
                Digraph D(n);
                int half = n / 2;
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        bool same = (i < half && j < half) || (i >= half && j >= half);
                        if (same || (rng() % 100) < 60) {
                            int r = allow_dig ? (1 + rng() % 3) : (1 + rng() % 2);
                            if (r == 1 || r == 3) { D.out[i] |= (1ULL << j); D.in[j] |= (1ULL << i); }
                            if (r == 2 || r == 3) { D.out[j] |= (1ULL << i); D.in[i] |= (1ULL << j); }
                        }
                    }
                }
                auto eval = [&](const Digraph& G) -> double {
                    total_evals++;
                    if (!G.alpha_le_2()) return 10000.0;
                    int kings = 0, valid = 0;
                    double smooth = 0.0;
                    u64 all = (1ULL << n) - 1;
                    for (int u = 0; u < n; u++) {
                        if (G.N2(1ULL << u) == all) kings++;
                        auto [vc, tc] = G.alpha2_mcomp_stats(u);
                        if (vc > 0) { valid++; smooth += (double)vc / max(1, tc); }
                    }
                    if (kings > 0) return 500.0 + kings * 20.0 + valid;
                    if (!G.is_sc()) return 300.0 + valid * 10.0 + smooth;
                    return valid * 10.0 + smooth;
                };
                double cur = eval(D);
                for (int step = 0; step < 3000 && best_valid > 0; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    u64 ou = D.out[u], ov = D.out[v], iu = D.in[u], iv = D.in[v];
                    int r = rng() % (allow_dig ? 4 : 3);
                    D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u);
                    D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v);
                    if (r == 1 || r == 3) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); }
                    if (r == 2 || r == 3) { D.out[v] |= (1ULL << u); D.in[u] |= (1ULL << v); }
                    double nxt = eval(D);
                    if (nxt <= cur || (nxt < 300.0 && nxt <= cur + 3.0 && (rng() % 100) < 5)) {
                        cur = nxt;
                        if (cur < 300.0) {
                            int vcnt = (int)(cur / 10.0 + 1e-9);
                            if (vcnt < best_valid) {
                                best_valid = vcnt;
                                best_adj = D.out;
                            }
                        }
                    } else {
                        D.out[u] = ou; D.out[v] = ov; D.in[u] = iu; D.in[v] = iv;
                    }
                }
            }
            cout << "KF-SC alpha<=2 dig=" << allow_dig << " n=" << n
                 << " evals=" << total_evals << " min_valid_seeds=" << best_valid << "/" << n;
            if (!best_adj.empty() && best_valid <= 2) {
                cout << " adj=[";
                for (int i = 0; i < n; i++) cout << (i?",":"") << best_adj[i];
                cout << "]";
            }
            cout << "\n";
        }
    }
    return 0;
}
