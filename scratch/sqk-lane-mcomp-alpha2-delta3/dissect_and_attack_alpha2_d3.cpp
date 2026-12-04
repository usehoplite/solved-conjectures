#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    Digraph(const vector<u64>& adj) : n(adj.size()), out(adj), in(adj.size(), 0) {
        for (int u = 0; u < n; u++)
            for (u64 t = out[u]; t; t &= t - 1)
                in[__builtin_ctzll(t)] |= (1ULL << u);
    }
    u64 N2(u64 S) const {
        u64 r = S;
        for (u64 t = S; t; t &= t - 1) {
            int u = __builtin_ctzll(t);
            r |= out[u];
            for (u64 s = out[u]; s; s &= s - 1) r |= out[__builtin_ctzll(s)];
        }
        return r;
    }
    int alpha_num() const {
        // Exact independence number for n <= 20
        int best = 0;
        function<void(int, u64, int)> dfs = [&](int u, u64 forb, int sz) {
            if (sz > best) best = sz;
            if (u == n) return;
            if (sz + (n - u) <= best) return;
            if (!((forb >> u) & 1ULL))
                dfs(u + 1, forb | out[u] | in[u] | (1ULL << u), sz + 1);
            dfs(u + 1, forb, sz);
        };
        dfs(0, 0, 0);
        return best;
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
    // For alpha <= 2: returns (n_valid_kings, n_total_kings)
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
    // 1. Dissect n11_k2 and n12_k4
    vector<pair<string, vector<u64>>> wits = {
        {"n11_k2", {112,224,1800,163,1796,340,660,788,1096,1323,235}},
        {"n12_k4", {2304,25,3081,3104,1321,704,662,1046,736,2198,832,1376}}
    };
    for (auto& [name, adj] : wits) {
        Digraph D(adj);
        cout << name << ": alpha=" << D.alpha_num() << " SC=" << D.is_sc() << "\n";
        for (int u = 0; u < D.n; u++) {
            int din = __builtin_popcountll(D.in[u]);
            if (din == 3) {
                u64 Bu = D.in[u] & ~D.N2(1ULL << u);
                cout << "  argmin u=" << u << " d+=" << __builtin_popcountll(D.out[u]) << " B(u)={";
                for (int v = 0; v < D.n; v++) if ((Bu >> v) & 1ULL) cout << v << ",";
                cout << "}\n";
            }
        }
    }

    // 2. Attack ANY argmin d^- on alpha<=2 with delta^- = 3 (k = 2, 3 vertices of d^- = 3)
    mt19937_64 rng(314159);
    for (int n : {11, 12, 13}) {
        for (int k : {2, 3}) {
            bool found = false;
            int best_v = k;
            for (int restart = 0; restart < 250 && !found; restart++) {
                Digraph D(n);
                // Start with co-bipartite oriented digraph
                int half = n / 2;
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        bool same = (i < half && j < half) || (i >= half && j >= half);
                        if (same || (rng() % 100) < 60) {
                            if (rng() & 1) { D.out[i] |= (1ULL << j); D.in[j] |= (1ULL << i); }
                            else { D.out[j] |= (1ULL << i); D.in[i] |= (1ULL << j); }
                        }
                    }
                }
                auto eval = [&](const Digraph& G) -> double {
                    if (!G.alpha_le_2()) return 10000.0;
                    int pen = 0;
                    for (int u = 0; u < n; u++) {
                        int d = __builtin_popcountll(G.in[u]);
                        if (u < k && d != 3) pen += 20 * abs(d - 3);
                        if (u >= k && d < 4) pen += 20 * (4 - d);
                    }
                    if (pen > 0) return 500.0 + pen;
                    int valid = 0;
                    double smooth = 0.0;
                    for (int u = 0; u < k; u++) {
                        auto [vc, tc] = G.alpha2_mcomp_stats(u);
                        if (vc > 0) { valid++; smooth += (double)vc / max(1, tc); }
                    }
                    return valid * 10.0 + smooth;
                };
                double cur = eval(D);
                for (int step = 0; step < 3000 && !found; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    u64 ou = D.out[u], ov = D.out[v], iu = D.in[u], iv = D.in[v];
                    int r = rng() % 3;
                    D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u);
                    D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v);
                    if (r == 1) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); }
                    else if (r == 2) { D.out[v] |= (1ULL << u); D.in[u] |= (1ULL << v); }
                    double nxt = eval(D);
                    if (nxt <= cur || (nxt < 1000.0 && nxt <= cur + 2.5 && (rng() % 100) < 5)) {
                        cur = nxt;
                        if (cur < 500.0) {
                            int vcnt = (int)(cur / 10.0 + 1e-9);
                            if (vcnt < best_v) best_v = vcnt;
                            if (vcnt == 0) {
                                found = true;
                                cout << "[REFUTED ANY argmin d^- on alpha<=2 at delta^-=3!] n=" << n
                                     << " k=" << k << " SC=" << D.is_sc() << "\n  adj = [";
                                for (int i = 0; i < n; i++) cout << (i?",":"") << D.out[i];
                                cout << "]\n";
                            }
                        }
                    } else {
                        D.out[u] = ou; D.out[v] = ov; D.in[u] = iu; D.in[v] = iv;
                    }
                }
            }
            cout << "alpha<=2 ANY-argmin-d3 n=" << n << " k=" << k << ": best_valid=" << best_v << "/" << k << "\n";
        }
    }

    // 3. Smooth-energy SA for EMPTY M-Completion on KING-FREE alpha<=2 digraphs (n = 10, 12, 14, 16)
    for (int n : {10, 12, 14, 16}) {
        int best_valid = n;
        for (int restart = 0; restart < 120 && best_valid > 0; restart++) {
            Digraph D(n);
            int half = n / 2;
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    bool same = (i < half && j < half) || (i >= half && j >= half);
                    if (same || (rng() % 100) < 55) {
                        if (rng() & 1) { D.out[i] |= (1ULL << j); D.in[j] |= (1ULL << i); }
                        else { D.out[j] |= (1ULL << i); D.in[i] |= (1ULL << j); }
                    }
                }
            }
            auto eval = [&](const Digraph& G) -> double {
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
                return valid * 10.0 + smooth;
            };
            double cur = eval(D);
            for (int step = 0; step < 2500 && best_valid > 0; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                u64 ou = D.out[u], ov = D.out[v], iu = D.in[u], iv = D.in[v];
                int r = rng() % 3;
                D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u);
                D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v);
                if (r == 1) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); }
                else if (r == 2) { D.out[v] |= (1ULL << u); D.in[u] |= (1ULL << v); }
                double nxt = eval(D);
                if (nxt <= cur || (nxt < 500.0 && nxt <= cur + 3.0 && (rng() % 100) < 5)) {
                    cur = nxt;
                    if (cur < 500.0) {
                        int vcnt = (int)(cur / 10.0 + 1e-9);
                        if (vcnt < best_valid) best_valid = vcnt;
                    }
                } else {
                    D.out[u] = ou; D.out[v] = ov; D.in[u] = iu; D.in[v] = iv;
                }
            }
        }
        cout << "King-free alpha<=2 EMPTY-MComp n=" << n << ": min_valid_seeds = " << best_valid << "/" << n << "\n";
    }
    return 0;
}
