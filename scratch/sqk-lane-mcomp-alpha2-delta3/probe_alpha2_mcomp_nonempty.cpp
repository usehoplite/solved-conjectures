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
    // For alpha<=2, D[M(u)] is semicomplete, so QKs of D[M(u)] are EXACTLY singletons {x} where x is a king of D[M(u)]!
    bool has_valid_mcomp_alpha2(int u) const {
        u64 all = (1ULL << n) - 1;
        u64 N2u = N2(1ULL << u);
        u64 Bu = in[u] & ~N2u;
        if (!Bu) return true;
        u64 Mu = all & ~(out[u] | in[u] | (1ULL << u));
        if (!Mu) return false;
        for (u64 t = Mu; t; t &= t - 1) {
            int x = __builtin_ctzll(t);
            // Check king of D[Mu]
            u64 om = out[x] & Mu;
            u64 r = (1ULL << x) | om;
            for (u64 s = om; s; s &= s - 1) r |= (out[__builtin_ctzll(s)] & Mu);
            if ((r & Mu) != Mu) continue;
            if ((N2(1ULL << x) & Bu) == Bu) return true;
        }
        return false;
    }
};

int main() {
    // 1. Verify Z4_Canon_Strict20
    vector<u64> z20 = {638984,233473,405506,811012,846470,644380,244265,423235,428105,790915,598550,214060,232464,399648,795456,607872,148368,296496,531552,76224};
    Digraph D20(z20);
    cout << "=== Z4_Canon_Strict20 ===\n";
    cout << "alpha<=2: " << D20.alpha_le_2() << "\n";
    int valid_cnt = 0;
    for (int u = 0; u < 20; u++) if (D20.has_valid_mcomp_alpha2(u)) valid_cnt++;
    cout << "valid M-Completion seeds: " << valid_cnt << "/20\n";
    u64 all20 = (1ULL << 20) - 1;
    for (int u = 0; u < 4; u++) {
        u64 M = all20 & ~(D20.out[u] | D20.in[u] | (1ULL << u));
        u64 Bu = D20.in[u] & ~D20.N2(1ULL << u);
        int max_d = -1;
        for (u64 t = M; t; t &= t - 1) max_d = max(max_d, __builtin_popcountll(D20.out[__builtin_ctzll(t)] & M));
        cout << "  u=" << u << " |B|=" << __builtin_popcountll(Bu) << " (u+1 in B: " << (((Bu>>((u+1)%4))&1)) << ") |M|=" << __builtin_popcountll(M) << " max_d=" << max_d << " max_deg_kings: ";
        for (u64 t = M; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            if (__builtin_popcountll(D20.out[v] & M) == max_d) {
                bool cov_next = ((D20.N2(1ULL << v) >> ((u+1)%4)) & 1ULL);
                cout << v << "(cov_next=" << cov_next << ") ";
            }
        }
        cout << "\n";
    }

    // 2. Test candidate seed rules on alpha<=2 SA!
    // Specifically: can ANY argmin d^-(u) fail on alpha<=2?
    // Can argmax |M(u)| (min total degree) fail on alpha<=2?
    // Can a vertex with M(u) maximal fail?
    mt19937_64 rng(999);
    for (int rule = 0; rule < 3; rule++) {
        // rule 0: ALL argmax |M(u)| fail (min total degree)
        // rule 1: ANY argmin d^-(u) fails (all argmin d^- fail) on alpha<=2
        // rule 2: ALL vertices fail (empty M-Completion on alpha<=2!)
        string rname = (rule == 0) ? "ALL_argmax_|M|" : (rule == 1 ? "ANY_argmin_d-" : "EMPTY_MComp_alpha2");
        int best_metric = 1000;
        vector<u64> best_adj;
        for (int n : {10, 12, 14}) {
            for (int restart = 0; restart < 150 && best_metric > 0; restart++) {
                // Generate random alpha<=2 digraph by taking a 2-clique-cover!
                // Wait: alpha(D)<=2 iff complement is triangle-free!
                // Easy dense family: union of two cliques (co-bipartite) + general triangle-free complement via SA!
                Digraph D(n);
                int half = n / 2;
                // Start with co-bipartite (complete on 0..half-1 and half..n-1, random between)
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        bool same_side = (i < half && j < half) || (i >= half && j >= half);
                        if (same_side || (rng() % 100) < 55) {
                            if (rng() & 1) { D.out[i] |= (1ULL << j); D.in[j] |= (1ULL << i); }
                            else { D.out[j] |= (1ULL << i); D.in[i] |= (1ULL << j); }
                        }
                    }
                }
                auto eval = [&](const Digraph& G) -> int {
                    if (!G.alpha_le_2()) return 10000;
                    u64 all = (1ULL << n) - 1;
                    if (rule == 0) {
                        int maxM = -1;
                        for (int u = 0; u < n; u++) {
                            int m = __builtin_popcountll(all & ~(G.out[u] | G.in[u] | (1ULL << u)));
                            maxM = max(maxM, m);
                        }
                        int valid = 0, cnt = 0;
                        for (int u = 0; u < n; u++) {
                            int m = __builtin_popcountll(all & ~(G.out[u] | G.in[u] | (1ULL << u)));
                            if (m == maxM) {
                                cnt++;
                                if (G.has_valid_mcomp_alpha2(u)) valid++;
                            }
                        }
                        return valid * 10 + (cnt > 1 ? 1 : 0);
                    } else if (rule == 1) {
                        int minD = 100;
                        for (int u = 0; u < n; u++) minD = min(minD, __builtin_popcountll(G.in[u]));
                        if (minD < 3) return 500 + (3 - minD) * 50;
                        int valid = 0;
                        for (int u = 0; u < n; u++) {
                            if (__builtin_popcountll(G.in[u]) == minD) {
                                if (G.has_valid_mcomp_alpha2(u)) valid++;
                            }
                        }
                        return valid * 10;
                    } else {
                        int valid = 0;
                        for (int u = 0; u < n; u++) if (G.has_valid_mcomp_alpha2(u)) valid++;
                        return valid;
                    }
                };
                int cur = eval(D);
                if (cur < best_metric) { best_metric = cur; best_adj = D.out; }
                for (int step = 0; step < 2000 && best_metric > 0; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    u64 old_ou = D.out[u], old_ov = D.out[v], old_iu = D.in[u], old_iv = D.in[v];
                    int r = rng() % 3; // 0: none, 1: u->v, 2: v->u
                    D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u);
                    D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v);
                    if (r == 1) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); }
                    else if (r == 2) { D.out[v] |= (1ULL << u); D.in[u] |= (1ULL << v); }
                    int nxt = eval(D);
                    if (nxt <= cur || (nxt < 500 && nxt <= cur + 10 && (rng() % 100) < 5)) {
                        cur = nxt;
                        if (cur < best_metric) { best_metric = cur; best_adj = D.out; }
                        if ((rule < 2 && cur < 10) || (rule == 2 && cur == 0)) {
                            best_metric = 0;
                            cout << "[REFUTED " << rname << " on alpha<=2!] n=" << n << "\n  adj = [";
                            for (int i = 0; i < n; i++) cout << (i?",":"") << D.out[i];
                            cout << "]\n";
                        }
                    } else {
                        D.out[u] = old_ou; D.out[v] = old_ov; D.in[u] = old_iu; D.in[v] = old_iv;
                    }
                }
            }
        }
        cout << "Rule " << rname << " on alpha<=2: best_metric = " << best_metric << "\n";
    }
    return 0;
}
