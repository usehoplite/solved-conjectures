#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n_ = 0) : n(n_) { for (int i = 0; i < 20; ++i) out[i] = in[i] = 0; }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void remove_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    bool is_sink_free() const { for (int i = 0; i < n; ++i) if (!out[i]) return false; return true; }
    bool is_oriented() const { for (int i = 0; i < n; ++i) if (out[i] & in[i]) return false; return true; }
    bool is_sc() const {
        uint32_t all = (1u << n) - 1;
        for (int dir = 0; dir < 2; ++dir) {
            uint32_t vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = (dir ? in[u] : out[u]) & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all) return false;
        }
        return true;
    }
};

struct QKInfo {
    vector<uint32_t> qks;
    int min_sz;
    uint32_t reach1[20], reach2[20];
};

QKInfo enum_qks(const Digraph& D) {
    QKInfo res;
    res.min_sz = D.n + 1;
    uint32_t adj[20];
    uint32_t all_m = (1u << D.n) - 1;
    for (int i = 0; i < D.n; ++i) {
        res.reach1[i] = (1u << i) | D.out[i];
        uint32_t r = res.reach1[i];
        uint32_t o = D.out[i];
        while (o) { int j = __builtin_ctz(o); o &= o - 1; r |= D.out[j]; }
        res.reach2[i] = r;
        adj[i] = (1u << i) | D.out[i] | D.in[i];
    }
    auto dfs = [&](auto&& self, int v, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if (cov == all_m) {
            res.qks.push_back(cur);
            int sz = __builtin_popcount(cur);
            if (sz < res.min_sz) res.min_sz = sz;
        }
        if (v >= D.n) return;
        uint32_t rem = avail & (~((1u << v) - 1));
        if (cov != all_m) {
            uint32_t mc = cov, t = rem;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; mc |= res.reach2[u]; }
            if (mc != all_m) return;
        }
        if (!rem) return;
        int u = __builtin_ctz(rem);
        self(self, u + 1, cur | (1u << u), cov | res.reach2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1u << u));
    };
    dfs(dfs, 0, 0, 0, all_m);
    return res;
}

int max_match(int n, uint32_t q_mask, const uint32_t nb[20]) {
    int mr[20]; for (int i = 0; i < n; ++i) mr[i] = -1;
    uint32_t vmq = ((1u << n) - 1) & ~q_mask;
    auto aug = [&](auto&& self, int u, uint32_t& vis) -> bool {
        uint32_t cand = nb[u] & vmq & ~vis;
        while (cand) {
            int v = __builtin_ctz(cand); cand &= cand - 1;
            vis |= (1u << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) { mr[v] = u; return true; }
        }
        return false;
    };
    int m = 0; uint32_t qm = q_mask;
    while (qm) { int u = __builtin_ctz(qm); qm &= qm - 1; uint32_t vis = 0; if (aug(aug, u, vis)) m++; }
    return m;
}

int main() {
    mt19937_64 rng(777);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. Check out-kernel minimum QKs across 40,000 random digraphs (oriented & general, n=5..10)
    long long outk_min_total = 0, outk_h1_fail = 0, outk_h2_fail = 0;
    Digraph sample_outk_h1(0);
    for (int ori = 0; ori <= 1; ++ori) {
        for (int n : {6, 7, 8, 9}) {
            for (int t = 0; t < 4000; ++t) {
                Digraph D(n);
                double p = 0.25 + 0.15 * (t % 3);
                if (ori) {
                    for (int i = 0; i < n; ++i)
                        for (int j = i + 1; j < n; ++j) {
                            double r = U(rng);
                            if (r < p * 0.5) D.add_arc(i, j);
                            else if (r < p) D.add_arc(j, i);
                        }
                } else {
                    for (int i = 0; i < n; ++i)
                        for (int j = 0; j < n; ++j)
                            if (i != j && U(rng) < p) D.add_arc(i, j);
                }
                if (!D.is_source_free()) continue;
                auto qi = enum_qks(D);
                uint32_t all_m = (1u << n) - 1;
                uint32_t nb2[20];
                for (int i = 0; i < n; ++i) nb2[i] = D.out[i] | D.in[i];
                for (uint32_t q : qi.qks) {
                    if (__builtin_popcount(q) != qi.min_sz) continue;
                    // Check if q is an out-kernel (1-dominates all of V)
                    uint32_t cov1 = 0, tq = q;
                    while (tq) { int u = __builtin_ctz(tq); tq &= tq - 1; cov1 |= qi.reach1[u]; }
                    if (cov1 == all_m) {
                        outk_min_total++;
                        int m1 = max_match(n, q, D.in);
                        int m2 = max_match(n, q, nb2);
                        if (m1 < qi.min_sz) {
                            outk_h1_fail++;
                            if (sample_outk_h1.n == 0) sample_outk_h1 = D;
                        }
                        if (m2 < qi.min_sz) outk_h2_fail++;
                    }
                }
            }
        }
    }
    cout << "Out-kernel minimum QKs tested: " << outk_min_total
         << " | H1_fail=" << outk_h1_fail << " | H2_fail=" << outk_h2_fail << "\n";
    if (sample_outk_h1.n > 0) {
        cout << "  Sample out-kernel min QK failing H1 (n=" << sample_outk_h1.n << "): out=[";
        for (int i = 0; i < sample_outk_h1.n; ++i) cout << (i ? "," : "") << sample_outk_h1.out[i];
        cout << "]\n";
    }

    // 2. Hunt specifically for TIGHT digraphs (min_qk == n/2) via SA on n=6, 7, 8, 9, 10!
    // Goal: first find lots of tight digraphs (especially connected ones!), then check H1_any, H1_allmin, H2_any, H2_allmin!
    cout << "\n--- TIGHT DIGRAPH HUNT (min_qk == floor(n/2)) ---\n";
    for (int ori = 1; ori >= 0; --ori) {
        for (int n : {6, 7, 8, 9, 10}) {
            int found_tight = 0, tight_h1_any_fail = 0, tight_h1_allmin_fail = 0, tight_h2_any_fail = 0, tight_h2_allmin_fail = 0;
            Digraph sample_fail(0);
            int target_k = n / 2;
            uniform_int_distribution<int> V(0, n - 1);

            for (int restart = 0; restart < 120; ++restart) {
                // Start from sparse cycle / union of C4s / random sparse
                Digraph D(n);
                if (restart % 3 == 0) {
                    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                } else if (restart % 3 == 1) {
                    // C4 + rest
                    for (int i = 0; i + 3 < n; i += 4) {
                        D.add_arc(i, i+1); D.add_arc(i+1, i+2); D.add_arc(i+2, i+3); D.add_arc(i+3, i);
                    }
                    for (int i = (n / 4) * 4; i < n; ++i) D.add_arc(i, (i + 1 < n ? i + 1 : 0));
                    if (!D.is_source_free()) for (int i = 0; i < n; ++i) if (!D.in[i]) D.add_arc((i + n - 1) % n, i);
                } else {
                    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                    for (int e = 0; e < n; ++e) {
                        int u = V(rng), v = V(rng);
                        if (u != v && (!ori || !D.has_arc(v, u))) D.add_arc(u, v);
                    }
                }
                auto eval_tight = [&](const Digraph& G, int& h1_any, int& h1_all, int& h2_any, int& h2_all, int& best_h1_def) -> int {
                    auto qi = enum_qks(G);
                    uint32_t nb2[20];
                    for (int i = 0; i < G.n; ++i) nb2[i] = G.out[i] | G.in[i];
                    h1_any = 0; h1_all = 1; h2_any = 0; h2_all = 1; best_h1_def = 99;
                    for (uint32_t q : qi.qks) {
                        int sz = __builtin_popcount(q);
                        int m1 = max_match(G.n, q, G.in);
                        int m2 = max_match(G.n, q, nb2);
                        best_h1_def = min(best_h1_def, sz - m1);
                        if (m1 == sz) h1_any = 1; else if (sz == qi.min_sz) h1_all = 0;
                        if (m2 == sz) h2_any = 1; else if (sz == qi.min_sz) h2_all = 0;
                    }
                    return qi.min_sz;
                };

                int h1a, h1m, h2a, h2m, bdef;
                int cur_min = eval_tight(D, h1a, h1m, h2a, h2m, bdef);
                double cur_sc = 30.0 * cur_min + 20.0 * bdef + (1 - h1m) * 5.0;

                for (int step = 0; step < 150; ++step) {
                    int u = V(rng), v = V(rng);
                    if (u == v) continue;
                    Digraph nxt = D;
                    if (ori) {
                        if (nxt.has_arc(u, v)) { nxt.remove_arc(u, v); if (U(rng) < 0.4) nxt.add_arc(v, u); }
                        else if (nxt.has_arc(v, u)) { nxt.remove_arc(v, u); if (U(rng) < 0.4) nxt.add_arc(u, v); }
                        else nxt.add_arc(u, v);
                    } else {
                        if (nxt.has_arc(u, v)) nxt.remove_arc(u, v);
                        else nxt.add_arc(u, v);
                    }
                    if (!nxt.is_source_free()) continue;
                    int nh1a, nh1m, nh2a, nh2m, nbdef;
                    int nmin = eval_tight(nxt, nh1a, nh1m, nh2a, nh2m, nbdef);
                    if (nmin == target_k) {
                        found_tight++;
                        if (!nh1a) { tight_h1_any_fail++; if (sample_fail.n == 0) sample_fail = nxt; }
                        if (!nh1m) tight_h1_allmin_fail++;
                        if (!nh2a) tight_h2_any_fail++;
                        if (!nh2m) tight_h2_allmin_fail++;
                    }
                    double nsc = 30.0 * nmin + 20.0 * nbdef + (1 - nh1m) * 5.0;
                    if (nsc >= cur_sc || U(rng) < exp((nsc - cur_sc) / 2.0)) {
                        D = nxt; cur_sc = nsc;
                    }
                }
            }
            cout << (ori ? "Ori" : "Gen") << " n=" << n << " (target min_qk=" << target_k << "): tight_hits=" << found_tight
                 << " | H1_any_fail=" << tight_h1_any_fail << " H1_allmin_fail=" << tight_h1_allmin_fail
                 << " | H2_any_fail=" << tight_h2_any_fail << " H2_allmin_fail=" << tight_h2_allmin_fail << "\n";
            if (sample_fail.n > 0) {
                cout << "  TIGHT H1_any FAIL (n=" << sample_fail.n << ", sf=" << sample_fail.is_sink_free() << ", sc=" << sample_fail.is_sc() << "): out=[";
                for (int i = 0; i < sample_fail.n; ++i) cout << (i ? "," : "") << sample_fail.out[i];
                cout << "]\n";
            }
        }
    }
    return 0;
}
