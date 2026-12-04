#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, inn;
};

bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (D.inn[i] == 0) return false;
    return true;
}

bool is_sink_free(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (D.out[i] == 0) return false;
    return true;
}

bool is_oriented(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (D.out[i] & D.inn[i]) return false;
    return true;
}

vector<uint32_t> get_qks(const Digraph &D, int limit = 50000) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> r2(n), adj(n);
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | D.out[i], o = D.out[i];
        while (o) {
            int j = __builtin_ctz(o);
            o &= o - 1;
            r |= D.out[j];
        }
        r2[i] = r;
        adj[i] = (1u << i) | D.out[i] | D.inn[i];
    }
    vector<uint32_t> qks;
    auto dfs = [&](auto &self, int v, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if ((int)qks.size() >= limit) return;
        if (cov == all) {
            qks.push_back(cur);
        }
        if (v >= n) return;
        uint32_t rem = avail & (~((1u << v) - 1));
        if (cov != all) {
            uint32_t mc = cov, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                mc |= r2[u];
            }
            if (mc != all) return;
        }
        if (!rem) return;
        int u = __builtin_ctz(rem);
        self(self, u + 1, cur | (1u << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1u << u));
    };
    dfs(dfs, 0, 0, 0, all);
    return qks;
}

// Bipartite max matching from left_mask to right_mask using adj[]
int max_matching(int n, uint32_t left_mask, uint32_t right_mask, const vector<uint32_t> &adj) {
    int mr[32];
    memset(mr, -1, sizeof(mr));
    auto aug = [&](auto &self, int u, uint32_t &vis) -> bool {
        uint32_t cand = adj[u] & right_mask & ~vis;
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            vis |= (1u << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) {
                mr[v] = u;
                return true;
            }
        }
        return false;
    };
    int m = 0;
    uint32_t lm = left_mask;
    while (lm) {
        int u = __builtin_ctz(lm);
        lm &= lm - 1;
        uint32_t vis = 0;
        if (aug(aug, u, vis)) m++;
    }
    return m;
}

// Attack 1: Search for core H where for EVERY QK Q, U(Q) = V \ (Q U N+(Q)) has Hall deficiency > 0
// into V \ U(Q) via undirected edges of H!
// If best_def > 0, then H + k-leaves on EVERY vertex of H refutes Hd3 for EVERY QK!
int eval_U_core(const Digraph &D) {
    auto qks = get_qks(D, 10000);
    if (qks.empty() || (int)qks.size() >= 10000) return -1;
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> undir(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    int min_def = 999;
    int num_zero = 0;
    for (uint32_t q : qks) {
        uint32_t d1 = q, t = q;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            d1 |= D.out[u];
        }
        uint32_t U = all & ~d1;
        int szU = __builtin_popcount(U);
        int mm = max_matching(n, U, d1, undir);
        int def = szU - mm;
        if (def < min_def) min_def = def;
        if (def == 0) num_zero++;
    }
    // Return score to MAXIMIZE: if min_def > 0, huge win! Otherwise minimize num_zero.
    if (min_def > 0) return 1000000 + min_def * 1000;
    return -num_zero;
}

// Attack 2: Direct SA on Hd3 (undirected dist <= 3 Hall) on source-free digraphs
pair<int,int> eval_hd3(const Digraph &D) {
    auto qks = get_qks(D, 8000);
    if (qks.empty() || (int)qks.size() >= 8000) return {-1, 99999};
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> undir(n), d3(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    for (int i = 0; i < n; i++) {
        uint32_t s1 = undir[i];
        uint32_t s2 = s1, t = s1;
        while (t) { int j = __builtin_ctz(t); t &= t - 1; s2 |= undir[j]; }
        uint32_t s3 = s2; t = s2;
        while (t) { int j = __builtin_ctz(t); t &= t - 1; s3 |= undir[j]; }
        d3[i] = s3 & ~(1u << i);
    }
    int min_def = 999;
    int num_ok = 0;
    for (uint32_t q : qks) {
        int sz = __builtin_popcount(q);
        int mm = max_matching(n, q, all & ~q, d3);
        int def = sz - mm;
        if (def < min_def) min_def = def;
        if (def == 0) num_ok++;
    }
    return {min_def, num_ok};
}

// Attack 3: Tight digraphs (min_qk == floor(n/2)) failing H2_allmin or H1_any
struct TightRes {
    int min_qk;
    bool h2_allmin;
    bool h1_any;
    int h2_min_fail_def; // max def among min QKs for H2
    int h1_best_def;     // min def among all QKs for H1
};

TightRes eval_tight(const Digraph &D) {
    auto qks = get_qks(D, 15000);
    if (qks.empty() || (int)qks.size() >= 15000) return {-1, true, true, 0, 0};
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    int min_qk = 999;
    for (uint32_t q : qks) min_qk = min(min_qk, __builtin_popcount(q));
    vector<uint32_t> undir(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    int h2_max_def = 0;
    int h1_best_def = 999;
    for (uint32_t q : qks) {
        int sz = __builtin_popcount(q);
        int m1 = max_matching(n, q, all & ~q, D.inn);
        h1_best_def = min(h1_best_def, sz - m1);
        if (sz == min_qk) {
            int m2 = max_matching(n, q, all & ~q, undir);
            h2_max_def = max(h2_max_def, sz - m2);
        }
    }
    return {min_qk, h2_max_def == 0, h1_best_def == 0, h2_max_def, h1_best_def};
}

Digraph random_sf(int n, double p, bool oriented, mt19937 &rng) {
    Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
    uniform_real_distribution<double> U(0, 1);
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (oriented) {
                double r = U(rng);
                if (r < p / 2) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; }
                else if (r < p) { D.out[v] |= 1u << u; D.inn[u] |= 1u << v; }
            } else {
                if (U(rng) < p) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; }
                if (U(rng) < p) { D.out[v] |= 1u << u; D.inn[u] |= 1u << v; }
            }
        }
    }
    // Fix sources
    for (int v = 0; v < n; v++) {
        if (D.inn[v] == 0) {
            int u = rng() % n;
            while (u == v) u = rng() % n;
            if (oriented && ((D.out[v] >> u) & 1)) {
                D.out[v] &= ~(1u << u); D.inn[u] &= ~(1u << v);
            }
            D.out[u] |= 1u << v; D.inn[v] |= 1u << u;
        }
    }
    return D;
}

void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " out=[";
    for (int i = 0; i < D.n; i++) cout << D.out[i] << (i + 1 < D.n ? "," : "");
    cout << "]\n";
}

int main() {
    mt19937 rng(20261204);

    cout << "=== ATTACK 1: U(Q) Hall Core Search (n=5..12) ===" << endl;
    bool found_u = false;
    for (int n = 5; n <= 12 && !found_u; n++) {
        int best_sc = -999999;
        for (int restart = 0; restart < 30 && !found_u; restart++) {
            Digraph D = random_sf(n, 0.25 + 0.1 * (restart % 4), restart % 2 == 0, rng);
            int cur_sc = eval_U_core(D);
            for (int step = 0; step < 600 && !found_u; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if ((D2.out[u] >> v) & 1) {
                    D2.out[u] &= ~(1u << v); D2.inn[v] &= ~(1u << u);
                } else {
                    D2.out[u] |= (1u << v); D2.inn[v] |= (1u << u);
                }
                if (!is_sf(D2)) continue;
                int sc2 = eval_U_core(D2);
                if (sc2 >= cur_sc || (rng() % 100 < 5)) {
                    D = D2; cur_sc = sc2;
                }
                if (cur_sc > best_sc) best_sc = cur_sc;
                if (cur_sc >= 1000000) {
                    cout << "FOUND U(Q) CORE FAILING HALL AT n=" << n << " sc=" << cur_sc << "!\n";
                    print_digraph(D);
                    found_u = true;
                }
            }
        }
        cout << "  n=" << n << " best_score=" << best_sc << endl;
    }

    cout << "\n=== ATTACK 2: Direct SA on Hd3 (n=8..16) ===" << endl;
    bool found_hd3 = false;
    for (int n : {8, 10, 12, 14, 16}) {
        if (found_hd3) break;
        int best_def = 0, best_ok = 999999;
        for (int restart = 0; restart < 20 && !found_hd3; restart++) {
            Digraph D = random_sf(n, 0.18 + 0.08 * (restart % 4), restart % 2 == 0, rng);
            auto cur = eval_hd3(D);
            if (cur.first < 0) continue;
            for (int step = 0; step < 400 && !found_hd3; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if ((D2.out[u] >> v) & 1) {
                    D2.out[u] &= ~(1u << v); D2.inn[v] &= ~(1u << u);
                } else {
                    D2.out[u] |= (1u << v); D2.inn[v] |= (1u << u);
                }
                if (!is_sf(D2)) continue;
                auto r2 = eval_hd3(D2);
                if (r2.first < 0) continue;
                if (r2.first > cur.first || (r2.first == cur.first && r2.second <= cur.second) || (rng() % 100 < 5)) {
                    D = D2; cur = r2;
                }
                if (cur.first > best_def || (cur.first == best_def && cur.second < best_ok)) {
                    best_def = cur.first; best_ok = cur.second;
                }
                if (cur.first > 0) {
                    cout << "FOUND Hd3 COUNTEREXAMPLE AT n=" << n << " min_def=" << cur.first << "!\n";
                    print_digraph(D);
                    found_hd3 = true;
                }
            }
        }
        cout << "  n=" << n << " best_min_def=" << best_def << " min_num_ok=" << best_ok << endl;
    }

    cout << "\n=== ATTACK 3: Tight Digraphs (min_qk == floor(n/2)) H2_allmin & H1_any (n=6..12) ===" << endl;
    for (int n = 6; n <= 12; n++) {
        int target = n / 2;
        int tight_seen = 0, h2_fails = 0, h1_fails = 0;
        for (int restart = 0; restart < 40; restart++) {
            Digraph D = random_sf(n, 0.15 + 0.1 * (restart % 4), restart % 2 == 0, rng);
            auto cur = eval_tight(D);
            if (cur.min_qk < 0) continue;
            auto score = [&](const TightRes &r) {
                return r.min_qk * 1000 + r.h2_min_fail_def * 100 + r.h1_best_def * 100;
            };
            int cur_sc = score(cur);
            for (int step = 0; step < 500; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if ((D2.out[u] >> v) & 1) {
                    D2.out[u] &= ~(1u << v); D2.inn[v] &= ~(1u << u);
                } else {
                    D2.out[u] |= (1u << v); D2.inn[v] |= (1u << u);
                }
                if (!is_sf(D2)) continue;
                auto r2 = eval_tight(D2);
                if (r2.min_qk < 0) continue;
                if (r2.min_qk >= target) {
                    tight_seen++;
                    if (!r2.h2_allmin) {
                        h2_fails++;
                        if (h2_fails == 1) {
                            cout << "  [!!!] TIGHT H2_allmin FAIL at n=" << n << " min_qk=" << r2.min_qk
                                 << " h2_def=" << r2.h2_min_fail_def << " h1_any=" << r2.h1_any << "\n";
                            print_digraph(D2);
                        }
                    }
                    if (!r2.h1_any) {
                        h1_fails++;
                        if (h1_fails == 1) {
                            cout << "  [!!!] TIGHT H1_any FAIL at n=" << n << " min_qk=" << r2.min_qk
                                 << " h1_def=" << r2.h1_best_def << " h2_allmin=" << r2.h2_allmin << "\n";
                            print_digraph(D2);
                        }
                    }
                }
                int sc2 = score(r2);
                if (sc2 >= cur_sc || (rng() % 100 < 8)) {
                    D = D2; cur = r2; cur_sc = sc2;
                }
            }
        }
        cout << "  n=" << n << " (target=" << target << "): tight_seen=" << tight_seen
             << " h2_allmin_fails=" << h2_fails << " h1_any_fails=" << h1_fails << endl;
    }
    return 0;
}
