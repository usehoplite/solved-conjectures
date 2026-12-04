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

bool is_connected_undir(const Digraph &D) {
    uint32_t all = (1u << D.n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = (D.out[u] | D.inn[u]) & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == all;
}

vector<uint32_t> get_qks(const Digraph &D, int limit = 30000) {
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

void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " conn=" << is_connected_undir(D)
         << " ori=" << is_oriented(D) << " sink_free=" << is_sink_free(D) << " out=[";
    for (int i = 0; i < D.n; i++) cout << D.out[i] << (i + 1 < D.n ? "," : "");
    cout << "]\n";
}

// Build a tight seed digraph on n vertices (min_qk == floor(n/2))
Digraph make_tight_seed(int n, int mode) {
    Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; };
    if (mode == 0) {
        // Disjoint C_2's + one C_3 if odd
        int i = 0;
        while (i + 2 <= n - (n % 2 == 1 ? 3 : 0)) {
            add(i, i + 1); add(i + 1, i);
            i += 2;
        }
        if (n % 2 == 1) {
            add(i, i + 1); add(i + 1, i + 2); add(i + 2, i);
        }
    } else if (mode == 1) {
        // Disjoint C_4's + C_2 or C_3 or C_5
        int i = 0;
        while (i + 4 <= n && (n - (i + 4) != 1)) {
            add(i, i + 1); add(i + 1, i + 2); add(i + 2, i + 3); add(i + 3, i);
            i += 4;
        }
        int rem = n - i;
        if (rem == 2) { add(i, i+1); add(i+1, i); }
        else if (rem == 3) { add(i, i+1); add(i+1, i+2); add(i+2, i); }
        else if (rem == 5) { for (int k=0;k<5;k++) add(i+k, i+(k+1)%5); }
    } else {
        // C_4's with sinks? No, C_2 + 1 leaf = 3 vertices, min_qk=1; C_4 = 4v, min_qk=2; C_7 = 7v, min_qk=3
        // Let's use a directed cycle C_n if n%3 != 0 (wait: min_qk(C_n) = ceil(n/3) < floor(n/2) for n>=6).
        // Better: functional digraph with 2-cycles and leaves, or C_4's linked by one-way arcs!
        int i = 0;
        while (i + 4 <= n && (n - (i + 4) != 1)) {
            add(i, i + 1); add(i + 1, i + 2); add(i + 2, i + 3); add(i + 3, i);
            if (i > 0) add(i - 4, i); // connect components
            i += 4;
        }
        int rem = n - i;
        if (rem == 2) { add(i, i+1); add(i+1, i); if (i>0) add(i-4, i); }
        else if (rem == 3) { add(i, i+1); add(i+1, i+2); add(i+2, i); if (i>0) add(i-4, i); }
        else if (rem == 5) { for (int k=0;k<5;k++) add(i+k, i+(k+1)%5); if (i>0) add(i-4, i); }
    }
    return D;
}

struct TightRes {
    int min_qk;
    int h2_max_def;
    int h1_best_def;
    int num_min_qks;
};

TightRes eval_tight(const Digraph &D) {
    auto qks = get_qks(D, 20000);
    if (qks.empty() || (int)qks.size() >= 20000) return {-1, 0, 0, 0};
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    int min_qk = 999;
    for (uint32_t q : qks) min_qk = min(min_qk, __builtin_popcount(q));
    vector<uint32_t> undir(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    int h2_max_def = 0;
    int h1_best_def = 999;
    int num_min = 0;
    for (uint32_t q : qks) {
        int sz = __builtin_popcount(q);
        int m1 = max_matching(n, q, all & ~q, D.inn);
        h1_best_def = min(h1_best_def, sz - m1);
        if (sz == min_qk) {
            num_min++;
            int m2 = max_matching(n, q, all & ~q, undir);
            h2_max_def = max(h2_max_def, sz - m2);
        }
    }
    return {min_qk, h2_max_def, h1_best_def, num_min};
}

int main() {
    mt19937 rng(1337);

    cout << "=== TARGET 2: Tight-Digraph SA from Tight Seeds (n=6..14) ===" << endl;
    for (int n = 6; n <= 14; n++) {
        int target = n / 2;
        int tight_seen = 0, tight_conn = 0, tight_ori = 0;
        int h2_fails = 0, h1_fails = 0;
        for (int restart = 0; restart < 30; restart++) {
            Digraph D = make_tight_seed(n, restart % 3);
            auto cur = eval_tight(D);
            if (cur.min_qk < 0) continue;
            auto score = [&](const TightRes &r, const Digraph &G) {
                int sc = r.min_qk * 10000;
                if (r.min_qk >= target) {
                    sc += r.h2_max_def * 2000 + r.h1_best_def * 2000;
                    // Also reward connectedness & fewer min_qks to push into interesting tight graphs
                    if (is_connected_undir(G)) sc += 50;
                }
                return sc;
            };
            int cur_sc = score(cur, D);
            for (int step = 0; step < 800; step++) {
                Digraph D2 = D;
                int moves = (rng() % 5 == 0) ? 2 : 1;
                for (int m = 0; m < moves; m++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if ((D2.out[u] >> v) & 1) {
                        D2.out[u] &= ~(1u << v); D2.inn[v] &= ~(1u << u);
                    } else {
                        D2.out[u] |= (1u << v); D2.inn[v] |= (1u << u);
                    }
                }
                if (!is_sf(D2)) continue;
                auto r2 = eval_tight(D2);
                if (r2.min_qk < 0) continue;
                if (r2.min_qk >= target) {
                    tight_seen++;
                    if (is_connected_undir(D2)) tight_conn++;
                    if (is_oriented(D2)) tight_ori++;
                    if (r2.h2_max_def > 0) {
                        h2_fails++;
                        if (h2_fails <= 2) {
                            cout << "  [!!!] TIGHT H2_allmin FAIL at n=" << n
                                 << " min_qk=" << r2.min_qk << " h2_def=" << r2.h2_max_def
                                 << " h1_best_def=" << r2.h1_best_def << "\n  ";
                            print_digraph(D2);
                        }
                    }
                    if (r2.h1_best_def > 0) {
                        h1_fails++;
                        if (h1_fails <= 2) {
                            cout << "  [!!!] TIGHT H1_any FAIL at n=" << n
                                 << " min_qk=" << r2.min_qk << " h1_best_def=" << r2.h1_best_def
                                 << " h2_max_def=" << r2.h2_max_def << "\n  ";
                            print_digraph(D2);
                        }
                    }
                }
                int sc2 = score(r2, D2);
                // Keep tight or accept slight drop occasionally
                if (sc2 >= cur_sc || (r2.min_qk >= target - 1 && (rng() % 100 < 15))) {
                    D = D2; cur = r2; cur_sc = sc2;
                }
            }
        }
        cout << "  n=" << n << " (target=" << target << "): tight_seen=" << tight_seen
             << " (conn=" << tight_conn << ", ori=" << tight_ori << ")"
             << " h2_allmin_fails=" << h2_fails << " h1_any_fails=" << h1_fails << endl;
    }
    return 0;
}
