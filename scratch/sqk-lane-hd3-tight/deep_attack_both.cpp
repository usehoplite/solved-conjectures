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

bool is_conn(const Digraph &D) {
    uint32_t all = (1u << D.n) - 1, vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = (D.out[u] | D.inn[u]) & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == all;
}

vector<uint32_t> get_qks(const Digraph &D, int limit = 25000) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> r2(n), adj(n);
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | D.out[i], o = D.out[i];
        while (o) { int j = __builtin_ctz(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1u << i) | D.out[i] | D.inn[i];
    }
    vector<uint32_t> qks;
    auto dfs = [&](auto &self, int v, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if ((int)qks.size() >= limit) return;
        if (cov == all) qks.push_back(cur);
        if (v >= n) return;
        uint32_t rem = avail & (~((1u << v) - 1));
        if (cov != all) {
            uint32_t mc = cov, t = rem;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; mc |= r2[u]; }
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
            int v = __builtin_ctz(cand); cand &= cand - 1;
            vis |= (1u << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) { mr[v] = u; return true; }
        }
        return false;
    };
    int m = 0;
    uint32_t lm = left_mask;
    while (lm) {
        int u = __builtin_ctz(lm); lm &= lm - 1;
        uint32_t vis = 0;
        if (aug(aug, u, vis)) m++;
    }
    return m;
}

void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " conn=" << is_conn(D) << " out=[";
    for (int i = 0; i < D.n; i++) cout << D.out[i] << (i + 1 < D.n ? "," : "");
    cout << "]\n";
}

// Sparse random source-free digraph (each vertex gets 1 or 2 random in-neighbors)
Digraph random_sparse_sf(int n, mt19937 &rng) {
    Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
    int extra = rng() % (n + 1);
    for (int v = 0; v < n; v++) {
        int u = rng() % n;
        while (u == v) u = rng() % n;
        D.out[u] |= 1u << v; D.inn[v] |= 1u << u;
    }
    for (int e = 0; e < extra; e++) {
        int u = rng() % n, v = rng() % n;
        if (u != v) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; }
    }
    return D;
}

// Build G_k (n = 3 + 3k): C_3 + B_i with (i+1)->B_i->i
Digraph make_Gk(int k) {
    int n = 3 + 3 * k;
    Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; };
    add(0, 1); add(1, 2); add(2, 0);
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < k; j++) {
            int b = 3 + i * k + j;
            add((i + 1) % 3, b);
            add(b, i);
        }
    }
    return D;
}

// Build T_k (n = 3 + 3k)
Digraph make_Tk(int k) {
    int n = 3 + 3 * k;
    Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; };
    add(0, 1); add(1, 2); add(2, 0);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < k; j++)
            add(i, 3 + i * k + j);
    return D;
}

int eval_hd3_min_def(const Digraph &D, int &num_ok) {
    auto qks = get_qks(D, 15000);
    if (qks.empty() || (int)qks.size() >= 15000) { num_ok = 99999; return -1; }
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> undir(n), d3(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    for (int i = 0; i < n; i++) {
        uint32_t s1 = undir[i], s2 = s1, t = s1;
        while (t) { int j = __builtin_ctz(t); t &= t - 1; s2 |= undir[j]; }
        uint32_t s3 = s2; t = s2;
        while (t) { int j = __builtin_ctz(t); t &= t - 1; s3 |= undir[j]; }
        d3[i] = s3 & ~(1u << i);
    }
    int md = 999; num_ok = 0;
    for (uint32_t q : qks) {
        int sz = __builtin_popcount(q);
        int mm = max_matching(n, q, all & ~q, d3);
        int def = sz - mm;
        if (def < md) md = def;
        if (def == 0) num_ok++;
    }
    return md;
}

int main() {
    mt19937 rng(2026);

    cout << "=== PART A: Massive Sparse Tight-Digraph Scan (n=6..11) ===" << endl;
    for (int n = 6; n <= 11; n++) {
        int target = n / 2;
        int trials = (n <= 9 ? 40000 : 15000);
        int tight_cnt = 0, tight_conn = 0, h2_fails = 0, h1_fails = 0;
        for (int t = 0; t < trials; t++) {
            Digraph D = random_sparse_sf(n, rng);
            auto qks = get_qks(D, 15000);
            if (qks.empty() || (int)qks.size() >= 15000) continue;
            int mn = 999;
            for (uint32_t q : qks) mn = min(mn, __builtin_popcount(q));
            if (mn < target) continue;
            tight_cnt++;
            if (is_conn(D)) tight_conn++;
            uint32_t all = (1u << n) - 1;
            vector<uint32_t> undir(n);
            for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
            int h2_max_def = 0, h1_best_def = 999;
            for (uint32_t q : qks) {
                int sz = __builtin_popcount(q);
                int m1 = max_matching(n, q, all & ~q, D.inn);
                h1_best_def = min(h1_best_def, sz - m1);
                if (sz == mn) {
                    int m2 = max_matching(n, q, all & ~q, undir);
                    h2_max_def = max(h2_max_def, sz - m2);
                }
            }
            if (h2_max_def > 0) {
                h2_fails++;
                if (h2_fails == 1) {
                    cout << "  [!!!] TIGHT H2_allmin FAIL n=" << n << " mn=" << mn << " def=" << h2_max_def << "\n  ";
                    print_digraph(D);
                }
            }
            if (h1_best_def > 0) {
                h1_fails++;
                if (h1_fails == 1) {
                    cout << "  [!!!] TIGHT H1_any FAIL n=" << n << " mn=" << mn << " def=" << h1_best_def << "\n  ";
                    print_digraph(D);
                }
            }
        }
        cout << "  n=" << n << " (target=" << target << "): tight=" << tight_cnt
             << " (conn=" << tight_conn << ") h2_allmin_fails=" << h2_fails
             << " h1_any_fails=" << h1_fails << endl;
    }

    cout << "\n=== PART B: Seeded SA on Hd3 from T_k, G_k, and Sparse Graphs (n=12..18) ===" << endl;
    for (int n : {12, 15, 18}) {
        int best_def = 0, best_ok = 999999;
        bool found = false;
        for (int restart = 0; restart < 24 && !found; restart++) {
            Digraph D = (restart % 3 == 0 ? make_Tk((n - 3) / 3)
                       : restart % 3 == 1 ? make_Gk((n - 3) / 3)
                       : random_sparse_sf(n, rng));
            int ok = 0;
            int def = eval_hd3_min_def(D, ok);
            if (def < 0) continue;
            for (int step = 0; step < 300 && !found; step++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((D2.out[u] >> v) & 1) {
                    D2.out[u] &= ~(1u << v); D2.inn[v] &= ~(1u << u);
                } else {
                    D2.out[u] |= (1u << v); D2.inn[v] |= (1u << u);
                }
                if (!is_sf(D2)) continue;
                int ok2 = 0;
                int def2 = eval_hd3_min_def(D2, ok2);
                if (def2 < 0) continue;
                if (def2 > def || (def2 == def && ok2 <= ok) || (rng() % 100 < 8)) {
                    D = D2; def = def2; ok = ok2;
                }
                if (def > best_def || (def == best_def && ok < best_ok)) {
                    best_def = def; best_ok = ok;
                }
                if (def > 0) {
                    cout << "  [!!!] FOUND Hd3 COUNTEREXAMPLE at n=" << n << " min_def=" << def << "!\n  ";
                    print_digraph(D);
                    found = true;
                }
            }
        }
        cout << "  n=" << n << ": best_min_def=" << best_def << " min_num_ok=" << best_ok << endl;
    }
    return 0;
}
