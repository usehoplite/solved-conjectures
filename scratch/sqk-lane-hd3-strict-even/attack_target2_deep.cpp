#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir, r2, r2_inv, d2;

    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), r2(n_, 0), r2_inv(n_, 0), d2(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }

    void finalize() {
        fill(r2_inv.begin(), r2_inv.end(), 0);
        for (int i = 0; i < n; i++) undir[i] = out[i] | inn[i];
        for (int i = 0; i < n; i++) {
            u64 r = (1ULL << i) | out[i];
            u64 t = out[i];
            while (t) { int j = __builtin_ctzll(t); t &= t - 1; r |= out[j]; }
            r2[i] = r;
            t = r;
            while (t) { int j = __builtin_ctzll(t); t &= t - 1; r2_inv[j] |= (1ULL << i); }

            u64 b1 = undir[i], b2 = b1;
            t = b1;
            while (t) { int j = __builtin_ctzll(t); t &= t - 1; b2 |= undir[j]; }
            d2[i] = b2 & ~(1ULL << i);
        }
    }

    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (inn[i] == 0) return false;
        return true;
    }
    bool is_cycle_union() const {
        for (int i = 0; i < n; i++)
            if (__builtin_popcountll(out[i]) != 1 || __builtin_popcountll(inn[i]) != 1) return false;
        return true;
    }
};

bool has_qk_le(const Digraph& D, int k, u64 req_hit = 0) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> adj(n);
    for (int i = 0; i < n; i++) adj[i] = (1ULL << i) | D.undir[i];
    function<bool(u64, u64, u64, int)> dfs = [&](u64 cur, u64 cov, u64 avail, int rem_k) -> bool {
        if (cov == all) return (req_hit == 0) || ((cur & req_hit) != 0);
        if (rem_k == 0) return false;
        if (req_hit != 0 && (cur & req_hit) == 0 && (avail & req_hit) == 0) return false;
        u64 uncov = all & ~cov;
        int best_v = -1, best_cnt = 1000;
        u64 t = uncov;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            int c = __builtin_popcountll(D.r2_inv[v] & avail);
            if (c == 0) return false;
            if (c < best_cnt) { best_cnt = c; best_v = v; if (c == 1) break; }
        }
        u64 cands = D.r2_inv[best_v] & avail;
        while (cands) {
            int u = __builtin_ctzll(cands); cands &= cands - 1;
            if (dfs(cur | (1ULL << u), cov | D.r2[u], avail & ~adj[u], rem_k - 1)) return true;
        }
        return false;
    };
    return dfs(0, 0, all, k);
}

int gamma_qk(const Digraph& D, u64 req_hit = 0) {
    for (int k = 1; k <= D.n; k++) if (has_qk_le(D, k, req_hit)) return k;
    return D.n;
}

vector<u64> all_qks_of_size(const Digraph& D, int target_k, int cap = 500) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> adj(n);
    for (int i = 0; i < n; i++) adj[i] = (1ULL << i) | D.undir[i];
    vector<u64> res;
    function<void(u64, u64, u64, int)> dfs = [&](u64 cur, u64 cov, u64 avail, int rem_k) {
        if ((int)res.size() >= cap) return;
        if (cov == all) { res.push_back(cur); return; }
        if (rem_k == 0) return;
        u64 uncov = all & ~cov;
        int best_v = -1, best_cnt = 1000;
        u64 t = uncov;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            int c = __builtin_popcountll(D.r2_inv[v] & avail);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_v = v; if (c == 1) break; }
        }
        u64 cands = D.r2_inv[best_v] & avail;
        while (cands) {
            int u = __builtin_ctzll(cands); cands &= cands - 1;
            dfs(cur | (1ULL << u), cov | D.r2[u], avail & ~adj[u], rem_k - 1);
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, all, target_k);
    return res;
}

int max_matching(const Digraph& D, u64 q, const vector<u64>& nb) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 vmq = all & ~q;
    vector<int> matchR(n, -1);
    function<bool(int, u64&)> dfs = [&](int u, u64& visR) -> bool {
        u64 cand = nb[u] & vmq & ~visR;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            visR |= (1ULL << v);
            if (matchR[v] == -1 || dfs(matchR[v], visR)) { matchR[v] = u; return true; }
        }
        return false;
    };
    int m = 0;
    u64 t = q;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; u64 visR = 0; if (dfs(u, visR)) m++; }
    return m;
}

Digraph make_TC4_fixed(int k) {
    int n = 2 * k + 5;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 0);
    int v = 4;
    D.add_arc(0, v); D.add_arc(1, v);
    for (int i = 0; i < k; i++) {
        int w = 5 + 2 * i, x = 6 + 2 * i;
        D.add_arc(v, w);
        D.add_arc(w, x);
    }
    D.finalize();
    return D;
}

Digraph make_TK2(int k) {
    int n = 2 * k + 3;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 0);
    int v = 2;
    D.add_arc(0, v); D.add_arc(1, v);
    for (int i = 0; i < k; i++) {
        int w = 3 + 2 * i, x = 4 + 2 * i;
        D.add_arc(v, w);
        D.add_arc(w, x);
    }
    D.finalize();
    return D;
}

int main() {
    mt19937_64 rng(2026120405ULL);

    cout << "=== 1. Corrected T(C4, k) Verification & Tight H2_allmin ===\n";
    for (int k = 2; k <= 6; k++) {
        Digraph D = make_TC4_fixed(k);
        int g = gamma_qk(D);
        auto qs = all_qks_of_size(D, g);
        int h2f = 0;
        for (u64 q : qs) if (max_matching(D, q, D.undir) < g) h2f++;
        cout << "T(C4," << k << ") n=" << D.n << " gamma=" << g << " (floor(n/2)=" << D.n/2
             << ") #min=" << qs.size() << " H2_fails=" << h2f << "\n";
    }

    cout << "\n=== 2. Tight-Digraph H2_allmin SA Seeded from Oriented T(C4, k) (n=11,13,15,17,19,21) ===\n";
    for (int n : {11, 13, 15, 17, 19, 21}) {
        int tight_visited = 0, h2_fails = 0, hd2_fails = 0;
        int target_g = n / 2;
        int restarts = (n <= 15) ? 60 : 25;
        int iters = (n <= 15) ? 350 : 180;
        for (int r = 0; r < restarts; r++) {
            Digraph D = make_TC4_fixed((n - 5) / 2);
            for (int it = 0; it < iters; it++) {
                Digraph D2 = D;
                int flips = (rng() % 3 == 0) ? 2 : 1;
                bool ok = true;
                for (int f = 0; f < flips; f++) {
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    if ((D2.out[u] >> v) & 1) {
                        if (__builtin_popcountll(D2.inn[v]) <= 1) { ok = false; break; }
                        D2.out[u] &= ~(1ULL << v);
                        D2.inn[v] &= ~(1ULL << u);
                    } else {
                        if ((D2.out[v] >> u) & 1) { ok = false; break; }
                        D2.add_arc(u, v);
                    }
                }
                if (!ok) continue;
                D2.finalize();
                if (!D2.is_source_free()) continue;
                if (!has_qk_le(D2, target_g - 1)) {
                    tight_visited++;
                    D = D2;
                    auto min_qks = all_qks_of_size(D, target_g, 150);
                    for (u64 q : min_qks) {
                        if (max_matching(D, q, D.undir) < target_g) {
                            h2_fails++;
                            cout << "  *** ORIENTED TIGHT H2_allmin FAIL at n=" << n << " ***\n";
                            if (max_matching(D, q, D.d2) < target_g) hd2_fails++;
                            break;
                        }
                    }
                    if (h2_fails) break;
                }
            }
            if (h2_fails) break;
        }
        cout << "Oriented Tight H2_allmin SA n=" << n << ": tight_visited=" << tight_visited
             << " H2_fails=" << h2_fails << " Hd2_fails=" << hd2_fails << "\n";
    }

    cout << "\n=== 3. Exhaustive 1-Vertex Extensions of T(K2*, 2) (n=7 -> n=8) for Strict Even-Order SQK ===\n";
    {
        Digraph base = make_TK2(2);
        int tested = 0, ces = 0;
        for (int in_m = 1; in_m < 128; in_m++) {
            for (int out_m = 0; out_m < 128; out_m++) {
                Digraph D(8);
                for (int i = 0; i < 7; i++)
                    for (int j = 0; j < 7; j++)
                        if ((base.out[i] >> j) & 1) D.add_arc(i, j);
                for (int i = 0; i < 7; i++) {
                    if ((in_m >> i) & 1) D.add_arc(i, 7);
                    if ((out_m >> i) & 1) D.add_arc(7, i);
                }
                D.finalize();
                tested++;
                if (!has_qk_le(D, 3)) {
                    ces++;
                    cout << "  *** STRICT EVEN CE from T7+1v: in_m=" << in_m << " out_m=" << out_m << "\n";
                }
            }
        }
        cout << "Exhaustive T(K2*,2) + 1 vertex (ALL 16,256 extensions, n=8): tested=" << tested << " CEs=" << ces << "\n";
    }

    cout << "\n=== 4. SA Maximizing (M + gamma - m) with M > floor(m/2) (n=9,11,13,15) ===\n";
    for (int m : {9, 11, 13, 15}) {
        int best_sum_gap = -1000;
        int best_M = 0, best_g = 0;
        int v1d_ce_found = 0;
        for (int r = 0; r < 60; r++) {
            bool ori = (r % 2 == 0);
            Digraph D = ori ? make_TC4_fixed((m - 5) / 2) : make_TK2((m - 3) / 2);
            auto eval = [&](const Digraph& G) -> tuple<int,int,int> {
                int g = gamma_qk(G);
                int best_loc = -1000, bM = 0;
                for (int t = 0; t < G.n; t++) {
                    u64 req = (1ULL << t) | G.inn[t];
                    int M = gamma_qk(G, req);
                    int gap = M + g - G.n;
                    int sc = (M > G.n / 2 ? 100 : 0) + 10 * gap + (M - G.n / 2);
                    if (sc > best_loc) { best_loc = sc; bM = M; }
                }
                return {best_loc, bM, g};
            };
            auto [cur, cM, cg] = eval(D);
            for (int it = 0; it < 200; it++) {
                Digraph D2 = D;
                int u = rng() % m, v = rng() % (m - 1);
                if (v >= u) v++;
                if ((D2.out[u] >> v) & 1) {
                    if (__builtin_popcountll(D2.inn[v]) <= 1) continue;
                    D2.out[u] &= ~(1ULL << v);
                    D2.inn[v] &= ~(1ULL << u);
                } else {
                    if (ori && ((D2.out[v] >> u) & 1)) continue;
                    D2.add_arc(u, v);
                }
                D2.finalize();
                if (!D2.is_source_free()) continue;
                auto [sc, nM, ng] = eval(D2);
                if (sc >= cur || (rng() % 100 < 5)) {
                    D = D2; cur = sc;
                    if (nM > m / 2) v1d_ce_found++;
                    if (nM + ng - m > best_sum_gap) {
                        best_sum_gap = nM + ng - m;
                        best_M = nM; best_g = ng;
                    }
                }
            }
        }
        cout << "m=" << m << ": best (M + gamma - m)=" << best_sum_gap
             << " (M=" << best_M << ", gamma=" << best_g << "), M>m/2_hits=" << v1d_ce_found << "\n";
    }
    return 0;
}
