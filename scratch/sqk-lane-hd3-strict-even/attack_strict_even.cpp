#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir, r2, r2_inv;

    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), r2(n_, 0), r2_inv(n_, 0) {}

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
            while (t) {
                int j = __builtin_ctzll(t);
                t &= t - 1;
                r |= out[j];
            }
            r2[i] = r;
            t = r;
            while (t) {
                int j = __builtin_ctzll(t);
                t &= t - 1;
                r2_inv[j] |= (1ULL << i);
            }
        }
    }

    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (inn[i] == 0) return false;
        return true;
    }

    bool is_cycle_union() const {
        for (int i = 0; i < n; i++) {
            if (__builtin_popcountll(out[i]) != 1 || __builtin_popcountll(inn[i]) != 1) return false;
        }
        return true;
    }
};

bool has_qk_le(const Digraph& D, int k, u64* witness = nullptr) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> adj(n);
    for (int i = 0; i < n; i++) adj[i] = (1ULL << i) | D.undir[i];

    function<bool(u64, u64, u64, int)> dfs = [&](u64 cur, u64 cov, u64 avail, int rem_k) -> bool {
        if (cov == all) {
            if (witness) *witness = cur;
            return true;
        }
        if (rem_k == 0) return false;
        u64 uncov = all & ~cov;
        int best_v = -1, best_cnt = 1000;
        u64 t = uncov;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            int c = __builtin_popcountll(D.r2_inv[v] & avail);
            if (c == 0) return false;
            if (c < best_cnt) {
                best_cnt = c;
                best_v = v;
                if (c == 1) break;
            }
        }
        u64 cands = D.r2_inv[best_v] & avail;
        while (cands) {
            int u = __builtin_ctzll(cands);
            cands &= cands - 1;
            if (dfs(cur | (1ULL << u), cov | D.r2[u], avail & ~adj[u], rem_k - 1)) return true;
        }
        return false;
    };
    return dfs(0, 0, all, k);
}

int gamma_qk(const Digraph& D) {
    for (int k = 1; k <= D.n; k++) {
        if (has_qk_le(D, k)) return k;
    }
    return D.n;
}

vector<u64> all_qks_of_size(const Digraph& D, int target_k, int cap = 5000) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> adj(n);
    for (int i = 0; i < n; i++) adj[i] = (1ULL << i) | D.undir[i];
    vector<u64> res;
    unordered_set<u64> seen;

    function<void(u64, u64, u64, int)> dfs = [&](u64 cur, u64 cov, u64 avail, int rem_k) {
        if ((int)res.size() >= cap) return;
        if (cov == all) {
            if (!seen.count(cur)) {
                seen.insert(cur);
                res.push_back(cur);
            }
            return;
        }
        if (rem_k == 0) return;
        u64 uncov = all & ~cov;
        int best_v = -1, best_cnt = 1000;
        u64 t = uncov;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            int c = __builtin_popcountll(D.r2_inv[v] & avail);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_v = v; if (c == 1) break; }
        }
        u64 cands = D.r2_inv[best_v] & avail;
        while (cands) {
            int u = __builtin_ctzll(cands);
            cands &= cands - 1;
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
            int v = __builtin_ctzll(cand);
            cand &= cand - 1;
            visR |= (1ULL << v);
            if (matchR[v] == -1 || dfs(matchR[v], visR)) {
                matchR[v] = u;
                return true;
            }
        }
        return false;
    };
    int m = 0;
    u64 t = q;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        u64 visR = 0;
        if (dfs(u, visR)) m++;
    }
    return m;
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
        D.add_arc(w, 0);
        D.add_arc(w, 1);
    }
    D.finalize();
    return D;
}

Digraph make_TC4(int k) {
    int n = 2 * k + 5;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 0);
    int v = 4;
    D.add_arc(0, v); D.add_arc(2, v);
    for (int i = 0; i < k; i++) {
        int w = 5 + 2 * i, x = 6 + 2 * i;
        D.add_arc(v, w);
        D.add_arc(w, x);
        D.add_arc(w, 0);
        D.add_arc(w, 2);
    }
    D.finalize();
    return D;
}

Digraph make_even_cycle_union(int n, bool digons) {
    Digraph D(n);
    if (digons) {
        for (int i = 0; i < n; i += 2) {
            D.add_arc(i, i + 1);
            D.add_arc(i + 1, i);
        }
    } else {
        if (n % 4 == 0) {
            for (int i = 0; i < n; i += 4) {
                D.add_arc(i, i + 1); D.add_arc(i + 1, i + 2);
                D.add_arc(i + 2, i + 3); D.add_arc(i + 3, i);
            }
        } else {
            for (int i = 0; i < 6; i++) D.add_arc(i, (i + 1) % 6);
            for (int i = 6; i < n; i += 4) {
                D.add_arc(i, i + 1); D.add_arc(i + 1, i + 2);
                D.add_arc(i + 2, i + 3); D.add_arc(i + 3, i);
            }
        }
    }
    D.finalize();
    return D;
}

int main() {
    mt19937_64 rng(998244353ULL);

    cout << "=== 1. Structured Checks: T(K2*,k), T(C4,k) & Tight H2_allmin ===\n";
    for (int k = 2; k <= 6; k++) {
        Digraph D = make_TK2(k);
        int g = gamma_qk(D);
        auto min_qks = all_qks_of_size(D, g);
        int h2_fails = 0;
        for (u64 q : min_qks) {
            if (max_matching(D, q, D.undir) < g) h2_fails++;
        }
        cout << "T(K2*," << k << ") n=" << D.n << " gamma=" << g << " #min_qks=" << min_qks.size() << " H2_fails=" << h2_fails << "\n";
    }
    for (int k = 2; k <= 6; k++) {
        Digraph D = make_TC4(k);
        int g = gamma_qk(D);
        auto min_qks = all_qks_of_size(D, g);
        int h2_fails = 0;
        for (u64 q : min_qks) {
            if (max_matching(D, q, D.undir) < g) h2_fails++;
        }
        cout << "T(C4," << k << ") n=" << D.n << " gamma=" << g << " #min_qks=" << min_qks.size() << " H2_fails=" << h2_fails << "\n";
    }

    cout << "\n=== 2. Targeted SA for Strict Even-Order SQK (n=8,10,12,14,16,18,20) ===\n";
    for (int n : {8, 10, 12, 14, 16, 18, 20}) {
        int found_ce = 0;
        int tested = 0;
        int restarts = (n <= 14) ? 120 : 40;
        int iters = (n <= 14) ? 400 : 200;
        for (int r = 0; r < restarts; r++) {
            bool ori = (r % 2 == 0);
            Digraph D = make_even_cycle_union(n, !ori);
            for (int p = 0; p < 1 + (r % 4); p++) {
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                if (ori && ((D.out[v] >> u) & 1)) continue;
                D.add_arc(u, v);
            }
            D.finalize();

            auto score = [&](const Digraph& G) -> int {
                if (!G.is_source_free() || G.is_cycle_union()) return -1000000;
                if (!has_qk_le(G, n / 2 - 1)) return 1000000;
                auto qs = all_qks_of_size(G, n / 2 - 1, 30);
                return -(int)qs.size();
            };
            int cur_sc = score(D);
            for (int it = 0; it < iters; it++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % (n - 1);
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
                tested++;
                int sc = score(D2);
                if (sc >= 1000000) {
                    found_ce++;
                    cout << "  *** STRICT EVEN-ORDER CE FOUND at n=" << n << " (ori=" << ori << ") ***\n  out_masks=[";
                    for (int i = 0; i < n; i++) { if (i) cout << ","; cout << D2.out[i]; }
                    cout << "]\n";
                    break;
                }
                if (sc >= cur_sc || (rng() % 100 < 8)) {
                    D = D2;
                    cur_sc = sc;
                }
            }
            if (found_ce) break;
        }
        cout << "Strict-Even SA n=" << n << ": tested=" << tested << " CEs=" << found_ce << "\n";
    }

    cout << "\n=== 3. Targeted SA for Tight-Digraph H2_allmin (odd n=11,13,15,17,19) ===\n";
    for (int n : {11, 13, 15, 17, 19}) {
        int tight_found = 0, h2_fails = 0, hd2_fails = 0;
        int k_tk = (n - 3) / 2;
        for (int r = 0; r < 60; r++) {
            bool ori = (r % 2 == 0);
            Digraph D = ori ? make_TC4((n - 5) / 2) : make_TK2(k_tk);
            int target_g = n / 2;
            for (int it = 0; it < 300; it++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % (n - 1);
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
                if (!has_qk_le(D2, target_g - 1)) {
                    tight_found++;
                    D = D2;
                    auto min_qks = all_qks_of_size(D, target_g, 200);
                    vector<u64> d2(n, 0);
                    for (int i = 0; i < n; i++) {
                        u64 b1 = D.undir[i], b2 = b1, t = b1;
                        while (t) { int j = __builtin_ctzll(t); t &= t - 1; b2 |= D.undir[j]; }
                        d2[i] = b2 & ~(1ULL << i);
                    }
                    for (u64 q : min_qks) {
                        if (max_matching(D, q, D.undir) < target_g) {
                            h2_fails++;
                            cout << "  *** TIGHT H2_allmin FAIL at n=" << n << " (ori=" << ori << ") ***\n  out_masks=[";
                            for (int i = 0; i < n; i++) { if (i) cout << ","; cout << D.out[i]; }
                            cout << "] q=" << q << "\n";
                            if (max_matching(D, q, d2) < target_g) {
                                hd2_fails++;
                                cout << "  *** ALSO FAILS Hd2_allmin! ***\n";
                            }
                            break;
                        }
                    }
                    if (h2_fails) break;
                }
            }
            if (h2_fails) break;
        }
        cout << "Tight H2_allmin SA n=" << n << ": tight_visited=" << tight_found
             << " H2_fails=" << h2_fails << " Hd2_fails=" << hd2_fails << "\n";
    }
    return 0;
}
