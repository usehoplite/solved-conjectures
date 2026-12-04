#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir, r2, r2_inv, d2, d3;

    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), r2(n_, 0), r2_inv(n_, 0), d2(n_, 0), d3(n_, 0) {}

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
            u64 b3 = b2;
            t = b2;
            while (t) { int j = __builtin_ctzll(t); t &= t - 1; b3 |= undir[j]; }
            d2[i] = b2 & ~(1ULL << i);
            d3[i] = b3 & ~(1ULL << i);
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

pair<int, u64> match_and_violator(const Digraph& D, u64 q, const vector<u64>& nb) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 vmq = all & ~q;
    vector<int> matchR(n, -1), matchL(n, -1);
    function<bool(int, u64&)> dfs = [&](int u, u64& visR) -> bool {
        u64 cand = nb[u] & vmq & ~visR;
        while (cand) {
            int v = __builtin_ctzll(cand);
            cand &= cand - 1;
            visR |= (1ULL << v);
            if (matchR[v] == -1 || dfs(matchR[v], visR)) {
                matchR[v] = u; matchL[u] = v; return true;
            }
        }
        return false;
    };
    int m = 0;
    u64 t = q;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; u64 visR = 0; if (dfs(u, visR)) m++; }
    int qsz = __builtin_popcountll(q);
    if (m == qsz) return {m, 0ULL};
    u64 visL = 0, visR = 0;
    vector<int> st;
    t = q;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; if (matchL[u] == -1) { visL |= (1ULL << u); st.push_back(u); } }
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        u64 cand = nb[u] & vmq & ~visR;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            visR |= (1ULL << v);
            int u2 = matchR[v];
            if (u2 != -1 && !(visL & (1ULL << u2))) { visL |= (1ULL << u2); st.push_back(u2); }
        }
    }
    return {m, visL};
}

u64 cl_qk_induced(const Digraph& D, u64 S) {
    if (S == 0) return 0;
    int v = __builtin_ctzll(S);
    u64 rem = S & ~((1ULL << v) | (D.out[v] & S));
    u64 Qp = cl_qk_induced(D, rem);
    if ((D.inn[v] & Qp) == 0) return Qp | (1ULL << v);
    return Qp;
}

u64 cl_repair(const Digraph& D, u64 P) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 nplusP = P, t = P;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; nplusP |= D.out[u]; }
    u64 W = all & ~nplusP;
    u64 QW = cl_qk_induced(D, W);
    u64 nplusQW = 0;
    t = QW;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; nplusQW |= D.out[u]; }
    return QW | (P & ~nplusQW);
}

// Variant 3: replace A by CL_QK(N^-(A) \ A), keep non-adj Q\A, CL-repair
pair<bool, int> run_pivot_v3(const Digraph& D, u64 init_q, int max_steps = 100) {
    u64 q = init_q;
    unordered_map<u64, int> seen;
    for (int step = 0; step < max_steps; step++) {
        auto [m, A] = match_and_violator(D, q, D.d3);
        if (m == __builtin_popcountll(q)) return {true, step};
        if (seen.count(q)) return {false, step - seen[q]};
        seen[q] = step;
        u64 target = 0, t = A;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; target |= D.inn[u]; }
        target &= ~A;
        u64 Q_rep = cl_qk_induced(D, target);
        u64 adj_rep = Q_rep;
        t = Q_rep;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; adj_rep |= D.undir[u]; }
        u64 P = Q_rep | ((q & ~A) & ~adj_rep);
        q = cl_repair(D, P);
    }
    return {false, -1};
}

bool has_qk_le(const Digraph& D, int k) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> adj(n);
    for (int i = 0; i < n; i++) adj[i] = (1ULL << i) | D.undir[i];
    function<bool(u64, u64, u64, int)> dfs = [&](u64 cur, u64 cov, u64 avail, int rem_k) -> bool {
        if (cov == all) return true;
        if (rem_k == 0) return false;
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

int gamma_qk(const Digraph& D) {
    for (int k = 1; k <= D.n; k++) if (has_qk_le(D, k)) return k;
    return D.n;
}

vector<u64> all_qks_of_size(const Digraph& D, int target_k, int cap = 5000) {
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

// Corrected T(K2*, k): n = 2k + 3, gamma = k + 1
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

// Corrected T(C4, k): n = 2k + 5, gamma = k + 2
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
    }
    D.finalize();
    return D;
}

Digraph random_sf(int n, double p, bool ori, mt19937_64& rng) {
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            if (ori) {
                double r = U(rng);
                if (r < p / 2) D.add_arc(i, j);
                else if (r < p) D.add_arc(j, i);
            } else {
                if (U(rng) < p) D.add_arc(i, j);
                if (U(rng) < p) D.add_arc(j, i);
            }
        }
    for (int v = 0; v < n; v++) {
        if (D.inn[v] == 0) {
            int u = rng() % (n - 1);
            if (u >= v) u++;
            if (ori && ((D.out[v] >> u) & 1)) {
                D.out[v] &= ~(1ULL << u);
                D.inn[u] &= ~(1ULL << v);
            }
            D.add_arc(u, v);
            if (D.inn[u] == 0) {
                int w = (u + 1) % n;
                if (w == v) w = (w + 1) % n;
                D.add_arc(w, u);
            }
        }
    }
    D.finalize();
    return D;
}

int main() {
    mt19937_64 rng(2026120402ULL);

    cout << "=== 1. SA Attacking Pivot Variant 3 (N^-(A) replacement) ===\n";
    for (int n : {10, 12, 14, 16, 18}) {
        int best_steps = -1, cyc_found = 0;
        Digraph best_D;
        for (int r = 0; r < 60; r++) {
            bool ori = (r % 2 == 0);
            Digraph D = random_sf(n, 0.2, ori, rng);
            auto eval = [&](const Digraph& G) -> int {
                u64 all = (1ULL << G.n) - 1;
                int worst = 0;
                for (int s = 0; s < 4; s++) {
                    int v0 = (s * 2) % G.n;
                    u64 rem = all & ~((1ULL << v0) | G.out[v0]);
                    u64 qp = cl_qk_induced(G, rem);
                    u64 q0 = ((G.inn[v0] & qp) == 0) ? (qp | (1ULL << v0)) : qp;
                    auto [ok, st] = run_pivot_v3(G, q0, 60);
                    if (!ok) return 1000;
                    worst = max(worst, st);
                }
                return worst;
            };
            int cur = eval(D);
            for (int it = 0; it < 500; it++) {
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
                int sc = eval(D2);
                if (sc >= cur || (rng() % 100 < 5)) {
                    D = D2; cur = sc;
                    if (sc > best_steps) { best_steps = sc; best_D = D; }
                    if (sc >= 1000) { cyc_found++; break; }
                }
            }
        }
        cout << "Pivot v3 SA n=" << n << ": best_steps=" << best_steps << " cycles=" << cyc_found << "\n";
        if (best_steps >= 1000) {
            cout << "  CYCLED v3 (n=" << best_D.n << "): out_masks=[";
            for (int i = 0; i < best_D.n; i++) { if (i) cout << ","; cout << best_D.out[i]; }
            cout << "]\n";
        }
    }

    cout << "\n=== 2. Direct SA Attacking Hd3_any (minimizing #good Hd3 QKs, n=12..18) ===\n";
    for (int n : {12, 14, 16, 18}) {
        int min_good = 1000000;
        Digraph best_D;
        for (int r = 0; r < 30; r++) {
            bool ori = (r % 2 == 0);
            Digraph D = random_sf(n, 0.2, ori, rng);
            auto count_good = [&](const Digraph& G) -> int {
                u64 all = (1ULL << G.n) - 1;
                vector<u64> adj(G.n);
                for (int i = 0; i < G.n; i++) adj[i] = (1ULL << i) | G.undir[i];
                int good = 0, tot = 0;
                function<void(int, u64, u64, u64)> dfs = [&](int v, u64 cur, u64 cov, u64 avail) {
                    if (good >= 25 || tot >= 2000) return;
                    if (cov == all) {
                        tot++;
                        auto [m, A] = match_and_violator(G, cur, G.d3);
                        if (m == __builtin_popcountll(cur)) good++;
                    }
                    if (v >= G.n) return;
                    u64 rem = avail & ~((1ULL << v) - 1);
                    if (cov != all) {
                        u64 mc = cov, t = rem;
                        while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= G.r2[u]; }
                        if (mc != all) return;
                    }
                    if (!rem) return;
                    int u = __builtin_ctzll(rem);
                    dfs(u + 1, cur | (1ULL << u), cov | G.r2[u], avail & ~adj[u]);
                    dfs(u + 1, cur, cov, avail & ~(1ULL << u));
                };
                dfs(0, 0, 0, all);
                return good;
            };
            int cur = count_good(D);
            if (cur < min_good) { min_good = cur; best_D = D; }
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
                int sc = count_good(D2);
                if (sc <= cur || (rng() % 100 < 5)) {
                    D = D2; cur = sc;
                    if (sc < min_good) { min_good = sc; best_D = D; }
                    if (sc == 0) break;
                }
            }
            if (min_good == 0) break;
        }
        cout << "Hd3_any SA n=" << n << ": min_good_Hd3_QKs=" << min_good << "\n";
    }

    cout << "\n=== 3. Fixed T(K2*,k), T(C4,k) & Deep Tight-Digraph H2_allmin / Hd2_allmin SA ===\n";
    for (int k = 2; k <= 5; k++) {
        Digraph D = make_TK2(k);
        int g = gamma_qk(D);
        auto qs = all_qks_of_size(D, g);
        int h2f = 0;
        for (u64 q : qs) if (match_and_violator(D, q, D.undir).first < g) h2f++;
        cout << "T(K2*," << k << ") n=" << D.n << " gamma=" << g << " #min=" << qs.size() << " H2_fails=" << h2f << "\n";
    }
    for (int k = 2; k <= 5; k++) {
        Digraph D = make_TC4(k);
        int g = gamma_qk(D);
        auto qs = all_qks_of_size(D, g);
        int h2f = 0;
        for (u64 q : qs) if (match_and_violator(D, q, D.undir).first < g) h2f++;
        cout << "T(C4," << k << ") n=" << D.n << " gamma=" << g << " #min=" << qs.size() << " H2_fails=" << h2f << "\n";
    }

    for (int n : {11, 13, 15, 17, 19, 21}) {
        int tight_visited = 0, h2_fails = 0, hd2_fails = 0;
        int target_g = n / 2;
        int restarts = (n <= 15) ? 80 : 30;
        int iters = (n <= 15) ? 400 : 200;
        for (int r = 0; r < restarts; r++) {
            bool ori = (r % 2 == 0);
            Digraph D = ori ? make_TC4((n - 5) / 2) : make_TK2((n - 3) / 2);
            for (int it = 0; it < iters; it++) {
                Digraph D2 = D;
                // Try 1 or 2 arc flips to navigate tight space
                int flips = (rng() % 3 == 0) ? 2 : 1;
                bool valid = true;
                for (int f = 0; f < flips; f++) {
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    if ((D2.out[u] >> v) & 1) {
                        if (__builtin_popcountll(D2.inn[v]) <= 1) { valid = false; break; }
                        D2.out[u] &= ~(1ULL << v);
                        D2.inn[v] &= ~(1ULL << u);
                    } else {
                        if (ori && ((D2.out[v] >> u) & 1)) { valid = false; break; }
                        D2.add_arc(u, v);
                    }
                }
                if (!valid) continue;
                D2.finalize();
                if (!D2.is_source_free()) continue;
                if (!has_qk_le(D2, target_g - 1)) {
                    tight_visited++;
                    D = D2;
                    auto min_qks = all_qks_of_size(D, target_g, 200);
                    for (u64 q : min_qks) {
                        if (match_and_violator(D, q, D.undir).first < target_g) {
                            h2_fails++;
                            cout << "  *** TIGHT H2_allmin FAIL at n=" << n << " (ori=" << ori << ") ***\n  out_masks=[";
                            for (int i = 0; i < n; i++) { if (i) cout << ","; cout << D.out[i]; }
                            cout << "] q=" << q << "\n";
                            if (match_and_violator(D, q, D.d2).first < target_g) {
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
        cout << "Tight H2_allmin SA n=" << n << ": tight_visited=" << tight_visited
             << " H2_fails=" << h2_fails << " Hd2_fails=" << hd2_fails << "\n";
    }
    return 0;
}
