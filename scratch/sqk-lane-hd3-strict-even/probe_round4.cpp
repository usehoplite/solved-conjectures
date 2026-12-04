#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir, r2, r2_inv, d3;

    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), r2(n_, 0), r2_inv(n_, 0), d3(n_, 0) {}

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

// FIXED: if req_hit != 0 and (cur & req_hit) == 0, we MUST branch on req_hit & avail even when cov == all!
bool has_qk_le_fixed(const Digraph& D, int k, u64 req_hit = 0) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> adj(n);
    for (int i = 0; i < n; i++) adj[i] = (1ULL << i) | D.undir[i];
    function<bool(u64, u64, u64, int)> dfs = [&](u64 cur, u64 cov, u64 avail, int rem_k) -> bool {
        bool hit_ok = (req_hit == 0) || ((cur & req_hit) != 0);
        if (cov == all && hit_ok) return true;
        if (rem_k == 0) return false;
        if (!hit_ok && (avail & req_hit) == 0) return false;
        if (cov == all) {
            // Just need to add 1 vertex from req_hit & avail!
            return (avail & req_hit) != 0;
        }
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
    for (int k = 1; k <= D.n; k++) if (has_qk_le_fixed(D, k, req_hit)) return k;
    return D.n;
}

pair<int, u64> match_and_violator(const Digraph& D, u64 q, const vector<u64>& nb) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 vmq = all & ~q;
    vector<int> matchR(n, -1), matchL(n, -1);
    function<bool(int, u64&)> dfs = [&](int u, u64& visR) -> bool {
        u64 cand = nb[u] & vmq & ~visR;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            visR |= (1ULL << v);
            if (matchR[v] == -1 || dfs(matchR[v], visR)) { matchR[v] = u; matchL[u] = v; return true; }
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

pair<bool, int> run_pivot_v3(const Digraph& D, u64 init_q, int max_steps = 60) {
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

Digraph make_TC4_fixed(int k) {
    int n = 2 * k + 5;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 0);
    int v = 4;
    D.add_arc(0, v); D.add_arc(1, v);
    for (int i = 0; i < k; i++) {
        int w = 5 + 2 * i, x = 6 + 2 * i;
        D.add_arc(v, w); D.add_arc(w, x);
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
        D.add_arc(v, w); D.add_arc(w, x);
    }
    D.finalize();
    return D;
}

int main() {
    mt19937_64 rng(2026120406ULL);

    cout << "=== 1. Fixed SA for (M + gamma - m) with M > floor(m/2) (m=9,11,13,15) ===\n";
    for (int m : {9, 11, 13, 15}) {
        int best_sum_gap = -1000, best_M = 0, best_g = 0, v1d_ce = 0;
        for (int r = 0; r < 50; r++) {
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
            if (cM + cg - m > best_sum_gap) { best_sum_gap = cM + cg - m; best_M = cM; best_g = cg; }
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
                    if (nM > m / 2) v1d_ce++;
                    if (nM + ng - m > best_sum_gap) {
                        best_sum_gap = nM + ng - m;
                        best_M = nM; best_g = ng;
                    }
                }
            }
        }
        cout << "m=" << m << ": best (M + gamma - m)=" << best_sum_gap
             << " (M=" << best_M << ", gamma=" << best_g << "), M>m/2_hits=" << v1d_ce << "\n";
    }

    cout << "\n=== 2. Pivot v3 (N^-(A)) on 10,000 Random Digraphs (n=10..24) ===\n";
    int tot = 0, init_bad = 0, conv = 0, cyc = 0, max_st = 0;
    for (int n : {10, 12, 14, 16, 18, 20, 22, 24}) {
        for (int t = 0; t < 1250; t++) {
            bool ori = (t % 2 == 0);
            double p = (t % 3 == 0) ? 0.14 : ((t % 3 == 1) ? 0.22 : 0.35);
            Digraph D(n);
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (ori) { double r = U(rng); if (r < p/2) D.add_arc(i, j); else if (r < p) D.add_arc(j, i); }
                    else { if (U(rng) < p) D.add_arc(i, j); if (U(rng) < p) D.add_arc(j, i); }
                }
            for (int v = 0; v < n; v++) if (D.inn[v] == 0) {
                int u = rng() % (n - 1); if (u >= v) u++;
                if (ori && ((D.out[v] >> u) & 1)) { D.out[v] &= ~(1ULL << u); D.inn[u] &= ~(1ULL << v); }
                D.add_arc(u, v);
                if (D.inn[u] == 0) { int w = (u + 1) % n; if (w == v) w = (w + 1) % n; D.add_arc(w, u); }
            }
            D.finalize();
            if (!D.is_source_free()) continue;
            tot++;
            u64 all = (1ULL << n) - 1;
            u64 q0 = cl_qk_induced(D, all);
            auto [ok, st] = run_pivot_v3(D, q0, 80);
            if (st > 0 || !ok) init_bad++;
            if (ok) { conv++; max_st = max(max_st, st); }
            else cyc++;
        }
    }
    cout << "Pivot v3 10k test: total=" << tot << " init_bad=" << init_bad
         << " converged=" << conv << " cycled=" << cyc << " max_steps=" << max_st << "\n";

    cout << "\n=== 3. Testing Out-Kernel Strict Even-Order Constructive Proof (n=6,8,10,12) ===\n";
    // Check: when K is out-kernel of size m=n/2 with d^+(q)=1 for all q in K, and D[R] has an arc r1->r2:
    // Does there ALWAYS exist SOME r1 in R with d^+_R(r1)>=1 such that CL_repair({r1}) or Q_R U W has size <= m-1?
    for (int n : {6, 8, 10}) {
        int half = n / 2;
        int tested = 0, cl_r1_ok = 0, qr_w_ok = 0;
        for (int t = 0; t < 5000; t++) {
            Digraph D(n);
            for (int u = 0; u < half; u++) D.add_arc(u, u + half);
            vector<int> perm(half);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            for (int u = 0; u < half; u++) D.add_arc(half + perm[u], u);
            // Force at least one R->R arc
            int r1 = half + rng() % half, r2 = half + rng() % (half - 1);
            if (r2 >= r1) r2++;
            D.add_arc(r1, r2);
            int extra = rng() % 5;
            for (int e = 0; e < extra; e++) {
                int u = half + rng() % half, v = rng() % n;
                if (u != v) D.add_arc(u, v);
            }
            D.finalize();
            if (!D.is_source_free() || D.is_cycle_union()) continue;
            tested++;
            // Check if some r in R with out-arc in R gives cl_repair({r}) of size <= half-1
            bool ok1 = false;
            for (int r = half; r < n; r++) {
                if (D.out[r] & (~((1ULL << half) - 1))) {
                    u64 q = cl_repair(D, 1ULL << r);
                    if (__builtin_popcountll(q) <= half - 1) { ok1 = true; break; }
                }
            }
            if (ok1) cl_r1_ok++;
            // Check if cl_qk_induced(D, R) + CL_repair gives <= half - 1
            u64 Rmask = ((1ULL << n) - 1) & ~((1ULL << half) - 1);
            u64 qr = cl_qk_induced(D, Rmask);
            u64 q2 = cl_repair(D, qr);
            if (__builtin_popcountll(q2) <= half - 1) qr_w_ok++;
        }
        cout << "Out-Kernel n=" << n << ": tested=" << tested
             << " cl_repair({r1})<=m-1: " << cl_r1_ok
             << " cl_repair(Q_R)<=m-1: " << qr_w_ok << "\n";
    }
    return 0;
}
