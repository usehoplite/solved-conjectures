#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir, r2, d3;

    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), r2(n_, 0), d3(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }

    void finalize() {
        for (int i = 0; i < n; i++) undir[i] = out[i] | inn[i];
        for (int i = 0; i < n; i++) {
            u64 r = (1ULL << i) | out[i];
            u64 t = out[i];
            while (t) { int j = __builtin_ctzll(t); t &= t - 1; r |= out[j]; }
            r2[i] = r;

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
};

string mask_str(u64 m) {
    string s = "{";
    bool first = true;
    while (m) {
        int u = __builtin_ctzll(m); m &= m - 1;
        if (!first) s += ",";
        s += to_string(u);
        first = false;
    }
    return s + "}";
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

pair<bool, int> run_pivot_v3(const Digraph& D, u64 init_q, bool verbose = false, int max_steps = 60) {
    u64 q = init_q;
    unordered_map<u64, int> seen;
    for (int step = 0; step < max_steps; step++) {
        auto [m, A] = match_and_violator(D, q, D.d3);
        int qsz = __builtin_popcountll(q);
        if (verbose) cout << "  step " << step << ": Q=" << mask_str(q) << " |Q|=" << qsz << " match=" << m << " A=" << mask_str(A) << "\n";
        if (m == qsz) return {true, step};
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

vector<u64> all_qks(const Digraph& D, int cap = 5000) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> adj(n);
    for (int i = 0; i < n; i++) adj[i] = (1ULL << i) | D.undir[i];
    vector<u64> res;
    function<void(int, u64, u64, u64)> dfs = [&](int v, u64 cur, u64 cov, u64 avail) {
        if ((int)res.size() >= cap) return;
        if (cov == all) res.push_back(cur);
        if (v >= n) return;
        u64 rem = avail & ~((1ULL << v) - 1);
        if (cov != all) {
            u64 mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= D.r2[u]; }
            if (mc != all) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        dfs(u + 1, cur | (1ULL << u), cov | D.r2[u], avail & ~adj[u]);
        dfs(u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(0, 0, 0, all);
    return res;
}

Digraph make_coupled_CH1(int a, int b) {
    int n = 6 + 2 + a + b + 4 * 3;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    D.add_arc(3, 4); D.add_arc(4, 5); D.add_arc(5, 3);
    int p = 6, q = 7;
    D.add_arc(2, p); D.add_arc(p, 3);
    D.add_arc(5, q); D.add_arc(q, 0);
    int idx = 8;
    for (int i = 0; i < a; i++) {
        D.add_arc(0, idx); D.add_arc(idx, 1); D.add_arc(idx, 2); idx++;
    }
    for (int i = 0; i < b; i++) {
        D.add_arc(3, idx); D.add_arc(idx, 4); D.add_arc(idx, 5); idx++;
    }
    for (int c : {1, 2, 4, 5}) {
        for (int j = 0; j < 3; j++) D.add_arc(c, idx++);
    }
    D.finalize();
    return D;
}

int main() {
    mt19937_64 rng(2026120404ULL);

    cout << "=== 1. Brutal SA Searching for ANY Cycle of Pivot v3 (N^-(A)) from ALL Bad-Hd3 QKs ===\n";
    for (int n : {8, 10, 12, 14}) {
        int best_steps = -1, cyc_found = 0;
        Digraph best_D; u64 best_q = 0;
        for (int r = 0; r < 50; r++) {
            bool ori = (r % 2 == 0);
            Digraph D(n);
            D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
            for (int v = 3; v < n; v++) D.add_arc(v % 3, v);
            for (int e = 0; e < n; e++) {
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                if (ori && ((D.out[v] >> u) & 1)) continue;
                D.add_arc(u, v);
            }
            D.finalize();

            auto eval = [&](const Digraph& G, u64& wq) -> int {
                auto qs = all_qks(G, 600);
                int worst = -1;
                wq = 0;
                for (u64 q : qs) {
                    auto [m, A] = match_and_violator(G, q, G.d3);
                    if (m < __builtin_popcountll(q)) {
                        auto [ok, st] = run_pivot_v3(G, q, false, 40);
                        if (!ok) { wq = q; return 1000; }
                        if (st > worst) { worst = st; wq = q; }
                    }
                }
                return worst;
            };
            u64 wq = 0;
            int cur = eval(D, wq);
            if (cur > best_steps) { best_steps = cur; best_D = D; best_q = wq; }
            for (int it = 0; it < 250; it++) {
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
                u64 wq2 = 0;
                int sc = eval(D2, wq2);
                if (sc >= cur || (rng() % 100 < 8)) {
                    D = D2; cur = sc;
                    if (sc > best_steps) { best_steps = sc; best_D = D; best_q = wq2; }
                    if (sc >= 1000) { cyc_found++; break; }
                }
            }
            if (cyc_found) break;
        }
        cout << "Brutal v3 SA n=" << n << ": best_steps=" << best_steps << " cycles=" << cyc_found << "\n";
        if (best_steps >= 1000) {
            cout << "  *** PIVOT v3 CYCLED at n=" << best_D.n << " *** out_masks=[";
            for (int i = 0; i < best_D.n; i++) { if (i) cout << ","; cout << best_D.out[i]; }
            cout << "] q0=" << mask_str(best_q) << "\n";
            run_pivot_v3(best_D, best_q, true, 12);
        } else if (best_steps >= 2) {
            cout << "  Longest v3 chain (" << best_steps << " steps) at n=" << best_D.n << ":\n";
            run_pivot_v3(best_D, best_q, true, 10);
        }
    }

    cout << "\n=== 2. Coupled CH1_ANY_CE & Petal v3 Pivot Checks ===\n";
    for (int a : {4, 6, 8}) {
        Digraph D = make_coupled_CH1(a, a);
        u64 all = (1ULL << D.n) - 1;
        u64 q0 = cl_qk_induced(D, all);
        auto [ok, st] = run_pivot_v3(D, q0, false, 60);
        cout << "Coupled_CH1(" << a << "," << a << ") n=" << D.n << ": v3=" << (ok ? ("OK:" + to_string(st)) : "FAIL") << "\n";
    }
    return 0;
}
