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

pair<bool, int> run_pivot(const Digraph& D, u64 init_q, int variant, bool verbose = false, int max_steps = 80) {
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
        if (variant == 0) {
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; target |= D.undir[u]; }
            target &= ~A;
        } else if (variant == 3) {
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; target |= D.inn[u]; }
            target &= ~A;
        }
        u64 Q_rep = cl_qk_induced(D, target);
        u64 adj_rep = Q_rep;
        t = Q_rep;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; adj_rep |= D.undir[u]; }
        u64 P = Q_rep | ((q & ~A) & ~adj_rep);
        q = cl_repair(D, P);
    }
    return {false, -1};
}

vector<u64> all_qks(const Digraph& D, int cap = 50000) {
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

int main() {
    mt19937_64 rng(2026120403ULL);

    cout << "=== 1. Dissecting Variant 0 Cycle on n=10 ===\n";
    {
        vector<u64> masks = {4,320,0,32,36,775,32,0,156,260};
        Digraph D(10);
        for (int i = 0; i < 10; i++)
            for (int j = 0; j < 10; j++)
                if ((masks[i] >> j) & 1) D.add_arc(i, j);
        D.finalize();
        auto qs = all_qks(D);
        int bad_hd3 = 0, v0_cyc = 0, v3_cyc = 0;
        u64 sample_bad = 0;
        for (u64 q : qs) {
            if (match_and_violator(D, q, D.d3).first < __builtin_popcountll(q)) {
                bad_hd3++;
                auto r0 = run_pivot(D, q, 0);
                auto r3 = run_pivot(D, q, 3);
                if (!r0.first) { v0_cyc++; if (!sample_bad) sample_bad = q; }
                if (!r3.first) v3_cyc++;
            }
        }
        cout << "n=10 digraph: total QKs=" << qs.size() << " bad_Hd3=" << bad_hd3
             << " v0_cycles=" << v0_cyc << " v3_cycles=" << v3_cyc << "\n";
        if (sample_bad) {
            cout << "Trace v0 from " << mask_str(sample_bad) << ":\n";
            run_pivot(D, sample_bad, 0, true, 10);
            cout << "Trace v3 from " << mask_str(sample_bad) << ":\n";
            run_pivot(D, sample_bad, 3, true, 10);
        }
    }

    cout << "\n=== 2. Stress-Testing Variant 3 (N^-(A)) from ALL Bad Hd3 QKs on Random Digraphs ===\n";
    for (int n : {10, 12, 14}) {
        int graphs = 0, bad_qks_tested = 0, v0_cyc = 0, v3_cyc = 0, v3_max_steps = 0;
        Digraph first_v3_cyc; u64 first_v3_q = 0;
        for (int t = 0; t < 300; t++) {
            bool ori = (t % 2 == 0);
            Digraph D(n);
            double p = (t % 3 == 0) ? 0.12 : 0.20;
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
            graphs++;
            auto qs = all_qks(D, 2000);
            for (u64 q : qs) {
                if (match_and_violator(D, q, D.d3).first < __builtin_popcountll(q)) {
                    bad_qks_tested++;
                    auto r0 = run_pivot(D, q, 0, false, 40);
                    auto r3 = run_pivot(D, q, 3, false, 40);
                    if (!r0.first) v0_cyc++;
                    if (!r3.first) {
                        v3_cyc++;
                        if (first_v3_cyc.n == 0) { first_v3_cyc = D; first_v3_q = q; }
                    } else {
                        v3_max_steps = max(v3_max_steps, r3.second);
                    }
                }
            }
        }
        cout << "n=" << n << ": graphs=" << graphs << " bad_Hd3_QKs=" << bad_qks_tested
             << " v0_cyc=" << v0_cyc << " v3_cyc=" << v3_cyc << " v3_max_steps=" << v3_max_steps << "\n";
        if (first_v3_cyc.n > 0) {
            cout << "  FIRST v3 CYCLE (n=" << first_v3_cyc.n << "): out_masks=[";
            for (int i = 0; i < first_v3_cyc.n; i++) { if (i) cout << ","; cout << first_v3_cyc.out[i]; }
            cout << "] q0=" << mask_str(first_v3_q) << "\n";
            run_pivot(first_v3_cyc, first_v3_q, 3, true, 10);
        }
    }

    cout << "\n=== 3. Strict Even-Order SQK on Out-Kernel Digraphs (n=6,8,10,12) ===\n";
    for (int n : {6, 8, 10, 12}) {
        int half = n / 2;
        int tested = 0, ce_found = 0;
        for (int t = 0; t < 20000; t++) {
            bool ori = (t % 2 == 0);
            Digraph D(n);
            for (int u = 0; u < half; u++) D.add_arc(u, u + half);
            vector<int> perm(half);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            for (int u = 0; u < half; u++) {
                int r = half + perm[u];
                if (ori && r == u + half) r = half + perm[(u + 1) % half];
                D.add_arc(r, u);
            }
            int extra = 1 + (rng() % 6);
            for (int e = 0; e < extra; e++) {
                int tp = rng() % 3;
                int u, v;
                if (tp == 0) { u = half + rng() % half; v = half + rng() % half; }
                else if (tp == 1) { u = half + rng() % half; v = rng() % half; }
                else { u = rng() % half; v = half + rng() % half; }
                if (u == v) continue;
                if (ori && ((D.out[v] >> u) & 1)) continue;
                D.add_arc(u, v);
            }
            D.finalize();
            if (!D.is_source_free() || D.is_cycle_union()) continue;
            tested++;
            if (!has_qk_le(D, half - 1)) {
                ce_found++;
                cout << "  *** OUT-KERNEL STRICT EVEN-ORDER CE at n=" << n << " (ori=" << ori << ") ***\n  out_masks=[";
                for (int i = 0; i < n; i++) { if (i) cout << ","; cout << D.out[i]; }
                cout << "]\n";
                break;
            }
        }
        cout << "Out-Kernel Even n=" << n << ": tested=" << tested << " CEs=" << ce_found << "\n";
    }
    return 0;
}
