#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    void rebuild_in() {
        in.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            u64 m = out[u];
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; in[v] |= (1ULL << u); }
        }
    }
    bool is_source_free(u64 sub) const {
        u64 m = sub;
        while (m) { int v = __builtin_ctzll(m); m &= m - 1; if ((in[v] & sub) == 0) return false; }
        return true;
    }
    u64 nplus(u64 S) const {
        u64 res = 0, m = S;
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; res |= out[u]; }
        return res;
    }
};

void enum_indep_ext(const Digraph& D, u64 allowed, u64 Q, vector<u64>& out_qks, int limit) {
    if ((int)out_qks.size() >= limit) return;
    out_qks.push_back(Q);
    while (allowed) {
        int u = __builtin_ctzll(allowed);
        allowed &= allowed - 1;
        enum_indep_ext(D, allowed & ~(D.out[u] | D.in[u]), Q | (1ULL << u), out_qks, limit);
        if ((int)out_qks.size() >= limit) return;
    }
}

void enum_all_qks(const Digraph& D, u64 allowed, u64 Q, u64 target, vector<u64>& out_qks, int limit) {
    if ((int)out_qks.size() >= limit) return;
    u64 d1 = Q | D.nplus(Q);
    u64 d2 = d1 | D.nplus(d1);
    u64 uncov = target & ~d2;
    if (!uncov) { enum_indep_ext(D, allowed, Q, out_qks, limit); return; }
    int best_cnt = 1000; u64 best_cands = 0;
    u64 m = uncov;
    while (m) {
        int v = __builtin_ctzll(m); m &= m - 1;
        u64 cands = (1ULL << v) | D.in[v];
        u64 in1 = D.in[v];
        while (in1) { int u = __builtin_ctzll(in1); in1 &= in1 - 1; cands |= D.in[u]; }
        cands &= allowed;
        int cnt = __builtin_popcountll(cands);
        if (cnt == 0) return;
        if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
    }
    int u = __builtin_ctzll(best_cands);
    enum_all_qks(D, allowed & ~((1ULL << u) | D.out[u] | D.in[u]), Q | (1ULL << u), target, out_qks, limit);
    enum_all_qks(D, allowed & ~(1ULL << u), Q, target, out_qks, limit);
}

// Return (max_cover_size, num_full_np_pairs)
pair<int,int> eval_np_cover(const Digraph& D) {
    u64 all = (1ULL << D.n) - 1;
    vector<u64> qks;
    enum_all_qks(D, all, 0, all, qks, 1500);
    int best_cov = 0, full_pairs = 0;
    vector<u64> d1(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) d1[i] = (qks[i] | D.nplus(qks[i])) & all;
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) {
                int cov = __builtin_popcountll(d1[i] | d1[j]);
                if (cov > best_cov) best_cov = cov;
                if (cov == D.n) {
                    full_pairs++;
                    if (full_pairs >= 50) return {D.n, full_pairs};
                }
            }
        }
    }
    return {best_cov, full_pairs};
}

mt19937_64 rng(314159);

int main() {
    // Score = (n - best_cov) * 1000 - full_pairs (we want to MAXIMIZE n - best_cov, i.e., minimize best_cov and full_pairs)
    int min_full = 1e9;
    int max_miss = 0;
    long long evals = 0;
    for (int restart = 0; restart < 200; ++restart) {
        int n = 7 + (restart % 7); // 7..13
        bool dig = (restart & 1);
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = (i < 5) ? i : (rng() % 5);
        Digraph D(n);
        for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) {
            if (col[u] == col[v]) continue;
            if (dig) {
                if ((rng() % 100) < 40) D.add_arc(u, v);
                if ((rng() % 100) < 40) D.add_arc(v, u);
            } else {
                if ((rng() % 100) < 70) {
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }
            }
        }
        for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
            int u = rng() % n; while (col[u] == col[v]) u = rng() % n;
            D.add_arc(u, v);
            if (!dig) { D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v); }
        }
        D.rebuild_in();
        if (!D.is_source_free((1ULL << n) - 1)) continue;
        auto [bc, fp] = eval_np_cover(D);
        evals++;
        int cur = fp + (bc == n ? 100 : (bc * 10));
        if (fp < min_full) min_full = fp;
        if (n - bc > max_miss) max_miss = n - bc;
        double T = 10.0;
        for (int step = 0; step < 500; ++step) {
            T *= 0.992;
            int u = rng() % n, v = rng() % n;
            if (u == v || col[u] == col[v]) continue;
            Digraph D2 = D;
            bool has_uv = (D2.out[u] >> v) & 1;
            if (has_uv) { D2.out[u] &= ~(1ULL << v); D2.in[v] &= ~(1ULL << u); }
            else {
                D2.out[u] |= (1ULL << v); D2.in[v] |= (1ULL << u);
                if (!dig) { D2.out[v] &= ~(1ULL << u); D2.in[u] &= ~(1ULL << v); }
            }
            if (!D2.is_source_free((1ULL << n) - 1)) continue;
            auto [bc2, fp2] = eval_np_cover(D2);
            evals++;
            if (fp2 == 0) {
                // Double-check uncapped!
                vector<u64> allq;
                u64 all = (1ULL << n) - 1;
                enum_all_qks(D2, all, 0, all, allq, 1000000);
                bool real_fail = true;
                for (size_t i = 0; i < allq.size() && real_fail; ++i) {
                    u64 d1i = (allq[i] | D2.nplus(allq[i])) & all;
                    for (size_t j = i + 1; j < allq.size(); ++j) {
                        if ((allq[i] & allq[j]) == 0) {
                            u64 d1j = (allq[j] | D2.nplus(allq[j])) & all;
                            if ((d1i | d1j) == all) { real_fail = false; break; }
                        }
                    }
                }
                if (real_fail) {
                    cout << "FOUND 5-COL WITH NO 2-DISJ-QK N+-COVER! n=" << n << " dig=" << dig
                         << " total_qks=" << allq.size() << " best_cov=" << bc2 << "/" << n << "\n";
                    for (int a = 0; a < n; ++a) {
                        cout << "  v" << a << "(c" << col[a] << ") ->";
                        for (int b = 0; b < n; ++b) if ((D2.out[a] >> b) & 1) cout << " " << b;
                        cout << "\n";
                    }
                    return 0;
                }
            }
            if (fp2 < min_full) min_full = fp2;
            if (n - bc2 > max_miss) max_miss = n - bc2;
            int nxt = fp2 + (bc2 == n ? 100 : (bc2 * 10));
            int delta = nxt - cur;
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / T)) {
                D = D2; cur = nxt;
            }
        }
    }
    cout << "SA (" << evals << " evals): min_full_np_pairs=" << min_full << ", max_miss=" << max_miss << "\n";
    return 0;
}
