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
    bool is_indep(u64 S) const { return (nplus(S) & S) == 0; }
};

// Count disjoint QK pairs (or at least check if count == 0)
void enum_qks(const Digraph& D, u64 allowed, u64 Q, u64 target, vector<u64>& out_qks, int limit) {
    if ((int)out_qks.size() >= limit) return;
    u64 d1 = Q | D.nplus(Q);
    u64 d2 = d1 | D.nplus(d1);
    u64 uncov = target & ~d2;
    if (!uncov) { out_qks.push_back(Q); return; }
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
    enum_qks(D, allowed & ~((1ULL << u) | D.out[u] | D.in[u]), Q | (1ULL << u), target, out_qks, limit);
    enum_qks(D, allowed & ~(1ULL << u), Q, target, out_qks, limit);
}

// Score: number of disjoint QK pairs (capped), want 0!
int count_disj_pairs(const Digraph& D, int& num_qks) {
    u64 all = (1ULL << D.n) - 1;
    vector<u64> qks;
    enum_qks(D, all, 0, all, qks, 400);
    num_qks = (int)qks.size();
    int pairs = 0;
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) {
                pairs++;
                if (pairs >= 200) return pairs;
            }
        }
    }
    return pairs;
}

mt19937_64 rng(2026);

int main() {
    // SA trying to minimize disjoint QK pairs on 5-colorable digraphs (n=5..14, with/without sinks, with/without digons)
    int min_pairs = 1e9;
    int min_qks = 1e9;
    long long evals = 0;
    for (int restart = 0; restart < 200; ++restart) {
        int n = 5 + (restart % 10); // 5..14
        bool dig = (restart & 1);
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = (i < 5) ? i : (rng() % 5);
        Digraph D(n);
        for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) {
            if (u == v || col[u] == col[v]) continue;
            if (!dig && ((D.out[v] >> u) & 1)) continue;
            if ((rng() % 100) < 40) D.add_arc(u, v);
        }
        for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
            int u = rng() % n;
            while (col[u] == col[v]) u = rng() % n;
            D.add_arc(u, v);
            if (!dig) { D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v); }
        }
        D.rebuild_in();
        if (!D.is_source_free((1ULL << n) - 1)) continue;
        int nq = 0;
        int cur = count_disj_pairs(D, nq);
        evals++;
        min_pairs = min(min_pairs, cur);
        min_qks = min(min_qks, nq);
        double T = 5.0;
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
            int nq2 = 0;
            int nxt = count_disj_pairs(D2, nq2);
            evals++;
            if (nxt < min_pairs) {
                min_pairs = nxt;
                if (nxt == 0) {
                    cout << "FOUND 5-COL WITH 0 DISJOINT QK PAIRS! n=" << n << " dig=" << dig << " nq=" << nq2 << "\n";
                    for (int a = 0; a < n; ++a) {
                        cout << "  v" << a << "(c" << col[a] << ") ->";
                        for (int b = 0; b < n; ++b) if ((D2.out[a] >> b) & 1) cout << " " << b;
                        cout << "\n";
                    }
                    return 0;
                }
            }
            min_qks = min(min_qks, nq2);
            int delta = nxt - cur;
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / T)) {
                D = D2; cur = nxt;
            }
        }
    }
    cout << "SA (" << evals << " evals): min_disj_pairs=" << min_pairs << ", min_qks=" << min_qks << "\n";
    return 0;
}
