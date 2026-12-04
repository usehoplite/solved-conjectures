#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N;
        all_mask = (N == 32) ? ~0u : ((1u << N) - 1u);
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline uint32_t npp_vertex(const Digraph &D, int u) {
    uint32_t r = (1u << u) | D.out[u], o = D.out[u];
    while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t nmm_vertex(const Digraph &D, int b) {
    uint32_t r = (1u << b) | D.in[b], i = D.in[b];
    while (i) { int v = __builtin_ctz(i); i &= i - 1; r |= D.in[v]; }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v] & sub;
        cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

struct QKList { uint32_t qks[2048]; int cnt; bool capped; };

void enum_qks_rec(const Digraph &D, uint32_t sub, uint32_t cur, uint32_t avail, QKList &res) {
    if (res.cnt >= 2048) { res.capped = true; return; }
    if (avail == 0) { if (is_qk_induced(D, sub, cur)) res.qks[res.cnt++] = cur; return; }
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    enum_qks_rec(D, sub, cur, rest, res);
    if (res.capped) return;
    uint32_t adj_v = (D.out[v] | D.in[v]) & sub;
    enum_qks_rec(D, sub, cur | (1u << v), rest & ~adj_v, res);
}

void enum_qks_fast(const Digraph &D, uint32_t sub, QKList &res) {
    res.cnt = 0; res.capped = false;
    if (sub == 0) { res.qks[res.cnt++] = 0; return; }
    bool semi = true;
    uint32_t tmp = sub;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (((D.out[v] | D.in[v] | (1u << v)) & sub) != sub) { semi = false; break; }
    }
    if (semi) {
        uint32_t t = sub;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            if (is_qk_induced(D, sub, 1u << v)) res.qks[res.cnt++] = (1u << v);
        }
        return;
    }
    enum_qks_rec(D, sub, 0, sub, res);
}

// Returns bitmask of vertices u that have at least one valid M-Completion QK
uint32_t valid_seed_mask(const Digraph &D, uint32_t *npp_out = nullptr, uint32_t *B_out = nullptr) {
    uint32_t nmm[32];
    for (int b = 0; b < D.n; ++b) nmm[b] = nmm_vertex(D, b);
    uint32_t mask = 0;
    QKList qlist;
    for (int u = 0; u < D.n; ++u) {
        uint32_t npp_u = npp_vertex(D, u);
        uint32_t B = D.in[u] & ~npp_u;
        if (npp_out) npp_out[u] = npp_u;
        if (B_out) B_out[u] = B;
        if (B == 0) { mask |= (1u << u); continue; }
        uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
        if (M == 0) continue;
        bool killed = false;
        uint32_t bt = B;
        while (bt) {
            int b = __builtin_ctz(bt); bt &= bt - 1;
            if ((nmm[b] & M) == 0) { killed = true; break; }
        }
        if (killed) continue;
        enum_qks_fast(D, M, qlist);
        for (int i = 0; i < qlist.cnt; ++i) {
            uint32_t q = qlist.qks[i];
            bool ok = true;
            uint32_t btmp = B;
            while (btmp) {
                int b = __builtin_ctz(btmp); btmp &= btmp - 1;
                if ((q & nmm[b]) == 0) { ok = false; break; }
            }
            if (ok) { mask |= (1u << u); break; }
        }
    }
    return mask;
}

int main() {
    mt19937_64 rng(42);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // Test 10 deterministic seed rules across 100,000 random digraphs (n=6..12, ori & digons)
    // Rule 0: ANY argmax d+(u) is valid
    // Rule 1: ALL argmax d+(u) are valid
    // Rule 2: ANY argmin d-(u) is valid
    // Rule 3: ALL argmin d-(u) are valid
    // Rule 4: ANY argmax |N++[u]| is valid
    // Rule 5: ALL argmax |N++[u]| are valid
    // Rule 6: ANY argmin |B(u)| is valid
    // Rule 7: ALL argmin |B(u)| are valid
    // Rule 8: ANY argmax (d+(u) - d-(u)) is valid
    // Rule 9: ANY argmin |M(u)| is valid
    // Rule 10: ANY argmax |N++[u] U M(u)| = argmin |B(u)| (same as 6)
    // Rule 11: ANY vertex with maximal (|N++[u]|, d+(u)) is valid
    // Rule 12: ANY vertex with minimal (|B(u)|, d-(u)) is valid
    const int NRULES = 13;
    const char *names[NRULES] = {
        "ANY argmax d+", "ALL argmax d+",
        "ANY argmin d-", "ALL argmin d-",
        "ANY argmax |N++|", "ALL argmax |N++|",
        "ANY argmin |B|", "ALL argmin |B|",
        "ANY argmax (d+-d-)", "ANY argmin |M|",
        "ANY argmax (d+, -d-)", "ANY argmax (|N++|, d+)",
        "ANY argmin (|B|, d-)"
    };
    int fails[NRULES] = {0};
    int total = 0, empty_cnt = 0;

    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 6; n <= 11; ++n) {
            for (int t = 0; t < 5000; ++t) {
                Digraph D; D.init(n);
                double p = 0.2 + 0.65 * rand_real();
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rand_real() < p) {
                            if (digons && rand_real() < 0.25) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                uint32_t npp[32], B[32];
                uint32_t vm = valid_seed_mask(D, npp, B);
                total++;
                if (vm == 0) empty_cnt++;

                int dp[32], dm[32], nppc[32], bc[32], mc[32];
                int max_dp = -1, min_dm = 99, max_npp = -1, min_b = 99, max_diff = -99, min_m = 99;
                pair<int,int> best_dpdm = {-99, -99}, best_nppdp = {-99, -99}, best_bdm = {99, 99};
                for (int u = 0; u < n; ++u) {
                    dp[u] = __builtin_popcount(D.out[u]);
                    dm[u] = __builtin_popcount(D.in[u]);
                    nppc[u] = __builtin_popcount(npp[u]);
                    bc[u] = __builtin_popcount(B[u]);
                    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
                    mc[u] = __builtin_popcount(M);
                    max_dp = max(max_dp, dp[u]);
                    min_dm = min(min_dm, dm[u]);
                    max_npp = max(max_npp, nppc[u]);
                    min_b = min(min_b, bc[u]);
                    max_diff = max(max_diff, dp[u] - dm[u]);
                    min_m = min(min_m, mc[u]);
                    best_dpdm = max(best_dpdm, {dp[u], -dm[u]});
                    best_nppdp = max(best_nppdp, {nppc[u], dp[u]});
                    best_bdm = min(best_bdm, {bc[u], dm[u]});
                }

                uint32_t s[NRULES] = {0};
                for (int u = 0; u < n; ++u) {
                    if (dp[u] == max_dp) { s[0] |= (1u<<u); s[1] |= (1u<<u); }
                    if (dm[u] == min_dm) { s[2] |= (1u<<u); s[3] |= (1u<<u); }
                    if (nppc[u] == max_npp) { s[4] |= (1u<<u); s[5] |= (1u<<u); }
                    if (bc[u] == min_b) { s[6] |= (1u<<u); s[7] |= (1u<<u); }
                    if (dp[u] - dm[u] == max_diff) s[8] |= (1u<<u);
                    if (mc[u] == min_m) s[9] |= (1u<<u);
                    if (make_pair(dp[u], -dm[u]) == best_dpdm) s[10] |= (1u<<u);
                    if (make_pair(nppc[u], dp[u]) == best_nppdp) s[11] |= (1u<<u);
                    if (make_pair(bc[u], dm[u]) == best_bdm) s[12] |= (1u<<u);
                }

                for (int r = 0; r < NRULES; ++r) {
                    bool is_all = (r == 1 || r == 3 || r == 5 || r == 7);
                    bool ok = is_all ? ((s[r] & vm) == s[r]) : ((s[r] & vm) != 0);
                    if (!ok) fails[r]++;
                }
            }
        }
    }

    cout << "Tested " << total << " random digraphs (n=6..11, ori+dig), empty=" << empty_cnt << "\n";
    for (int r = 0; r < NRULES; ++r) {
        cout << "Rule " << setw(2) << r << " (" << setw(22) << left << names[r] << "): fails = " << fails[r] << "\n";
    }
    return 0;
}
