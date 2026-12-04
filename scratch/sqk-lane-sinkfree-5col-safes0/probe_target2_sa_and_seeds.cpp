#include <bits/stdc++.h>
using namespace std;

// Bitmask-based fast digraph for n <= 20
struct FastDigraph {
    int n;
    uint32_t out[24], in[24];
    FastDigraph(int n=0) : n(n) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == ((1u << n) - 1u);
    }
    bool is_is(uint32_t mask) const {
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
};

struct DeltaPair {
    int delta, delta_plus;
    int szI, szNp, szS, szT, szSafe;
};

inline DeltaPair eval_mask(const FastDigraph& D, uint32_t I) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    uint32_t Np = 0;
    uint32_t tmp = I;
    while (tmp) {
        int u = __builtin_ctz(tmp); tmp &= tmp - 1;
        Np |= D.out[u];
    }
    Np &= ~I;
    uint32_t R = all & ~(I | Np);
    uint32_t S0 = 0, Sp = 0;
    tmp = R;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if ((D.in[v] & R) == 0) {
            if (D.out[v] & R) Sp |= (1u << v);
            else S0 |= (1u << v);
        }
    }
    uint32_t S = S0 | Sp;
    uint32_t T = 0;
    tmp = Sp;
    while (tmp) {
        int s = __builtin_ctz(tmp); tmp &= tmp - 1;
        T |= (D.out[s] & R);
    }
    T &= ~S;
    uint32_t Yp = R & ~(S | T);

    auto fp = [&](bool incSp) {
        uint32_t A = S0;
        while (A) {
            uint32_t evictors = Yp | Sp | (S0 & ~A);
            uint32_t Isafe = 0;
            uint32_t t = I;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                if ((D.in[u] & evictors) == 0) Isafe |= (1u << u);
            }
            uint32_t dom1 = 0;
            t = Isafe;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                dom1 |= D.out[u];
            }
            if (incSp) {
                t = Sp;
                while (t) {
                    int s = __builtin_ctz(t); t &= t - 1;
                    dom1 |= D.out[s];
                }
            }
            uint32_t newA = 0;
            t = A;
            while (t) {
                int s = __builtin_ctz(t); t &= t - 1;
                if (D.in[s] & dom1) newA |= (1u << s);
            }
            if (newA == A) break;
            A = newA;
        }
        return __builtin_popcount(A);
    };
    int safe = fp(false);
    int safe_p = fp(true);
    int szI = __builtin_popcount(I);
    int szNp = __builtin_popcount(Np);
    int szS = __builtin_popcount(S);
    int szT = __builtin_popcount(T);
    return {szI - szNp + szS - szT - 2 * safe,
            szI - szNp + szS - szT - 2 * safe_p,
            szI, szNp, szS, szT, safe};
}

// Enumerate all nonempty ISs via Bron-Kerbosch-like DFS
void enum_all_is(const FastDigraph& D, int idx, uint32_t cur, uint32_t allowed,
                 vector<uint32_t>& out_is) {
    if (cur) out_is.push_back(cur);
    uint32_t m = allowed;
    while (m) {
        int v = __builtin_ctz(m);
        m &= m - 1;
        uint32_t next_allowed = m & ~(D.out[v] | D.in[v]);
        enum_all_is(D, v + 1, cur | (1u << v), next_allowed, out_is);
    }
}

// Check unweighted Weighted-Hall-IS: for all nonempty A <= I, |N^+(A)| >= |A|?
// Wait: in Weighted-Hall-IS, I is an IS such that for all A <= I, |N^+_D(A)| >= |A|?
// Let's check: Hall condition is |N^+[A]| >= 2|A|, i.e., |N^+_D(A)| >= |A| for all A <= I,
// AND I is a QK or maximal? Wait: Weighted-Hall-IS in Lane 65/71/77 is:
// an IS I such that for every subset A <= V\I, ... no, Hall-IS is:
// I is an IS maximizing |N^+(I)| - |I|, or I such that |N^+(I) \cap ...|?
// Specifically, let's test:
// Seed 1: argmax_{I} (|N^+(I)| - |I|)
// Seed 2: argmax_{I} |N^+[I]|
// Seed 3: IS I satisfying Hall-out condition (|N^+(A)| >= |A| for all A<=I) AND maximizing |I| (or |N^+[I]|),
//         AND also IS I with |N^+[I]| >= n/2 and for all A <= V\N^+[I] ... wait, let's check both!
// Seed 4: argmax_{I} (|N^+(I)| - |I| + |T(I)| - |S(I)|) (without Safe-S0)

struct SeedStats {
    int fails_all = 0;
    int fails_all_plus = 0;
    int fails_seed1 = 0; // max (|N+| - |I|)
    int fails_seed2 = 0; // max |N+[I]|
    int fails_seed3 = 0; // max |N+[I]| among Hall-IS (all A<=I have |N+(A)|>=|A|)
    int fails_seed4 = 0; // min (|I| - |N+| + |S| - |T|) evaluated with Safe-S0
    int best_all_margin = -1000; // max over graphs of (min_delta - thr)
};

bool is_hall_is(const FastDigraph& D, uint32_t I) {
    // Check every nonempty submask A of I has |N^+(A)| >= |A|
    for (uint32_t A = I; A; A = (A - 1) & I) {
        uint32_t Np = 0, t = A;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; Np |= D.out[u]; }
        Np &= ~A;
        if (__builtin_popcount(Np) < __builtin_popcount(A)) return false;
    }
    return true;
}

void run_sa(int n, bool oriented, bool require_sc, int restarts, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    int thr = (n % 2 == 0) ? 1 : 0;
    int best_global_min_d = -100;
    int best_global_min_dp = -100;
    FastDigraph best_D(n);
    int seed1_fail = 0, seed2_fail = 0, seed4_fail = 0;
    int ce_all = 0;

    for (int r = 0; r < restarts; r++) {
        // Build random sink-free source-free (and SC if required) digraph
        FastDigraph D(n);
        // Start with a Hamiltonian cycle so it's SC, sf, skf
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        double p = (r % 3 == 0) ? 0.12 : (r % 3 == 1 ? 0.25 : 0.45);
        for (int u = 0; u < n; u++) {
            for (int v = 0; v < n; v++) {
                if (u == v || D.has_arc(u, v)) continue;
                if (oriented && D.has_arc(v, u)) continue;
                if ((rng() % 10000) < p * 10000) D.add_arc(u, v);
            }
        }
        auto eval_graph = [&](const FastDigraph& G) -> pair<int, int> {
            vector<uint32_t> iss;
            enum_all_is(G, 0, 0, (1u << n) - 1u, iss);
            int md = 1e9, mdp = 1e9;
            for (uint32_t I : iss) {
                auto res = eval_mask(G, I);
                if (res.delta < md) md = res.delta;
                if (res.delta_plus < mdp) mdp = res.delta_plus;
                if (mdp <= thr - 3) break; // early exit only if very negative? No, we want smooth gradient!
            }
            return {md, mdp};
        };
        auto eval_graph_exact = [&](const FastDigraph& G) -> pair<int, int> {
            vector<uint32_t> iss;
            enum_all_is(G, 0, 0, (1u << n) - 1u, iss);
            int md = 1e9, mdp = 1e9;
            int cnt_bad = 0;
            for (uint32_t I : iss) {
                auto res = eval_mask(G, I);
                if (res.delta < md) md = res.delta;
                if (res.delta_plus < mdp) mdp = res.delta_plus;
                if (res.delta <= thr) cnt_bad++;
            }
            // Return (md * 1000 - cnt_bad) as smooth score, and mdp
            return {md * 10000 - min(cnt_bad, 9999), mdp};
        };

        auto cur_sc = eval_graph_exact(D);
        int cur_md = (cur_sc.first >= 0) ? (cur_sc.first + 9999) / 10000 : (cur_sc.first / 10000);
        // Actually let's just store (md, cnt_pass) explicitly!
        auto eval_full = [&](const FastDigraph& G, int& out_md, int& out_mdp, int& out_cnt_pass) {
            vector<uint32_t> iss;
            enum_all_is(G, 0, 0, (1u << n) - 1u, iss);
            out_md = 1e9; out_mdp = 1e9; out_cnt_pass = 0;
            for (uint32_t I : iss) {
                auto res = eval_mask(G, I);
                if (res.delta < out_md) out_md = res.delta;
                if (res.delta_plus < out_mdp) out_mdp = res.delta_plus;
                if (res.delta <= thr) out_cnt_pass++;
            }
        };
        int md, mdp, cnt_pass;
        eval_full(D, md, mdp, cnt_pass);
        double cur_obj = md * 100.0 - log2(cnt_pass + 1.0);

        for (int step = 0; step < steps_per_restart; step++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            FastDigraph G = D;
            if (G.has_arc(u, v)) {
                G.del_arc(u, v);
                if (oriented && (rng() % 3 == 0)) G.add_arc(v, u);
            } else {
                if (oriented && G.has_arc(v, u)) {
                    G.del_arc(v, u);
                    G.add_arc(u, v);
                } else {
                    G.add_arc(u, v);
                }
            }
            if (!G.is_source_free() || !G.is_sink_free()) continue;
            if (require_sc && !G.is_sc()) continue;

            int nmd, nmdp, ncnt;
            eval_full(G, nmd, nmdp, ncnt);
            double nobj = nmd * 100.0 - log2(ncnt + 1.0);
            double T = 10.0 * pow(0.01, (double)step / steps_per_restart);
            if (nobj >= cur_obj || (double)(rng() % 100000) / 100000.0 < exp((nobj - cur_obj) / T)) {
                D = G; md = nmd; mdp = nmdp; cnt_pass = ncnt; cur_obj = nobj;
                if (md > best_global_min_d || (md == best_global_min_d && mdp > best_global_min_dp)) {
                    best_global_min_d = md;
                    best_global_min_dp = mdp;
                    best_D = D;
                }
                if (md > thr) { ce_all++; break; }
            }
        }
        // Also check the 3 constructive seeds on the final SA graph D
        vector<uint32_t> iss;
        enum_all_is(D, 0, 0, (1u << n) - 1u, iss);
        int best_surp = -1e9, best_cov = -1e9, best_nosafe = 1e9;
        int s1_min_d = 1e9, s2_min_d = 1e9, s4_min_d = 1e9;
        for (uint32_t I : iss) {
            auto res = eval_mask(D, I);
            int surp = res.szNp - res.szI;
            int cov = res.szNp + res.szI;
            int nosafe = res.szI - res.szNp + res.szS - res.szT;
            if (surp > best_surp) { best_surp = surp; s1_min_d = res.delta; }
            else if (surp == best_surp) s1_min_d = min(s1_min_d, res.delta);
            if (cov > best_cov) { best_cov = cov; s2_min_d = res.delta; }
            else if (cov == best_cov) s2_min_d = min(s2_min_d, res.delta);
            if (nosafe < best_nosafe) { best_nosafe = nosafe; s4_min_d = res.delta; }
            else if (nosafe == best_nosafe) s4_min_d = min(s4_min_d, res.delta);
        }
        if (s1_min_d > thr) seed1_fail++;
        if (s2_min_d > thr) seed2_fail++;
        if (s4_min_d > thr) seed4_fail++;
    }
    cout << "SA n=" << n << " ori=" << oriented << " sc=" << require_sc
         << " thr=" << thr << " restarts=" << restarts
         << " | best_min_d=" << best_global_min_d << " best_min_d+=" << best_global_min_dp
         << " ce_all=" << ce_all
         << " | seed_fails(surp/cov/nosafe)=" << seed1_fail << "/" << seed2_fail << "/" << seed4_fail << "\n";
}

int main() {
    for (int n : {9, 11, 12, 13, 14, 15}) {
        run_sa(n, true, true, 25, 400, 1000 + n);
        run_sa(n, false, true, 25, 400, 2000 + n);
    }
    return 0;
}
