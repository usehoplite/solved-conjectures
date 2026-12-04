#include <bits/stdc++.h>
using namespace std;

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
};

struct EvalRes {
    int delta, delta_plus;
    int szI, szNp, szS, szT, szSafe;
};

inline EvalRes eval_mask(const FastDigraph& D, uint32_t I) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    uint32_t Np = 0, tmp = I;
    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; Np |= D.out[u]; }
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
    uint32_t S = S0 | Sp, T = 0;
    tmp = Sp;
    while (tmp) { int s = __builtin_ctz(tmp); tmp &= tmp - 1; T |= (D.out[s] & R); }
    T &= ~S;
    uint32_t Yp = R & ~(S | T);

    auto fp = [&](bool incSp) {
        uint32_t A = S0;
        while (A) {
            uint32_t evictors = Yp | Sp | (S0 & ~A);
            uint32_t Isafe = 0, t = I;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                if ((D.in[u] & evictors) == 0) Isafe |= (1u << u);
            }
            uint32_t dom1 = 0;
            t = Isafe;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; dom1 |= D.out[u]; }
            if (incSp) {
                t = Sp;
                while (t) { int s = __builtin_ctz(t); t &= t - 1; dom1 |= D.out[s]; }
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
    int safe = fp(false), safe_p = fp(true);
    int szI = __builtin_popcount(I), szNp = __builtin_popcount(Np);
    int szS = __builtin_popcount(S), szT = __builtin_popcount(T);
    return {szI - szNp + szS - szT - 2 * safe,
            szI - szNp + szS - szT - 2 * safe_p,
            szI, szNp, szS, szT, safe};
}

void enum_all_is(const FastDigraph& D, uint32_t cur, uint32_t allowed, vector<uint32_t>& out_is) {
    if (cur) out_is.push_back(cur);
    uint32_t m = allowed;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        enum_all_is(D, cur | (1u << v), m & ~(D.out[v] | D.in[v]), out_is);
    }
}

// Check unweighted Weighted-Hall-IS:
// An IS I is a Weighted-Hall-IS (m=1) if for EVERY subset A <= V(D) \ N^+[I],
// Wait: in Lanes 65/71/77, Weighted-Hall-IS (m=1) is an IS I such that
// for every nonempty subset S <= I, |N^+(S)| >= |S|? NO! That's the Hall condition on I.
// In Weighted-Hall-WLQK/IS: I is an IS such that for every A <= V \ I,
// wait: Hall condition for a matching from I into N^+(I) is |N^+(S)| >= |S| for all S<=I;
// Weighted-Hall-IS (unweighted, m=1) is an IS I such that for every subset A <= V,
// |N^+[I] \cap A| >= ... no, it's: for every nonempty A <= V\N^+[I], no!
// Let's check: in a bipartite graph between I and N^+(I), |N^+(S)| >= |S| for all S <= I.
// Wait: in Weighted-Hall-IS (Lane 71/77), an IS I satisfies: for every nonempty U <= V,
// wait: let's test BOTH:
// (a) Seed 1: argmax_I (|N^+(I)| - |I|)  [maximizing surplus]
// (b) Seed 2: argmax_I |N^+[I]|          [maximizing closed out-neighborhood]
// (c) Seed 3: max-|N^+[I]| among all ISs with |N^+(A)| >= |A| for all A <= I (Hall-out IS)
// (d) Seed 4: argmin_I (|I| - |N^+(I)| + |S(I)| - |T(I)|) [no-Safe-S0 formula]
// (e) Seed 5: maximal ISs only!

bool is_hall_out(const FastDigraph& D, uint32_t I) {
    for (uint32_t A = I; A; A = (A - 1) & I) {
        uint32_t Np = 0, t = A;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; Np |= D.out[u]; }
        Np &= ~A;
        if (__builtin_popcount(Np) < __builtin_popcount(A)) return false;
    }
    return true;
}

bool is_maximal_is(const FastDigraph& D, uint32_t I) {
    uint32_t blocked = I, t = I;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; blocked |= D.out[u] | D.in[u]; }
    return blocked == ((1u << D.n) - 1u);
}

struct SeedEval {
    int min_all, min_all_plus;
    int min_maxis; // min delta over maximal ISs
    int worst_seed1, best_seed1; // worst/best delta among ties of argmax (|N+|-|I|)
    int worst_seed2, best_seed2; // worst/best delta among ties of argmax |N+[I]|
    int worst_seed3, best_seed3; // worst/best delta among ties of max-|N+[I]| Hall-out IS
    int worst_seed4, best_seed4; // worst/best delta among ties of argmin (|I|-|N+|+|S|-|T|)
    int min_nosafe; // min (|I|-|N+|+|S|-|T|) WITHOUT Safe-S0
};

SeedEval eval_seeds(const FastDigraph& D) {
    vector<uint32_t> iss;
    enum_all_is(D, 0, (1u << D.n) - 1u, iss);
    SeedEval se;
    se.min_all = se.min_all_plus = se.min_maxis = se.min_nosafe = 1e9;
    int b1 = -1e9, b2 = -1e9, b3 = -1e9, b4 = 1e9;
    se.worst_seed1 = se.worst_seed2 = se.worst_seed3 = se.worst_seed4 = -1e9;
    se.best_seed1 = se.best_seed2 = se.best_seed3 = se.best_seed4 = 1e9;

    for (uint32_t I : iss) {
        auto r = eval_mask(D, I);
        se.min_all = min(se.min_all, r.delta);
        se.min_all_plus = min(se.min_all_plus, r.delta_plus);
        if (is_maximal_is(D, I)) se.min_maxis = min(se.min_maxis, r.delta);
        int surp = r.szNp - r.szI;
        int cov = r.szNp + r.szI;
        int nosafe = r.szI - r.szNp + r.szS - r.szT;
        se.min_nosafe = min(se.min_nosafe, nosafe);

        if (surp > b1) { b1 = surp; se.best_seed1 = se.worst_seed1 = r.delta; }
        else if (surp == b1) { se.best_seed1 = min(se.best_seed1, r.delta); se.worst_seed1 = max(se.worst_seed1, r.delta); }

        if (cov > b2) { b2 = cov; se.best_seed2 = se.worst_seed2 = r.delta; }
        else if (cov == b2) { se.best_seed2 = min(se.best_seed2, r.delta); se.worst_seed2 = max(se.worst_seed2, r.delta); }

        if (nosafe < b4) { b4 = nosafe; se.best_seed4 = se.worst_seed4 = r.delta; }
        else if (nosafe == b4) { se.best_seed4 = min(se.best_seed4, r.delta); se.worst_seed4 = max(se.worst_seed4, r.delta); }

        if (cov >= b3 && is_hall_out(D, I)) {
            if (cov > b3) { b3 = cov; se.best_seed3 = se.worst_seed3 = r.delta; }
            else { se.best_seed3 = min(se.best_seed3, r.delta); se.worst_seed3 = max(se.worst_seed3, r.delta); }
        }
    }
    return se;
}

void print_graph(const FastDigraph& D) {
    cout << "  Graph n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; u++) {
        for (int v = 0; v < D.n; v++) if (D.has_arc(u, v)) cout << u << "->" << v << " ";
    }
    cout << "\n";
}

// Targeted SA trying to maximize a chosen metric (0=min_all, 1=best_seed1, 2=best_seed2, 3=best_seed3, 4=min_maxis, 5=min_nosafe)
void attack_metric(int metric, const string& name, int n, bool oriented, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int thr = (n % 2 == 0) ? 1 : 0;
    int best_val = -1000;
    FastDigraph best_D(n);
    bool found_ce = false;

    auto get_val = [&](const SeedEval& se) {
        if (metric == 0) return se.min_all;
        if (metric == 1) return se.best_seed1;
        if (metric == 2) return se.best_seed2;
        if (metric == 3) return se.best_seed3;
        if (metric == 4) return se.min_maxis;
        return se.min_nosafe;
    };

    for (int r = 0; r < restarts && !found_ce; r++) {
        FastDigraph D(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        double p = (r % 3 == 0) ? 0.15 : (r % 3 == 1 ? 0.30 : 0.45);
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++) {
                if (u == v || D.has_arc(u, v)) continue;
                if (oriented && D.has_arc(v, u)) continue;
                if ((rng() % 10000) < p * 10000) D.add_arc(u, v);
            }
        int cur = get_val(eval_seeds(D));
        if (cur > best_val) { best_val = cur; best_D = D; }
        if (cur > thr) { found_ce = true; break; }

        for (int s = 0; s < steps; s++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            FastDigraph G = D;
            if (G.has_arc(u, v)) {
                G.del_arc(u, v);
                if (oriented && (rng() % 3 == 0)) G.add_arc(v, u);
            } else {
                if (oriented && G.has_arc(v, u)) { G.del_arc(v, u); G.add_arc(u, v); }
                else G.add_arc(u, v);
            }
            if (!G.is_source_free() || !G.is_sink_free() || !G.is_sc()) continue;
            int nxt = get_val(eval_seeds(G));
            double T = 2.0 * pow(0.05, (double)s / steps);
            if (nxt >= cur || (double)(rng() % 100000) / 100000.0 < exp((nxt - cur) / T)) {
                D = G; cur = nxt;
                if (cur > best_val) { best_val = cur; best_D = D; }
                if (cur > thr) { found_ce = true; break; }
            }
        }
    }
    cout << "[" << name << "] n=" << n << " ori=" << oriented << " thr=" << thr
         << " | best=" << best_val << (found_ce ? " *** CE FOUND ***" : " (0 CEs)") << "\n";
    if (found_ce) {
        auto se = eval_seeds(best_D);
        cout << "  Full stats on CE: min_all=" << se.min_all << " min_maxis=" << se.min_maxis
             << " best_s1=" << se.best_seed1 << " best_s2=" << se.best_seed2
             << " best_s3=" << se.best_seed3 << " min_nosafe=" << se.min_nosafe << "\n";
        print_graph(best_D);
    }
}

int main() {
    vector<pair<int, string>> metrics = {
        {1, "Seed1:max(N+-I)"},
        {2, "Seed2:max|N+[I]|"},
        {3, "Seed3:Hall-out"},
        {4, "Seed5:Maximal-IS"},
        {5, "Seed4:NoSafeS0"}
    };
    for (auto [m, name] : metrics) {
        for (int n : {9, 11, 13}) {
            attack_metric(m, name, n, true, 30, 500, 10000 + m * 100 + n);
            attack_metric(m, name, n, false, 30, 500, 20000 + m * 100 + n);
        }
    }
    return 0;
}
