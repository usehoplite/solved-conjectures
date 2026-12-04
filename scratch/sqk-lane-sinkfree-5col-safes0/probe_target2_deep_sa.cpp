#include <bits/stdc++.h>
using namespace std;

struct FastDigraph {
    int n;
    uint32_t out[32], in[32];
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
        uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == all;
    }
};

struct EvalRes {
    int delta, delta_plus;
    int szI, szNp, szS, szT, szSafe;
};

inline EvalRes eval_mask(const FastDigraph& D, uint32_t I) {
    int n = D.n;
    uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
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

bool is_hall_out(const FastDigraph& D, uint32_t I) {
    for (uint32_t A = I; A; A = (A - 1) & I) {
        uint32_t Np = 0, t = A;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; Np |= D.out[u]; }
        Np &= ~A;
        if (__builtin_popcount(Np) < __builtin_popcount(A)) return false;
    }
    return true;
}

void enum_all_is(const FastDigraph& D, uint32_t cur, uint32_t allowed, vector<uint32_t>& out_is) {
    if (cur) out_is.push_back(cur);
    uint32_t m = allowed;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        enum_all_is(D, cur | (1u << v), m & ~(D.out[v] | D.in[v]), out_is);
    }
}

// Evaluate Seed 1-max (max (|N+|-|I|), tie-break max |I|), Seed 3 (max |N+[I]| among Hall-out), and ALL-IS
struct Metrics {
    int min_all, min_all_plus;
    int worst_s1max, best_s1max;
    int worst_s3, best_s3;
};

Metrics eval_all_metrics(const FastDigraph& D) {
    vector<uint32_t> iss;
    enum_all_is(D, 0, (1u << D.n) - 1u, iss);
    Metrics M;
    M.min_all = M.min_all_plus = 1e9;
    int best_surp = -1e9, best_szI = -1e9;
    M.worst_s1max = -1e9; M.best_s1max = 1e9;
    int best_hcov = -1e9;
    M.worst_s3 = -1e9; M.best_s3 = 1e9;

    for (uint32_t I : iss) {
        auto r = eval_mask(D, I);
        M.min_all = min(M.min_all, r.delta);
        M.min_all_plus = min(M.min_all_plus, r.delta_plus);
        int surp = r.szNp - r.szI;
        if (surp > best_surp || (surp == best_surp && r.szI > best_szI)) {
            best_surp = surp; best_szI = r.szI;
            M.best_s1max = M.worst_s1max = r.delta;
        } else if (surp == best_surp && r.szI == best_szI) {
            M.best_s1max = min(M.best_s1max, r.delta);
            M.worst_s1max = max(M.worst_s1max, r.delta);
        }
        int cov = r.szNp + r.szI;
        if (cov >= best_hcov && is_hall_out(D, I)) {
            if (cov > best_hcov) {
                best_hcov = cov;
                M.best_s3 = M.worst_s3 = r.delta;
            } else {
                M.best_s3 = min(M.best_s3, r.delta);
                M.worst_s3 = max(M.worst_s3, r.delta);
            }
        }
    }
    return M;
}

void print_graph(const FastDigraph& D) {
    cout << "  n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (D.has_arc(u, v)) cout << u << "->" << v << " ";
    cout << "\n";
}

// mode: 0 = worst_s1max, 1 = best_s1max, 2 = worst_s3, 3 = best_s3, 4 = min_all
void attack(int mode, const string& name, int n, bool oriented, bool req_sc, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int thr = (n % 2 == 0) ? 1 : 0;
    int best_val = -1000;
    FastDigraph best_D(n);
    bool ce = false;

    auto getv = [&](const Metrics& M) {
        if (mode == 0) return M.worst_s1max;
        if (mode == 1) return M.best_s1max;
        if (mode == 2) return M.worst_s3;
        if (mode == 3) return M.best_s3;
        return M.min_all;
    };

    for (int r = 0; r < restarts && !ce; r++) {
        FastDigraph D(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        double p = (r % 3 == 0) ? 0.12 : (r % 3 == 1 ? 0.25 : 0.40);
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++) {
                if (u == v || D.has_arc(u, v)) continue;
                if (oriented && D.has_arc(v, u)) continue;
                if ((rng() % 10000) < p * 10000) D.add_arc(u, v);
            }
        int cur = getv(eval_all_metrics(D));
        if (cur > best_val) { best_val = cur; best_D = D; }
        if (cur > thr) { ce = true; break; }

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
            if (!G.is_source_free() || !G.is_sink_free()) continue;
            if (req_sc && !G.is_sc()) continue;
            int nxt = getv(eval_all_metrics(G));
            double T = 1.5 * pow(0.05, (double)s / steps);
            if (nxt >= cur || (double)(rng() % 100000) / 100000.0 < exp((nxt - cur) / T)) {
                D = G; cur = nxt;
                if (cur > best_val) { best_val = cur; best_D = D; }
                if (cur > thr) { ce = true; break; }
            }
        }
    }
    cout << "[" << name << "] n=" << n << " ori=" << oriented << " sc=" << req_sc
         << " thr=" << thr << " | best=" << best_val << (ce ? " *** CE ***" : " (0 CEs)") << "\n";
    if (ce) {
        auto M = eval_all_metrics(best_D);
        cout << "  min_all=" << M.min_all << " s1max=[" << M.best_s1max << "," << M.worst_s1max
             << "] s3=[" << M.best_s3 << "," << M.worst_s3 << "]\n";
        print_graph(best_D);
    }
}

// Also test C_3[P_7] (n=21), P_7[C_3] (n=21), and C_3[C_3] (n=9)
void test_lex_products() {
    cout << "\n=== Non-leaf lexicographic blowups ===\n";
    int qr7[7] = {0, 1, 1, 0, 1, 0, 0};
    // 1. C_3[P_7] (n=21, ori, SC, sink-free)
    {
        FastDigraph D(21);
        for (int b = 0; b < 3; b++) {
            for (int i = 0; i < 7; i++)
                for (int j = 0; j < 7; j++)
                    if (i != j && qr7[(j - i + 7) % 7]) D.add_arc(7*b + i, 7*b + j);
            int nb = (b + 1) % 3;
            for (int i = 0; i < 7; i++)
                for (int j = 0; j < 7; j++)
                    D.add_arc(7*b + i, 7*nb + j);
        }
        // Max IS size is 3 (1 per bag? No, bags have arcs between them, so alpha(C_3[P_7]) = 1!!)
        auto M = eval_all_metrics(D);
        cout << "  C_3[P_7] (n=21, thr=0): min_all=" << M.min_all << " s1max=[" << M.best_s1max << "," << M.worst_s1max
             << "] s3=[" << M.best_s3 << "," << M.worst_s3 << "]\n";
    }
    // 2. P_7[C_3] (n=21, ori, SC, sink-free)
    {
        FastDigraph D(21);
        for (int b = 0; b < 7; b++) {
            D.add_arc(3*b, 3*b+1); D.add_arc(3*b+1, 3*b+2); D.add_arc(3*b+2, 3*b);
            for (int nb = 0; nb < 7; nb++)
                if (b != nb && qr7[(nb - b + 7) % 7])
                    for (int i = 0; i < 3; i++)
                        for (int j = 0; j < 3; j++)
                            D.add_arc(3*b + i, 3*nb + j);
        }
        auto M = eval_all_metrics(D);
        cout << "  P_7[C_3] (n=21, thr=0): min_all=" << M.min_all << " s1max=[" << M.best_s1max << "," << M.worst_s1max
             << "] s3=[" << M.best_s3 << "," << M.worst_s3 << "]\n";
    }
}

int main() {
    test_lex_products();
    cout << "\n=== Dedicated SA on Seed 1-max, Seed 3 (Hall-out), and ALL-IS ===\n";
    for (int n : {11, 13, 15}) {
        attack(0, "worst_s1max", n, true, true, 25, 400, 100 + n);
        attack(1, "best_s1max",  n, true, true, 25, 400, 200 + n);
        attack(2, "worst_s3",    n, true, true, 25, 400, 300 + n);
        attack(3, "best_s3",     n, true, true, 25, 400, 400 + n);
    }
    for (int n : {16, 17}) {
        attack(4, "ALL-IS", n, true, true, 15, 250, 500 + n);
        attack(4, "ALL-IS", n, false, true, 15, 250, 600 + n);
    }
    return 0;
}
