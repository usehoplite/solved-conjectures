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
        uint32_t all = (1u << n) - 1u;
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

// mode: 0 = worst_s1max, 1 = best_s1max, 2 = worst_s3, 3 = best_s3, 4 = min_all
void attack_sparse(int mode, const string& name, int n, bool oriented, bool req_sc, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int thr = (n % 2 == 0) ? 1 : 0;
    int best_val = -1000;
    FastDigraph best_D(n);
    bool ce = false;

    auto eval_m = [&](const FastDigraph& D) {
        vector<uint32_t> iss;
        enum_all_is(D, 0, (1u << D.n) - 1u, iss);
        int min_all = 1e9, best_surp = -1e9, best_szI = -1e9;
        int worst_s1 = -1e9, best_s1 = 1e9;
        int best_hcov = -1e9, worst_s3 = -1e9, best_s3 = 1e9;
        for (uint32_t I : iss) {
            auto r = eval_mask(D, I);
            min_all = min(min_all, r.delta);
            int surp = r.szNp - r.szI;
            if (surp > best_surp || (surp == best_surp && r.szI > best_szI)) {
                best_surp = surp; best_szI = r.szI;
                best_s1 = worst_s1 = r.delta;
            } else if (surp == best_surp && r.szI == best_szI) {
                best_s1 = min(best_s1, r.delta);
                worst_s1 = max(worst_s1, r.delta);
            }
            int cov = r.szNp + r.szI;
            if (cov >= best_hcov && is_hall_out(D, I)) {
                if (cov > best_hcov) { best_hcov = cov; best_s3 = worst_s3 = r.delta; }
                else { best_s3 = min(best_s3, r.delta); worst_s3 = max(worst_s3, r.delta); }
            }
        }
        if (mode == 0) return worst_s1;
        if (mode == 1) return best_s1;
        if (mode == 2) return worst_s3;
        if (mode == 3) return best_s3;
        return min_all;
    };

    for (int r = 0; r < restarts && !ce; r++) {
        FastDigraph D(n);
        if (r % 2 == 0) {
            // Sparse Hamiltonian cycle + a few random arcs
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            int extra = rng() % (n + 1);
            for (int e = 0; e < extra; e++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || (oriented && D.has_arc(v, u))) continue;
                D.add_arc(u, v);
            }
        } else {
            // Hub-and-leaf seed: 5-cycle or P_7 core + leaves
            int h = min(7, n / 2);
            for (int i = 0; i < h; i++) D.add_arc(i, (i + 1) % h);
            for (int i = 0; i < h; i++) D.add_arc(i, (i + 2) % h);
            for (int z = h; z < n; z++) {
                int p = z % h;
                D.add_arc(p, z);
                D.add_arc(z, (p + 2) % h);
            }
        }
        if (!D.is_source_free() || !D.is_sink_free() || (req_sc && !D.is_sc())) continue;
        int cur = eval_m(D);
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
            int nxt = eval_m(G);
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
        cout << "  arcs: ";
        for (int u = 0; u < best_D.n; u++)
            for (int v = 0; v < best_D.n; v++)
                if (best_D.has_arc(u, v)) cout << u << "->" << v << " ";
        cout << "\n";
    }
}

int main() {
    for (int n : {11, 13, 15}) {
        attack_sparse(0, "worst_s1max", n, true,  false, 30, 500, 1000 + n);
        attack_sparse(1, "best_s1max",  n, true,  false, 30, 500, 2000 + n);
        attack_sparse(2, "worst_s3",    n, true,  false, 30, 500, 3000 + n);
        attack_sparse(3, "best_s3",     n, true,  false, 30, 500, 4000 + n);
        attack_sparse(4, "ALL-IS",      n, true,  false, 30, 500, 5000 + n);
        attack_sparse(4, "ALL-IS",      n, false, false, 30, 500, 6000 + n);
    }
    return 0;
}
