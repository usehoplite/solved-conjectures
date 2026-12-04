#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct KPartite {
    int n, k, m; // n = k * m
    vector<u64> out, inn, undir;
    vector<int> col;
    KPartite(int k_, int m_) : n(k_ * m_), k(k_), m(m_), out(n, 0), inn(n, 0), undir(n, 0), col(n, 0) {
        for (int i = 0; i < n; ++i) col[i] = i / m;
    }
    void set_arc(int u, int v) {
        // Oriented: set u -> v and clear v -> u
        out[u] |= (1ULL << v); inn[v] |= (1ULL << u);
        out[v] &= ~(1ULL << u); inn[u] &= ~(1ULL << v);
        undir[u] |= (1ULL << v); undir[v] |= (1ULL << u);
    }
    void flip_arc(int u, int v) {
        if ((out[u] >> v) & 1) set_arc(v, u);
        else set_arc(u, v);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (inn[i] == 0) return false;
        return true;
    }
};

bool is_bipartite_sub(const KPartite &D, u64 sub) {
    // Since D is complete k-partite, D[sub] is bipartite iff sub hits at most 2 color classes!
    int cmask = 0;
    u64 t = sub;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; cmask |= (1 << D.col[u]); }
    return __builtin_popcount(cmask) <= 2;
}

// For complete k-partite digraph, an out-kernel of D[sub] MUST be a subset of a SINGLE color class!
bool has_out_kernel_kpartite(const KPartite &D, u64 sub) {
    if (sub == 0) return true;
    for (int c = 0; c < D.k; ++c) {
        u64 sc = sub & (((1ULL << D.m) - 1) << (c * D.m));
        if (!sc) continue;
        // Since sc is an independent set, any out-kernel inside C_c MUST be ALL of sc (otherwise vertices in sc \ K aren't 1-dominated by K!)
        // Check if sc 1-dominates all of sub!
        u64 cov = sc, t = sc;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov |= D.out[u]; }
        if ((cov & sub) == sub) return true;
    }
    return false;
}

// Return (good_bip, good_ok, total_qks)
tuple<int, int, int> eval_5partite(const KPartite &D) {
    int n = D.n;
    u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> r2(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
    }
    int good_bip = 0, good_ok = 0, total = 0;
    for (int c = 0; c < D.k; ++c) {
        int base = c * D.m;
        for (int mask = 1; mask < (1 << D.m); ++mask) {
            u64 Q = 0, cov2 = 0, cov1 = 0;
            for (int j = 0; j < D.m; ++j) {
                if ((mask >> j) & 1) {
                    int u = base + j;
                    Q |= (1ULL << u);
                    cov2 |= r2[u];
                    cov1 |= (1ULL << u) | D.out[u];
                }
            }
            if (cov2 != all_m) continue;
            total++;
            u64 rem = all_m & ~cov1;
            if (is_bipartite_sub(D, rem)) good_bip++;
            if (has_out_kernel_kpartite(D, rem)) good_ok++;
        }
    }
    return {good_bip, good_ok, total};
}

void run_sa(int m, int mode, int restarts, int steps, int seed) {
    // mode 0: target Bipartite Remainder; mode 1: target Out-Kernel Remainder
    mt19937_64 rng(seed);
    int best = 1e9;
    KPartite bestD(5, m);
    for (int r = 0; r < restarts; ++r) {
        KPartite D(5, m);
        for (int i = 0; i < D.n; ++i)
            for (int j = i + 1; j < D.n; ++j)
                if (D.col[i] != D.col[j]) {
                    if (rng() & 1) D.set_arc(i, j);
                    else D.set_arc(j, i);
                }
        auto [gb, go, tot] = eval_5partite(D);
        int cur = (mode == 0 ? gb : go);
        double temp = 2.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % D.n, v = rng() % D.n;
            if (D.col[u] == D.col[v]) continue;
            D.flip_arc(u, v);
            auto [ngb, ngo, ntot] = eval_5partite(D);
            int nxt = (mode == 0 ? ngb : ngo);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt - cur) / temp)) {
                cur = nxt;
                if (cur < best) {
                    best = cur;
                    bestD = D;
                    if (best == 0) {
                        cout << "!!! REFUTED 5-PARTITE " << (mode == 0 ? "BIPARTITE" : "OUT-KERNEL")
                             << " REMAINDER at m=" << m << " (n=" << D.n << ", sf=" << D.is_source_free()
                             << ", #QKs=" << ntot << ", gb=" << ngb << ", go=" << ngo << ") !!!\n";
                        cout << "out: ";
                        for (int i = 0; i < D.n; ++i) cout << bestD.out[i] << (i+1==D.n?"\n":",");
                        return;
                    }
                }
            } else {
                D.flip_arc(u, v);
            }
            temp *= 0.998;
        }
    }
    cout << "5-partite m=" << m << " (n=" << 5*m << ") mode=" << (mode==0?"BIP":"OUTK")
         << ": best=" << best << "\n";
}

int main() {
    for (int m : {2, 3, 4, 5, 6}) {
        run_sa(m, 0, 20, 4000, 100 + m);
        run_sa(m, 1, 20, 4000, 200 + m);
    }
    return 0;
}
