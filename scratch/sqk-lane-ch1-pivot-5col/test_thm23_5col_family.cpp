#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir;
    vector<int> col;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), col(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
};

bool is_bipartite_sub(const Digraph &D, u64 sub) {
    vector<int> c(D.n, -1);
    for (int i = 0; i < D.n; ++i) {
        if (!((sub >> i) & 1) || c[i] != -1) continue;
        c[i] = 0; queue<int> q; q.push(i);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u64 nb = D.undir[u] & sub;
            while (nb) {
                int v = __builtin_ctzll(nb); nb &= nb - 1;
                if (c[v] == -1) { c[v] = 1 - c[u]; q.push(v); }
                else if (c[v] == c[u]) return false;
            }
        }
    }
    return true;
}

bool has_out_kernel(const Digraph &D, u64 sub) {
    if (sub == 0) return true;
    bool found = false;
    auto dfs = [&](auto &&self, u64 cov, u64 avail) -> void {
        if (found) return;
        if (cov == sub) { found = true; return; }
        if (!avail) return;
        u64 mc = cov, t = avail;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= ((1ULL << u) | D.out[u]) & sub; }
        if (mc != sub) return;
        int u = __builtin_ctzll(avail);
        self(self, cov | (((1ULL << u) | D.out[u]) & sub), avail & ~((1ULL << u) | D.undir[u]));
        if (!found) self(self, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, sub);
    return found;
}

// Find an out-kernel of a bipartite induced subgraph D[sub] (always exists!)
u64 find_out_kernel_bip(const Digraph &D, u64 sub) {
    if (sub == 0) return 0;
    u64 ans = 0;
    bool found = false;
    auto dfs = [&](auto &&self, u64 cur, u64 cov, u64 avail) -> void {
        if (found) return;
        if (cov == sub) { ans = cur; found = true; return; }
        if (!avail) return;
        u64 mc = cov, t = avail;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= ((1ULL << u) | D.out[u]) & sub; }
        if (mc != sub) return;
        int u = __builtin_ctzll(avail);
        self(self, cur | (1ULL << u), cov | (((1ULL << u) | D.out[u]) & sub), avail & ~((1ULL << u) | D.undir[u]));
        if (!found) self(self, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, sub);
    return ans;
}

// Build the 30-QK Theorem 2.3 family on 5-colorable D:
// For each pair {i,j} (A = Ci U Cj), W = V \ N^+[A] (3-colorable),
// for each k not in {i,j}, build Q_W in Q(D[W]) covering Ck \cap W via Thm 2.3 (A_W = Ck \cap W, W_W = W \ N^+_W[A_W] bipartite!),
// then K' = out-kernel of D[A \ N^+(Q_W)], Q = Q_W U K'.
// Return (good_bip, good_ok) out of 30!
pair<int, int> eval_thm23_30(const Digraph &D) {
    int n = D.n;
    u64 all_m = (1ULL << n) - 1;
    u64 C[5] = {0, 0, 0, 0, 0};
    for (int i = 0; i < n; ++i) C[D.col[i]] |= (1ULL << i);
    int gb = 0, go = 0;
    for (int i = 0; i < 5; ++i) {
        for (int j = i + 1; j < 5; ++j) {
            u64 A = C[i] | C[j];
            u64 nplusA = A, t = A;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; nplusA |= D.out[u]; }
            u64 W = all_m & ~nplusA;
            for (int k = 0; k < 5; ++k) {
                if (k == i || k == j) continue;
                // Build Q_W in Q(D[W]) covering C[k] & W
                u64 CkW = C[k] & W;
                u64 nplusCkW = CkW; t = CkW;
                while (t) { int u = __builtin_ctzll(t); t &= t - 1; nplusCkW |= (D.out[u] & W); }
                u64 WW = W & ~nplusCkW; // bipartite!
                u64 K_WW = find_out_kernel_bip(D, WW);
                u64 outKWW = 0; t = K_WW;
                while (t) { int u = __builtin_ctzll(t); t &= t - 1; outKWW |= D.out[u]; }
                u64 QW = K_WW | (CkW & ~outKWW);
                // Now K' = out-kernel of A \ N^+(QW)
                u64 outQW = 0; t = QW;
                while (t) { int u = __builtin_ctzll(t); t &= t - 1; outQW |= D.out[u]; }
                u64 Kp = find_out_kernel_bip(D, A & ~outQW);
                u64 Q = QW | Kp;
                // Compute remainder D - N^+[Q]
                u64 cov1 = Q; t = Q;
                while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov1 |= D.out[u]; }
                u64 rem = all_m & ~cov1;
                if (is_bipartite_sub(D, rem)) gb++;
                if (has_out_kernel(D, rem)) go++;
            }
        }
    }
    return {gb, go};
}

void sa_thm23(int n, int mode, int restarts, int steps, int seed) {
    mt19937_64 rng(seed);
    int best = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.col[i] = i % 5;
        double p = 0.25 + 0.15 * (r % 3);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (D.col[i] != D.col[j] && !((D.out[j] >> i) & 1) && uniform_real_distribution<double>(0,1)(rng) < p)
                    D.add_arc(i, j);
        auto pr = eval_thm23_30(D);
        int cur = (mode == 0 ? pr.first : pr.second);
        double temp = 2.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (D.col[u] == D.col[v]) continue;
            Digraph G = D;
            if ((G.out[u] >> v) & 1) {
                G.out[u] &= ~(1ULL << v); G.inn[v] &= ~(1ULL << u);
                G.undir[u] &= ~(1ULL << v); G.undir[v] &= ~(1ULL << u);
            } else {
                if ((G.out[v] >> u) & 1) { G.out[v] &= ~(1ULL << u); G.inn[u] &= ~(1ULL << v); }
                G.add_arc(u, v);
            }
            auto npr = eval_thm23_30(G);
            int nxt = (mode == 0 ? npr.first : npr.second);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt - cur) / temp)) {
                D = G; cur = nxt;
                if (cur < best) {
                    best = cur; bestD = D;
                    if (best == 0) {
                        cout << "REFUTED Thm2.3 30-QK (" << (mode==0?"BIP":"OUTK") << ") at n=" << n << "!\n";
                        cout << "col: "; for (int i = 0; i < n; ++i) cout << bestD.col[i] << (i+1==n?"\n":",");
                        cout << "out: "; for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i+1==n?"\n":",");
                        return;
                    }
                }
            }
            temp *= 0.997;
        }
    }
    cout << "SURVIVED Thm2.3 30-QK (" << (mode==0?"BIP":"OUTK") << ") n=" << n << ": best=" << best << "/30\n";
}

int main() {
    for (int n : {12, 15, 18, 20}) {
        sa_thm23(n, 0, 20, 3000, 100 + n);
        sa_thm23(n, 1, 20, 3000, 200 + n);
    }
    return 0;
}
