#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn;
    vector<int> col;
    Digraph(int n=0) : n(n), out(n, 0), inn(n, 0), col(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }
};

bool is_bipartite_mask(int n, u64 mask, const vector<u64>& out, const vector<u64>& inn) {
    int c[64];
    fill(c, c + n, -1);
    u64 rem = mask;
    while (rem) {
        int s = __builtin_ctzll(rem);
        c[s] = 0;
        queue<int> q;
        q.push(s);
        rem &= ~(1ULL << s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u64 nb = (out[u] | inn[u]) & mask;
            while (nb) {
                int v = __builtin_ctzll(nb);
                nb &= nb - 1;
                if (c[v] == -1) {
                    c[v] = 1 - c[u];
                    rem &= ~(1ULL << v);
                    q.push(v);
                } else if (c[v] == c[u]) return false;
            }
        }
    }
    return true;
}

bool has_out_kernel(int n, u64 mask, const vector<u64>& out, const vector<u64>& inn) {
    if (mask == 0) return true;
    vector<u64> r1(n, 0), adj(n, 0);
    for (int u = 0; u < n; u++) if ((mask >> u) & 1) {
        r1[u] = ((1ULL << u) | out[u]) & mask;
        adj[u] = ((1ULL << u) | out[u] | inn[u]) & mask;
    }
    function<bool(u64, u64)> dfs = [&](u64 uncov, u64 avail) -> bool {
        if (uncov == 0) return true;
        int best_v = -1, best_deg = 1e9;
        u64 t = uncov;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            u64 doms = ((1ULL << v) | inn[v]) & avail;
            int deg = __builtin_popcountll(doms);
            if (deg == 0) return false;
            if (deg < best_deg) { best_deg = deg; best_v = v; if (deg == 1) break; }
        }
        u64 doms = ((1ULL << best_v) | inn[best_v]) & avail;
        while (doms) {
            int u = __builtin_ctzll(doms);
            doms &= doms - 1;
            if (dfs(uncov & ~r1[u], avail & ~adj[u])) return true;
        }
        return false;
    };
    return dfs(mask, mask);
}

u64 lemma1_is(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    u64 rem = (1ULL << n) - 1;
    u64 S = 0;
    while (rem) {
        double tot = 0;
        int best_v = -1;
        double best_margin = -1e18;
        u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            tot += w[v];
            u64 np = ((1ULL << v) | D.out[v]) & rem;
            u64 nm_only = (D.inn[v] & ~np) & rem;
            double wp = 0, wm = 0;
            u64 x = np; while (x) { int u = __builtin_ctzll(x); x &= x - 1; wp += w[u]; }
            x = nm_only; while (x) { int u = __builtin_ctzll(x); x &= x - 1; wm += w[u]; }
            double margin = wp - wm;
            if (margin > best_margin) { best_margin = margin; best_v = v; }
        }
        if (tot <= 1e-12) break;
        S |= (1ULL << best_v);
        rem &= ~((1ULL << best_v) | D.out[best_v] | D.inn[best_v]);
    }
    return S;
}

u64 greedy_qk(int n, u64 mask, const vector<u64>& out, const vector<u64>& inn) {
    if (!mask) return 0;
    int best_v = -1, best_d = -1;
    u64 t = mask;
    while (t) {
        int v = __builtin_ctzll(t);
        t &= t - 1;
        int d = __builtin_popcountll(((1ULL << v) | out[v]) & mask);
        if (d > best_d) { best_d = d; best_v = v; }
    }
    u64 rem = mask & ~((1ULL << best_v) | out[best_v]);
    u64 q_sub = greedy_qk(n, rem, out, inn);
    if ((q_sub & inn[best_v]) == 0) q_sub |= (1ULL << best_v);
    return q_sub;
}

int main() {
    mt19937_64 rng(42);
    cout << "=== Testing Lemma 1 Lift on Random 5/6/7-Colorable Digraphs ===\n";
    for (int kcol : {5, 6, 7}) {
        int n = 20;
        int trials = 2000;
        int l1_lift_ok = 0, l1_lift_bip = 0, l1_lift_half = 0;
        for (int tr = 0; tr < trials; tr++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.col[i] = i % kcol;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (D.col[i] == D.col[j]) continue;
                    int r = rng() % 100;
                    if (r < 35) D.add_arc(i, j);
                    else if (r < 70) D.add_arc(j, i);
                }
            vector<double> w(n, 1.0);
            u64 S = lemma1_is(D, w);
            u64 npS = S;
            for (int i = 0; i < n; i++) if ((S >> i) & 1) npS |= D.out[i];
            u64 all = (1ULL << n) - 1;
            u64 R = all & ~npS;
            u64 Qp = greedy_qk(n, R, D.out, D.inn);
            u64 npQp = 0;
            for (int i = 0; i < n; i++) if ((Qp >> i) & 1) npQp |= D.out[i];
            u64 Q = Qp | (S & ~npQp);
            u64 npQ = Q;
            for (int i = 0; i < n; i++) if ((Q >> i) & 1) npQ |= D.out[i];
            u64 RQ = all & ~npQ;
            if (__builtin_popcountll(npQ) * 2 >= n) l1_lift_half++;
            if (is_bipartite_mask(n, RQ, D.out, D.inn)) l1_lift_bip++;
            if (has_out_kernel(n, RQ, D.out, D.inn)) l1_lift_ok++;
        }
        cout << kcol << "-col (n=" << n << ", " << trials << " trials): "
             << "L1-lift |N^+[Q]|>=n/2: " << l1_lift_half << "/" << trials
             << ", R(Q) bip: " << l1_lift_bip << "/" << trials
             << ", R(Q) out-kernel: " << l1_lift_ok << "/" << trials << "\n";
    }

    cout << "\n=== Testing Weighted Lemma 1 Lift: does w(N^+[Q]) >= w(V)/2 fail? ===\n";
    int n = 7;
    int fails_w = 0;
    for (int tr = 0; tr < 5000; tr++) {
        Digraph D(n);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int r = rng() % 100;
                if (r < 35) D.add_arc(i, j);
                else if (r < 70) D.add_arc(j, i);
            }
        vector<double> w(n);
        double W = 0;
        for (int i = 0; i < n; i++) { w[i] = (rng() % 100) + 1; W += w[i]; }
        u64 S = lemma1_is(D, w);
        u64 npS = S;
        for (int i = 0; i < n; i++) if ((S >> i) & 1) npS |= D.out[i];
        u64 all = (1ULL << n) - 1;
        u64 R = all & ~npS;
        u64 Qp = greedy_qk(n, R, D.out, D.inn);
        u64 npQp = 0;
        for (int i = 0; i < n; i++) if ((Qp >> i) & 1) npQp |= D.out[i];
        u64 Q = Qp | (S & ~npQp);
        u64 npQ = Q;
        for (int i = 0; i < n; i++) if ((Q >> i) & 1) npQ |= D.out[i];
        double wQ = 0;
        for (int i = 0; i < n; i++) if ((npQ >> i) & 1) wQ += w[i];
        if (wQ < W / 2.0 - 1e-9) fails_w++;
    }
    cout << "Weighted L1-lift w(N^+[Q]) < w(V)/2 fails (n=7, 5000 trials): " << fails_w << "\n";
    return 0;
}
