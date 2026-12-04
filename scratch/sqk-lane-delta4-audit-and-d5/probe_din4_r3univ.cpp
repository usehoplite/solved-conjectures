#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (!in[i]) return false;
        return true;
    }
    int max_dout() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_out(i));
        return m;
    }
    int max_din() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_in(i));
        return m;
    }
};

int eval_t1_margin(const Digraph& D, int v, int* out_delta = nullptr) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    int s_cnt = __builtin_popcountll(S);
    if (out_delta) *out_delta = s_cnt - D.d_out(v);
    return __builtin_popcountll(U) - 2 * (s_cnt + a1);
}

int eval_peel_t1(const Digraph& D, int v) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    int q_cnt = __builtin_popcountll(S) + a1;
    uint64_t H = all & ~U;
    while (H) {
        int src = -1;
        for (uint64_t m = H; m; m &= m - 1) {
            int w = __builtin_ctzll(m);
            if ((D.in[w] & H) == 0) { src = w; break; }
        }
        if (src == -1) break;
        uint64_t outH = D.out[src] & H;
        if (outH == 0) H &= ~(1ULL << src);
        else { q_cnt++; H &= ~((1ULL << src) | outH); }
    }
    return (D.n - __builtin_popcountll(H)) - 2 * q_cnt;
}

int eval_general_X_margin(const Digraph& D, uint64_t X) {
    uint64_t np = X;
    for (uint64_t m = X; m; m &= m - 1) np |= D.out[__builtin_ctzll(m)];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;

    vector<int> xv;
    for (uint64_t m = X; m; m &= m - 1) xv.push_back(__builtin_ctzll(m));
    int k = xv.size();
    int best_a = 999;
    for (int mask = 0; mask < (1 << k); mask++) {
        uint64_t A = 0;
        bool ok = true;
        for (int i = 0; i < k; i++) {
            if ((mask >> i) & 1) {
                if ((nS >> xv[i]) & 1ULL) { ok = false; break; }
                A |= (1ULL << xv[i]);
            }
        }
        if (!ok) continue;
        for (uint64_t m = A; m; m &= m - 1) if (D.out[__builtin_ctzll(m)] & A) { ok = false; break; }
        if (!ok) continue;
        uint64_t Q0 = A | S;
        uint64_t nQ0 = 0;
        for (uint64_t m = Q0; m; m &= m - 1) nQ0 |= D.out[__builtin_ctzll(m)];
        uint64_t n2Q0 = 0;
        for (uint64_t m = nQ0; m; m &= m - 1) n2Q0 |= D.out[__builtin_ctzll(m)];
        if ((np & ~(Q0 | nQ0 | n2Q0)) == 0) best_a = min(best_a, __builtin_popcount(mask));
    }
    if (best_a == 999) return -999;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + best_a);
}

Digraph build_ck_im_partner(int k, int m, int p) {
    int base = k * m;
    int n = base * (1 + p);
    Digraph D(n);
    for (int b = 0; b < k; b++) {
        int nb = (b + 1) % k;
        for (int i = 0; i < m; i++) {
            int u = b * m + i;
            for (int j = 0; j < m; j++) D.add_arc(u, nb * m + j);
            for (int r = 0; r < p; r++) {
                int lf = base + u * p + r;
                D.add_arc(u, lf);
                D.add_arc(lf, b * m + (i + 1) % m);
            }
        }
    }
    return D;
}

// Build oriented Delta^- <= 4 with a hub of high d^+ >= 5 (by adding extra sinks or leaves to C_3[I_2]+2p!)
Digraph build_c3i2_plus_extra_sinks() {
    // Start with C_3[I_2]+2p (n=18, D+=D-=4), add 1 sink to EACH of the 6 hubs (n=24, D+=5, D-=4!)
    Digraph base = build_ck_im_partner(3, 2, 2);
    Digraph D(24);
    for (int u = 0; u < 18; u++)
        for (int v = 0; v < 18; v++)
            if (base.has_arc(u, v)) D.add_arc(u, v);
    for (int u = 0; u < 6; u++) D.add_arc(u, 18 + u);
    return D;
}

int main() {
    // 1. Check C_6[I_3]+2p (n=54, D+=D-=5)
    {
        Digraph D = build_ck_im_partner(6, 3, 2);
        int mx_t1 = -999, mn_d = 999, mx_p1 = -999, mx_t2a = -999, mx_p3 = -999;
        for (int v = 0; v < D.n; v++) {
            int d = 0;
            mx_t1 = max(mx_t1, eval_t1_margin(D, v, &d));
            mn_d = min(mn_d, d);
            mx_p1 = max(mx_p1, eval_peel_t1(D, v));
            for (uint64_t m1 = D.out[v]; m1; m1 &= m1 - 1) {
                int x1 = __builtin_ctzll(m1);
                mx_t2a = max(mx_t2a, eval_general_X_margin(D, (1ULL << v) | (1ULL << x1)));
                for (uint64_t m2 = D.out[x1]; m2; m2 &= m2 - 1) {
                    int x2 = __builtin_ctzll(m2);
                    if (x2 != v) mx_p3 = max(mx_p3, eval_general_X_margin(D, (1ULL << v) | (1ULL << x1) | (1ULL << x2)));
                }
            }
        }
        cout << "C6[I3]+2p (n=" << D.n << ", D+=" << D.max_dout() << ", D-=" << D.max_din()
             << "): Delta*=" << mn_d << " t1=" << mx_t1 << " peel1=" << mx_p1
             << " t2_arc=" << mx_t2a << " P3=" << mx_p3 << "\n";
    }

    // 2. Check C_3[I_2]+2p + 1 sink per hub (n=24, oriented, D+=5, D-=4!)
    {
        Digraph D = build_c3i2_plus_extra_sinks();
        int mx_t1 = -999, mn_dW = 999, mx_p1 = -999, mx_t2a = -999;
        for (int v = 0; v < D.n; v++) {
            int d = 0;
            mx_t1 = max(mx_t1, eval_t1_margin(D, v, &d));
            if (D.d_out(v) > 0) mn_dW = min(mn_dW, d);
            mx_p1 = max(mx_p1, eval_peel_t1(D, v));
            for (uint64_t m1 = D.out[v]; m1; m1 &= m1 - 1) {
                int x1 = __builtin_ctzll(m1);
                mx_t2a = max(mx_t2a, eval_general_X_margin(D, (1ULL << v) | (1ULL << x1)));
            }
        }
        cout << "C3[I2]+2p+1sink/hub (n=" << D.n << ", D+=" << D.max_dout() << ", D-=" << D.max_din()
             << "): Delta*W=" << mn_dW << " t1=" << mx_t1 << " peel1=" << mx_p1 << " t2_arc=" << mx_t2a << "\n";
    }

    // 3. Check C_3[I_2]+2p + 2 sinks per hub (n=30, oriented, D+=6, D-=4!)
    {
        Digraph base = build_ck_im_partner(3, 2, 2);
        Digraph D(30);
        for (int u = 0; u < 18; u++)
            for (int v = 0; v < 18; v++)
                if (base.has_arc(u, v)) D.add_arc(u, v);
        for (int u = 0; u < 6; u++) { D.add_arc(u, 18 + 2*u); D.add_arc(u, 18 + 2*u + 1); }
        int mx_t1 = -999, mn_dW = 999, mx_p1 = -999, mx_t2a = -999;
        for (int v = 0; v < D.n; v++) {
            int d = 0;
            mx_t1 = max(mx_t1, eval_t1_margin(D, v, &d));
            if (D.d_out(v) > 0) mn_dW = min(mn_dW, d);
            mx_p1 = max(mx_p1, eval_peel_t1(D, v));
            for (uint64_t m1 = D.out[v]; m1; m1 &= m1 - 1) {
                int x1 = __builtin_ctzll(m1);
                mx_t2a = max(mx_t2a, eval_general_X_margin(D, (1ULL << v) | (1ULL << x1)));
            }
        }
        cout << "C3[I2]+2p+2sinks/hub (n=" << D.n << ", D+=" << D.max_dout() << ", D-=" << D.max_din()
             << "): Delta*W=" << mn_dW << " t1=" << mx_t1 << " peel1=" << mx_p1 << " t2_arc=" << mx_t2a << "\n";
    }
    return 0;
}
