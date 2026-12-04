#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

int best_t1(const Digraph& D) {
    int n = D.n, b = -1e9;
    uint64_t full = (1ULL << n) - 1;
    for (int v = 0; v < n; ++v) {
        uint64_t NX = (1ULL << v) | D.out[v];
        uint64_t rem = full & ~NX, S = 0, NpS = 0;
        while (rem) {
            int s = __builtin_ctzll(rem); rem &= rem - 1;
            if ((D.in[s] & ~NX) == 0) { S |= (1ULL << s); NpS |= D.out[s]; }
        }
        int a1 = ((NpS >> v) & 1ULL) ? 0 : 1;
        int m = __builtin_popcountll(NX | S | NpS) - 2 * (__builtin_popcountll(S) + a1);
        b = max(b, m);
    }
    return b;
}

uint64_t dag_out_kernel(const Digraph& D, uint64_t M) {
    uint64_t K = 0, rem = M;
    while (rem) {
        uint64_t srcs = 0, t = rem;
        while (t) {
            int u = __builtin_ctzll(t); t &= t - 1;
            if ((D.in[u] & rem) == 0) srcs |= (1ULL << u);
        }
        K |= srcs;
        uint64_t del = srcs;
        t = srcs;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; del |= D.out[u]; }
        rem &= ~del;
    }
    return K;
}

bool is_qk(const Digraph& D, uint64_t Q) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1, cov1 = Q, t = Q;
    while (t) {
        int u = __builtin_ctzll(t); t &= t - 1;
        if (D.out[u] & Q) return false;
        cov1 |= D.out[u];
    }
    uint64_t cov2 = cov1;
    t = cov1;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov2 |= D.out[u]; }
    return cov2 == full;
}

int main() {
    mt19937 rng(2026);
    // 1. Test delta^+ >= 2, Delta^- <= 4 (allowing d^- = 1!) under Clow t=1
    int global_min_dp2 = 1e9;
    for (int n : {12, 16, 20, 24}) {
        int min_n = 1e9;
        for (int rep = 0; rep < 25; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) { D.add_arc(i, (i+1)%n); D.add_arc(i, (i+2)%n); }
            int cur = best_t1(D);
            min_n = min(min_n, cur);
            double temp = 1.0;
            for (int st = 0; st < 2000; ++st) {
                temp *= 0.998;
                int mv = rng() % 3, u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D; bool ch = false;
                if (mv == 0 && !cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 4) { cand.add_arc(u, v); ch = true; }
                else if (mv == 1 && cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 2 && __builtin_popcountll(cand.in[v]) > 1) { cand.rem_arc(u, v); ch = true; }
                else if (mv == 2 && cand.has_arc(u, v) && __builtin_popcountll(cand.in[v]) > 1) {
                    int w = rng() % n;
                    if (w != u && w != v && !cand.has_arc(u, w) && !cand.has_arc(w, u) && __builtin_popcountll(cand.in[w]) < 4) {
                        cand.rem_arc(u, v); cand.add_arc(u, w); ch = true;
                    }
                }
                if (!ch) continue;
                int nxt = best_t1(cand);
                if (nxt <= cur || exp(-(nxt - cur) / max(temp, 1e-3)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt; min_n = min(min_n, cur);
                }
            }
        }
        cout << "delta^+>=2, Delta^-<=4 (d->=1), n=" << n << ": min best_t1 = " << min_n << "\n";
        global_min_dp2 = min(global_min_dp2, min_n);
    }
    cout << "Overall min best_t1 (delta^+>=2) = " << global_min_dp2 << "\n\n";

    // 2. Test 2-step OKP 1-Cover construction on 2,000 random 2-acyclic source-free digraphs
    int tot = 0, fail_q2_qk = 0, fail_both = 0;
    for (int tr = 0; tr < 3000; ++tr) {
        int n = 6 + (tr % 10);
        int k = 1 + rng() % (n - 1);
        Digraph D(n);
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j) if (rng() % 2) D.add_arc(i, j);
        for (int i = k; i < n; ++i)
            for (int j = i + 1; j < n; ++j) if (rng() % 2) D.add_arc(i, j);
        for (int i = 0; i < k; ++i)
            for (int j = k; j < n; ++j) {
                int r = rng() % 3;
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
            }
        bool sf = true;
        for (int v = 0; v < n; ++v) if (D.in[v] == 0) sf = false;
        if (!sf) continue;
        uint64_t A1 = (1ULL << k) - 1;
        uint64_t A2 = ((1ULL << n) - 1) ^ A1;
        auto try_order = [&](uint64_t C1, uint64_t C2) -> bool {
            uint64_t full = (1ULL << n) - 1;
            // Step 1: Q1 1-covers C1
            uint64_t NpC1 = C1;
            for (int u = 0; u < n; ++u) if ((C1 >> u) & 1ULL) NpC1 |= D.out[u];
            uint64_t W1 = full & ~NpC1;
            uint64_t QW1 = dag_out_kernel(D, W1);
            uint64_t NpQW1 = 0;
            for (int u = 0; u < n; ++u) if ((QW1 >> u) & 1ULL) NpQW1 |= D.out[u];
            uint64_t K1 = dag_out_kernel(D, C1 & ~NpQW1);
            uint64_t Q1 = QW1 | K1;
            // Step 2: in H = D - Q1, Q2 1-covers C2 \ Q1
            uint64_t VH = full & ~Q1;
            uint64_t C2p = C2 & VH;
            uint64_t NpC2p = C2p;
            for (int u = 0; u < n; ++u) if ((C2p >> u) & 1ULL) NpC2p |= (D.out[u] & VH);
            uint64_t W2 = VH & ~NpC2p;
            uint64_t QW2 = dag_out_kernel(D, W2);
            uint64_t NpQW2 = 0;
            for (int u = 0; u < n; ++u) if ((QW2 >> u) & 1ULL) NpQW2 |= (D.out[u] & VH);
            uint64_t K2 = dag_out_kernel(D, C2p & ~NpQW2);
            uint64_t Q2 = QW2 | K2;
            return is_qk(D, Q1) && is_qk(D, Q2) && ((Q1 & Q2) == 0);
        };
        tot++;
        bool ok1 = try_order(A1, A2);
        bool ok2 = try_order(A2, A1);
        if (!ok1) fail_q2_qk++;
        if (!ok1 && !ok2) fail_both++;
    }
    cout << "2-step OKP 1-Cover on " << tot << " random 2-acyclic sf digraphs: "
         << "fail(A1->A2)=" << fail_q2_qk << ", fail(BOTH orders)=" << fail_both << "\n";
    return 0;
}
