#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    void toggle_arc(int u, int v) { if (u != v) { out[u] ^= (1ULL << v); in[v] ^= (1ULL << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_sc() const {
        auto reach = [&](const vector<u64>& adj) {
            u64 vis = 1ULL, q = 1ULL;
            while (q) { int u = __builtin_ctzll(q); q &= q - 1; u64 nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
            return vis == ((1ULL << n) - 1ULL);
        };
        return reach(out) && reach(in);
    }
    bool is_sf_mask(u64 mask) const {
        u64 tmp = mask;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((in[v] & mask) == 0) return false; }
        return true;
    }
    bool is_qk(u64 Q) const {
        for (int u = 0; u < n; u++) if (((Q >> u) & 1ULL) && (out[u] & Q)) return false;
        u64 r1 = Q;
        for (int u = 0; u < n; u++) if ((Q >> u) & 1ULL) r1 |= out[u];
        u64 r2 = r1;
        for (int u = 0; u < n; u++) if ((r1 >> u) & 1ULL) r2 |= out[u];
        return r2 == ((1ULL << n) - 1ULL);
    }
};

// TRUE Case-1 (Lane 129 Thm 2): exists 3-acyclic (A1, A2, A3) with H = A1 u A2 sf AND A3 <= N^+(H)!
bool has_true_case1(const Digraph& D) {
    int n = D.n, N = 1 << n;
    vector<uint8_t> acyc(N, 0);
    acyc[0] = 1;
    for (int m = 1; m < N; m++) {
        for (int v = 0; v < n; v++)
            if (((m >> v) & 1) && (D.in[v] & m) == 0 && acyc[m ^ (1 << v)]) { acyc[m] = 1; break; }
    }
    int all = N - 1;
    for (int a3 = 0; a3 < N; a3++) {
        if (!acyc[a3]) continue;
        int H = all ^ a3;
        if (H == 0 || !D.is_sf_mask(H)) continue;
        // Check A3 <= N^+(H)
        bool ok_np = true;
        for (int v = 0; v < n; v++) {
            if (((a3 >> v) & 1) && (D.in[v] & H) == 0) { ok_np = false; break; }
        }
        if (!ok_np) continue;
        for (int a1 = H; ; a1 = (a1 - 1) & H) {
            if (acyc[a1] && acyc[H ^ a1]) return true;
            if (a1 == 0) break;
        }
    }
    return false;
}

// Also check: does EVERY min-|A3| partition have H not source-free?
pair<int, int> min_a3_stats(const Digraph& D) {
    int n = D.n, N = 1 << n;
    vector<uint8_t> acyc(N, 0);
    acyc[0] = 1;
    for (int m = 1; m < N; m++)
        for (int v = 0; v < n; v++)
            if (((m >> v) & 1) && (D.in[v] & m) == 0 && acyc[m ^ (1 << v)]) { acyc[m] = 1; break; }
    int all = N - 1;
    int min_a3 = 999, sf_at_min = 0;
    for (int a3 = 0; a3 < N; a3++) {
        if (!acyc[a3]) continue;
        int sz = __builtin_popcount(a3);
        if (sz > min_a3) continue;
        int H = all ^ a3;
        bool two_ac = false;
        for (int a1 = H; ; a1 = (a1 - 1) & H) {
            if (acyc[a1] && acyc[H ^ a1]) { two_ac = true; break; }
            if (a1 == 0) break;
        }
        if (!two_ac) continue;
        if (sz < min_a3) { min_a3 = sz; sf_at_min = 0; }
        if (D.is_sf_mask(H)) sf_at_min++;
    }
    return {min_a3, sf_at_min};
}

int main() {
    // Check P7^ori_exact(m=1..7, n=9..15) for TRUE Case-1!
    for (int m = 1; m <= 7; m++) {
        int n = 8 + m, hub = 7 + m;
        Digraph G(n);
        for (int i = 0; i < 7; i++)
            for (int d : {1, 2, 4}) G.add_arc(i, (i + d) % 7);
        for (int i = 0; i < m; i++) {
            G.add_arc(i, 7 + i);
            G.add_arc(7 + i, hub);
        }
        G.add_arc(hub, 0);
        auto [ma3, sfmin] = min_a3_stats(G);
        bool tc1 = has_true_case1(G);
        cout << "P7^ori_exact(m=" << m << ", n=" << n << "): min|A3|=" << ma3
             << " sf_at_min=" << sfmin << " true_case1=" << tc1 << "\n";
    }
    // Also test P7 + m leaves + hub with ALL subsets of size m = 3..6!
    for (int m = 3; m <= 6; m++) {
        int no_tc1 = 0;
        for (int sub = 0; sub < (1 << 7); sub++) {
            if (__builtin_popcount(sub) != m) continue;
            int n = 8 + m, hub = 7 + m;
            Digraph G(n);
            for (int i = 0; i < 7; i++)
                for (int d : {1, 2, 4}) G.add_arc(i, (i + d) % 7);
            int idx = 7;
            for (int i = 0; i < 7; i++) if ((sub >> i) & 1) {
                G.add_arc(i, idx); G.add_arc(idx, hub); idx++;
            }
            G.add_arc(hub, 0);
            if (!has_true_case1(G)) no_tc1++;
        }
        cout << "m=" << m << " (n=" << 8 + m << "): no_true_case1_subsets=" << no_tc1 << "\n";
    }
    return 0;
}
