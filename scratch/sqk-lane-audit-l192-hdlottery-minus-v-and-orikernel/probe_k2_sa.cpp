#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

bool is_source_free(const Digraph& D) {
    for (int i = 0; i < D.n; i++) if (D.in[i] == 0) return false;
    return true;
}

bool has_kernel(const Digraph& D, int k) {
    uint32_t K = (1u << k) - 1;
    for (int i = 0; i < k; i++) if (D.out[i] & K) return false;
    uint32_t cov = K;
    for (int i = 0; i < k; i++) cov |= D.out[i];
    return cov == ((1u << D.n) - 1);
}

int count_qks_disjoint_from_K(const Digraph& D, int k, int& hit_A_cnt) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    uint32_t Amask = D.in[0] | D.in[1];
    uint32_t npp[16];
    for (int u = 0; u < n; u++) {
        uint32_t s = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) { int w = __builtin_ctz(m); m &= m - 1; s |= D.out[w]; }
        npp[u] = s;
    }
    int cnt = 0;
    hit_A_cnt = 0;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid, uint32_t cov2) {
        if (cnt > 200) return;
        if (cov2 == full) {
            cnt++;
            if (cur & Amask) hit_A_cnt++;
        }
        if (idx == n) return;
        uint32_t rem = cov2;
        for (int i = idx; i < n; i++) if (!(forbid & (1u << i))) rem |= npp[i];
        if (rem != full) return;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) {
                dfs(i + 1, cur | (1u << i), forbid | (1u << i) | D.out[i] | D.in[i], cov2 | npp[i]);
            }
        }
    };
    dfs(k, 0, 0, 0);
    return cnt;
}

int main() {
    mt19937 rng(314159);
    auto t0 = chrono::steady_clock::now();
    int total = 0, no_hit_A = 0, min_cnt = 999999;

    for (int round = 0; round < 50000; round++) {
        if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() > 15.0) break;
        int n = 6 + (round % 9); // n = 6..14
        Digraph D; D.n = n;
        memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
        auto add_e = [&](int u, int v) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); };
        // Keep A1 = {2}, A2 = {3}, 2->3 initially!
        add_e(2, 0); add_e(1, 2);
        add_e(3, 1); add_e(0, 3);
        add_e(2, 3);
        for (int r = 4; r < n; r++) {
            int c = rng() % 3;
            if (c == 0) add_e(0, r);
            else if (c == 1) add_e(1, r);
            else { add_e(0, r); add_e(1, r); }
        }
        for (int u = 2; u < n; u++) for (int v = u + 1; v < n; v++) {
            if ((D.out[u] & (1u << v)) || (D.out[v] & (1u << u))) continue;
            if ((rng() % 100) < 60) { if (rng() & 1) add_e(u, v); else add_e(v, u); }
        }
        if (!is_source_free(D) || !has_kernel(D, 2)) continue;
        int hA = 0;
        int cur = count_qks_disjoint_from_K(D, 2, hA);
        total++;
        if (cur < min_cnt) { min_cnt = cur; cout << "[round " << round << " n=" << n << "] min disj QKs = " << min_cnt << " (hit_A=" << hA << ")\n" << flush; }
        if (hA == 0) no_hit_A++;
        if (cur == 0) {
            cout << "FOUND |K|=2 CE!! n=" << n << "\nEdges: [";
            bool first = true;
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) {
                if (!first) cout << ", ";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
            cout << "]\n";
            return 0;
        }
        // SA to minimize cur
        for (int step = 0; step < 60; step++) {
            Digraph D2 = D;
            int u = 2 + rng() % (n - 2), v = 2 + rng() % (n - 2);
            if (u == v) continue;
            if (D2.out[u] & (1u << v)) {
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            } else {
                if (D2.out[v] & (1u << u)) {
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                }
                D2.out[u] |= (1u << v); D2.in[v] |= (1u << u);
            }
            if (!is_source_free(D2) || !has_kernel(D2, 2)) continue;
            int hA2 = 0;
            int nxt = count_qks_disjoint_from_K(D2, 2, hA2);
            total++;
            if (nxt < min_cnt) { min_cnt = nxt; cout << "[SA round " << round << " n=" << n << "] min disj QKs = " << min_cnt << " (hit_A=" << hA2 << ")\n" << flush; }
            if (hA2 == 0) no_hit_A++;
            if (nxt == 0) {
                cout << "FOUND |K|=2 CE (SA)!! n=" << n << "\nEdges: [";
                bool first = true;
                for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (D2.out[i] & (1u << j)) {
                    if (!first) cout << ", ";
                    cout << "(" << i << "," << j << ")";
                    first = false;
                }
                cout << "]\n";
                return 0;
            }
            if (nxt <= cur || (rng() % 100) < 10) { D = D2; cur = nxt; }
        }
    }
    cout << "Done |K|=2 SA: total=" << total << " min_cnt=" << min_cnt << " no_hit_A=" << no_hit_A << "\n";
    return 0;
}
