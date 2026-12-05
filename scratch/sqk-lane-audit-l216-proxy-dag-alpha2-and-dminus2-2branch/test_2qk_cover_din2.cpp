#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    auto bfs = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1;
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t m = adj[u] & ~vis;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                vis |= (1u << v); q.push(v);
            }
        }
        return vis == ((1u << n) - 1);
    };
    return bfs(D.out) && bfs(D.in);
}

// Return number of 2-QK covers (disjoint Q0, Q1 in Q(D) with N^+[Q0] U N^+[Q1] = V)
// Cap early if stop_at_one is true
int count_2qk_covers(const Digraph& D, bool stop_at_one = false) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<pair<uint32_t, uint32_t>> qks; // (Q, N^+[Q])
    function<void(int, uint32_t, uint32_t)> dfs = [&](int start, uint32_t Q, uint32_t cov) {
        if (Q) {
            // Check Q 2-reaches V
            uint32_t r2 = cov;
            uint32_t t = cov;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; r2 |= D.out[u]; }
            if (r2 == full) qks.push_back({Q, cov});
        }
        for (int u = start; u < n; u++) {
            if ((D.out[u] & Q) || (D.in[u] & Q)) continue;
            dfs(u + 1, Q | (1u << u), cov | (1u << u) | D.out[u]);
        }
    };
    dfs(0, 0, 0);
    int cnt = 0;
    for (size_t i = 0; i < qks.size(); i++) {
        for (size_t j = i + 1; j < qks.size(); j++) {
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                cnt++;
                if (stop_at_one) return cnt;
            }
        }
    }
    return cnt;
}

Digraph gen_random_din2_sc(int n, bool oriented, mt19937& rng) {
    while (true) {
        Digraph D; D.n = n; D.out.assign(n, 0); D.in.assign(n, 0);
        bool ok = true;
        for (int v = 0; v < n; v++) {
            vector<int> cand;
            for (int u = 0; u < n; u++) {
                if (u == v) continue;
                if (oriented && ((D.out[v] >> u) & 1)) continue;
                cand.push_back(u);
            }
            int deg = (rng() % 5 == 0 ? 1 : 2);
            if ((int)cand.size() < deg) { ok = false; break; }
            shuffle(cand.begin(), cand.end(), rng);
            for (int k = 0; k < deg; k++) {
                int u = cand[k];
                D.in[v] |= (1u << u);
                D.out[u] |= (1u << v);
            }
        }
        if (ok && is_sc(D)) return D;
    }
}

int main() {
    mt19937 rng(123456);
    // 1. Test ALL 2-regular circulants n = 5..16
    int circ_tot = 0, circ_esc = 0;
    for (int n = 5; n <= 16; n++) {
        for (int a = 1; a < n; a++) {
            for (int b = a + 1; b < n; b++) {
                Digraph D; D.n = n; D.out.assign(n, 0); D.in.assign(n, 0);
                for (int i = 0; i < n; i++) {
                    int u1 = (i + a) % n, u2 = (i + b) % n;
                    D.out[i] |= (1u << u1) | (1u << u2);
                    D.in[u1] |= (1u << i);
                    D.in[u2] |= (1u << i);
                }
                if (!is_sc(D)) continue;
                circ_tot++;
                if (count_2qk_covers(D, true) == 0) {
                    circ_esc++;
                    cout << "CIRCULANT 2-QK ESCAPER: n=" << n << " steps=(" << a << "," << b << ")\n";
                }
            }
        }
    }
    cout << "Circulants (n=5..16): " << circ_esc << "/" << circ_tot << " escapers of 2-QK cover\n";

    // 2. SA search trying to minimize count_2qk_covers on Delta^-<=2 SC (n=6..11, oriented & general)
    for (int oriented : {1, 0}) {
        for (int n = 6; n <= 11; n++) {
            int esc = 0, min_cnt = 1e9;
            int restarts = (n <= 9 ? 40 : 15);
            int steps = (n <= 9 ? 200 : 100);
            for (int r = 0; r < restarts; r++) {
                Digraph D = gen_random_din2_sc(n, oriented, rng);
                int cur = count_2qk_covers(D, false);
                if (cur < min_cnt) min_cnt = cur;
                if (cur == 0) { esc++; cout << "FOUND ESCAPER (ori=" << oriented << ", n=" << n << ")!\n"; break; }
                for (int s = 0; s < steps; s++) {
                    Digraph D2 = D;
                    int v = rng() % n;
                    // Mutate in-neighbors of v (keep 1 <= d^-(v) <= 2)
                    int op = rng() % 3;
                    int d = __builtin_popcount(D2.in[v]);
                    if (op == 0 && d == 2) {
                        // remove one in-neighbor
                        int idx = rng() % 2;
                        uint32_t m = D2.in[v];
                        int u = __builtin_ctz(m);
                        if (idx == 1) { m &= m - 1; u = __builtin_ctz(m); }
                        D2.in[v] &= ~(1u << u);
                        D2.out[u] &= ~(1u << v);
                    } else if (op == 1 && d == 1) {
                        int u = rng() % n;
                        if (u == v || ((D2.in[v] >> u) & 1)) continue;
                        if (oriented && ((D2.out[v] >> u) & 1)) continue;
                        D2.in[v] |= (1u << u);
                        D2.out[u] |= (1u << v);
                    } else {
                        // swap one in-neighbor
                        uint32_t m = D2.in[v];
                        int idx = rng() % d;
                        int u_old = __builtin_ctz(m);
                        if (idx == 1) { m &= m - 1; u_old = __builtin_ctz(m); }
                        int u_new = rng() % n;
                        if (u_new == v || ((D2.in[v] >> u_new) & 1)) continue;
                        if (oriented && ((D2.out[v] >> u_new) & 1)) continue;
                        D2.in[v] = (D2.in[v] & ~(1u << u_old)) | (1u << u_new);
                        D2.out[u_old] &= ~(1u << v);
                        D2.out[u_new] |= (1u << v);
                    }
                    if (!is_sc(D2)) continue;
                    int nxt = count_2qk_covers(D2, false);
                    if (nxt <= cur || (rng() % 100 < 5)) {
                        D = D2; cur = nxt;
                        if (cur < min_cnt) min_cnt = cur;
                        if (cur == 0) {
                            esc++;
                            cout << "SA FOUND 2-QK ESCAPER (ori=" << oriented << ", n=" << n << ")!\n";
                            for (int i = 0; i < n; i++) {
                                cout << "  " << i << ": [";
                                for (int j = 0; j < n; j++) if ((D.out[i] >> j) & 1) cout << j << ",";
                                cout << "]\n";
                            }
                            break;
                        }
                    }
                }
                if (esc > 0) break;
            }
            cout << "SA ori=" << oriented << " n=" << n << ": esc=" << esc << ", min_2qk_covers=" << min_cnt << "\n";
        }
    }
    return 0;
}
