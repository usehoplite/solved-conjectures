#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    bool is_sf_sinkfree() const { for (int i = 0; i < n; i++) if (!in[i] || !out[i]) return false; return true; }
    bool has_1vk() const {
        uint32_t all = (1u << n) - 1;
        for (int v = 0; v < n; v++) {
            uint32_t cov = (1u << v) | out[v], m = out[v];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= out[u]; }
            if (cov == all) return true;
        }
        return false;
    }
    pair<uint32_t, uint32_t> get_ST(int r) const {
        uint32_t all = (1u << n) - 1;
        uint32_t nr = (1u << r) | out[r];
        uint32_t R = all & ~nr;
        uint32_t S = 0, m = R;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; if ((in[s] & R) == 0) S |= (1u << s); }
        uint32_t T = 0; m = S;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; T |= (out[s] & R); }
        return {S, T};
    }
};

bool has_t01_qk_exact(const Digraph& D, int v, int max_sz) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t out2[20];
    for (int i = 0; i < n; i++) {
        uint32_t cov = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u]; }
        out2[i] = cov;
    }
    function<bool(uint32_t, uint32_t, int)> dfs = [&](uint32_t forb, uint32_t cov, int sz) -> bool {
        if (cov == all) return true;
        if (sz == max_sz) return false;
        uint32_t uncov = all & ~cov;
        int best_u = -1, best_cnt = 1e9;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            int cnt = 0;
            for (int w = 0; w < n; w++) if (!((forb >> w) & 1u) && ((out2[w] >> u) & 1u)) cnt++;
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
        }
        for (int w = 0; w < n; w++) {
            if (!((forb >> w) & 1u) && ((out2[w] >> best_u) & 1u)) {
                uint32_t nforb = forb | (1u << w) | D.out[w] | D.in[w];
                if (dfs(nforb, cov | out2[w], sz + 1)) return true;
            }
        }
        return false;
    };
    uint32_t seeds = (1u << v) | D.in[v];
    while (seeds) {
        int w = __builtin_ctz(seeds); seeds &= seeds - 1;
        uint32_t forb = (1u << w) | D.out[w] | D.in[w];
        if (dfs(forb, out2[w], 1)) return true;
    }
    return false;
}

int count_t01_qks(const Digraph& D, int v, int max_sz) {
    // Count small QKs of Type 0 or 1 (capped at 50) to give SA a smooth gradient!
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t out2[20];
    for (int i = 0; i < n; i++) {
        uint32_t cov = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u]; }
        out2[i] = cov;
    }
    int cnt_qks = 0;
    function<void(int, uint32_t, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t Q, uint32_t forb, uint32_t cov, int sz) {
        if (cnt_qks >= 50) return;
        if (cov == all) {
            if (((Q >> v) & 1u) || (Q & D.in[v])) cnt_qks++;
            return;
        }
        if (sz == max_sz) return;
        uint32_t uncov = all & ~cov;
        int best_u = -1, best_cnt = 1e9;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            int cnt = 0;
            for (int w = 0; w < n; w++) if (!((forb >> w) & 1u) && ((out2[w] >> u) & 1u)) cnt++;
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
        }
        for (int w = 0; w < n; w++) {
            if (!((forb >> w) & 1u) && ((out2[w] >> best_u) & 1u)) {
                uint32_t nforb = forb | (1u << w) | D.out[w] | D.in[w];
                dfs(w + 1, Q | (1u << w), nforb, cov | out2[w], sz + 1);
                if (cnt_qks >= 50) return;
            }
        }
    };
    // Better: just check seeds first to avoid duplicates
    if (!has_t01_qk_exact(D, v, max_sz)) return 0;
    // Count how many seeds w in {v} U N^-(v) can extend to a QK of size <= max_sz
    int good_seeds = 0;
    uint32_t seeds = (1u << v) | D.in[v];
    while (seeds) {
        int w = __builtin_ctz(seeds); seeds &= seeds - 1;
        // Quick check
        function<bool(uint32_t, uint32_t, int)> dfs2 = [&](uint32_t forb, uint32_t cov, int sz) -> bool {
            if (cov == all) return true;
            if (sz == max_sz) return false;
            uint32_t uncov = all & ~cov;
            int best_u = -1, best_cnt = 1e9;
            uint32_t m = uncov;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                int cnt = 0;
                for (int ww = 0; ww < n; ww++) if (!((forb >> ww) & 1u) && ((out2[ww] >> u) & 1u)) cnt++;
                if (cnt == 0) return false;
                if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
            }
            for (int ww = 0; ww < n; ww++) {
                if (!((forb >> ww) & 1u) && ((out2[ww] >> best_u) & 1u)) {
                    uint32_t nforb = forb | (1u << ww) | D.out[ww] | D.in[ww];
                    if (dfs2(nforb, cov | out2[ww], sz + 1)) return true;
                }
            }
            return false;
        };
        uint32_t forb = (1u << w) | D.out[w] | D.in[w];
        if (dfs2(forb, out2[w], 1)) good_seeds++;
    }
    return good_seeds;
}

int main() {
    mt19937_64 rng(7777);
    cout << "=== Smooth-Gradient SA Attack on T01-SQK (minimizing #good_seeds to 0) ===\n";
    for (int n : {5, 6, 7, 8, 9, 10, 11, 12}) {
        int lim = n / 2;
        int best = 100;
        Digraph bestD;
        for (int rep = 0; rep < 60 && best > 0; rep++) {
            Digraph D(n);
            if (rep % 3 == 0) {
                // Random sparse sf
                for (int i = 0; i < n; i++) D.add_arc(i, (i+1)%n);
                for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j && (rng()%5 == 0)) D.add_arc(i, j);
            } else if (rep % 3 == 1) {
                // Seed where v=0 is a sink with 1 in-neighbor
                D.add_arc(1, 0);
                for (int i = 1; i < n; i++) D.add_arc(i, 1 + (i % (n - 1)));
                for (int i = 1; i < n; i++) for (int j = 1; j < n; j++) if (i != j && (rng()%4 == 0)) D.add_arc(i, j);
            } else {
                // Seed like H_7 at v=0 (0->1, many -> 0, 1 -> many)
                D.add_arc(0, 1);
                for (int i = 2; i < n; i++) { D.add_arc(1, i); D.add_arc(i, 0); }
                if (n >= 5) D.add_arc(2, 3);
            }
            int cur = count_t01_qks(D, 0, lim);
            if (cur < best) { best = cur; bestD = D; }
            for (int st = 0; st < 3000 && best > 0; st++) {
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                bool had = D.has_arc(u, v);
                if (had) D.del_arc(u, v); else D.add_arc(u, v);
                if (!D.is_sf()) { if (had) D.add_arc(u, v); else D.del_arc(u, v); continue; }
                int nxt = count_t01_qks(D, 0, lim);
                if (nxt <= cur || (rng() % 15 == 0)) {
                    cur = nxt;
                    if (cur < best) { best = cur; bestD = D; }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
        cout << "  n=" << setw(2) << n << " (lim=" << lim << "): min_good_seeds=" << best
             << (best == 0 ? " [FOUND T01 CE!!]" : " [0 CEs]") << "\n" << flush;
        if (best == 0) {
            for (int i = 0; i < n; i++) {
                cout << "    " << i << " -> {";
                for (int j = 0; j < n; j++) if (bestD.has_arc(i,j)) cout << j << ",";
                cout << "}\n";
            }
        }
    }

    // Also check n=13 and n=14 for Oriented |S(r)| >= d^+(r)+1 (and print n=14 witness!)
    cout << "\n=== Oriented |S(r)| >= d^+(r) + 1 for n=12, 13, 14 ===\n";
    for (int n : {12, 13, 14}) {
        int bestE = 1e9;
        Digraph bestD;
        for (int rep = 0; rep < 60 && bestE > 0; rep++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i+1)%n);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (D.has_arc(i,j) || D.has_arc(j,i)) continue;
                int r = rng() % 10;
                if (r == 0) D.add_arc(i, j); else if (r == 1) D.add_arc(j, i);
            }
            auto eval = [&](const Digraph& G) {
                int E = 0;
                for (int i = 0; i < n; i++) { if (!G.in[i]) E += 100; if (!G.out[i]) E += 100; }
                for (int r = 0; r < n; r++) {
                    auto [S, T] = G.get_ST(r);
                    E += max(0, __builtin_popcount(G.out[r]) + 1 - __builtin_popcount(S));
                }
                return E;
            };
            int curE = eval(D);
            if (curE < bestE) { bestE = curE; bestD = D; }
            for (int st = 0; st < 25000 && bestE > 0; st++) {
                double Ttemp = 1.5 * pow(0.01 / 1.5, (double)st / 25000.0);
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                int ch = rng() % 3;
                D.del_arc(u, v); D.del_arc(v, u);
                if (ch == 1) D.add_arc(u, v); else if (ch == 2) D.add_arc(v, u);
                int nxtE = eval(D);
                if (nxtE <= curE || uniform_real_distribution<double>(0,1)(rng) < exp((curE - nxtE)/Ttemp)) {
                    curE = nxtE;
                    if (curE < bestE) { bestE = curE; bestD = D; }
                } else {
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (huv) D.add_arc(u, v); if (hvu) D.add_arc(v, u);
                }
            }
        }
        cout << "  n=" << n << ": bestE=" << bestE;
        if (bestE == 0) {
            int m = 0; for (int i = 0; i < n; i++) m += __builtin_popcount(bestD.out[i]);
            cout << " [FOUND! arcs=" << m << ", has_1vk=" << bestD.has_1vk() << "]\n";
            for (int i = 0; i < n; i++) {
                cout << "    " << i << " -> {";
                for (int j = 0; j < n; j++) if (bestD.has_arc(i,j)) cout << j << ",";
                cout << "}\n";
            }
        } else cout << "\n";
    }
    return 0;
}
