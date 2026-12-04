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
    bool is_connected() const {
        uint32_t vis = 1u;
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t nb = (out[u] | in[u]) & ~vis;
            while (nb) {
                int v = __builtin_ctz(nb); nb &= nb - 1;
                vis |= (1u << v); q.push(v);
            }
        }
        return vis == ((1u << n) - 1);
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

// EXACT check: does D have a QK Q of size <= max_sz that is Type 0 or Type 1 at v?
// (i.e. contains v OR contains some u in N^-(v)).
// We simply try forcing w = v OR forcing w = u in N^-(v) as the FIRST vertex of Q!
bool has_t01_qk_exact(const Digraph& D, int v, int max_sz) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t out2[20];
    for (int i = 0; i < n; i++) {
        uint32_t cov = (1u << i) | D.out[i];
        uint32_t m = D.out[i];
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

// EXACT check: does D have a QK Q of size <= max_sz avoiding v?
bool has_avoid_qk_exact(const Digraph& D, int v, int max_sz) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t out2[20];
    for (int i = 0; i < n; i++) {
        uint32_t cov = (1u << i) | D.out[i];
        uint32_t m = D.out[i];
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
    return dfs(1u << v, 0, 0);
}

int main() {
    // Part 1: Exhaustive check on n=4 (all 2^12 = 4096 digraphs!)
    cout << "=== Part 1: Exhaustive n=4 (all 4096 digraphs) for VA-SQK & T01-SQK ===\n";
    int sf4 = 0, ce_va4 = 0, ce_t01_4 = 0;
    vector<pair<int,int>> pairs4;
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i != j) pairs4.push_back({i, j});
    for (int mask = 0; mask < (1 << 12); mask++) {
        Digraph D(4);
        for (int b = 0; b < 12; b++) if ((mask >> b) & 1) D.add_arc(pairs4[b].first, pairs4[b].second);
        if (!D.is_sf()) continue;
        sf4++;
        for (int v = 0; v < 4; v++) {
            if (!has_avoid_qk_exact(D, v, 2)) ce_va4++;
            if (!has_t01_qk_exact(D, v, 2)) ce_t01_4++;
        }
    }
    cout << "  sf4=" << sf4 << ", ce_va4=" << ce_va4 << ", ce_t01_4=" << ce_t01_4 << "\n";

    // Part 2: Random check on n=5..12 with EXACT T01 and VA checks
    cout << "\n=== Part 2: Random check n=5..12 (EXACT VA & T01) ===\n";
    mt19937_64 rng(12345);
    for (int n = 5; n <= 12; n++) {
        int lim = n / 2;
        int trials = (n <= 9) ? 5000 : 2000;
        int ce_va = 0, ce_t01 = 0;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            double p = 0.15 + 0.55 * ((t % 5) / 4.0);
            bool ori = (t % 2 == 0);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (ori) {
                    double r = uniform_real_distribution<double>(0,1)(rng);
                    if (r < p/2) D.add_arc(i, j); else if (r < p) D.add_arc(j, i);
                } else {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(j, i);
                }
            }
            while (!D.is_sf()) {
                for (int i = 0; i < n; i++) if (!D.in[i]) {
                    int u = rng() % (n - 1); if (u >= i) u++;
                    if (ori && D.has_arc(i, u)) D.del_arc(i, u);
                    D.add_arc(u, i);
                }
            }
            for (int v = 0; v < n; v++) {
                if (!has_avoid_qk_exact(D, v, lim)) { ce_va++; break; }
            }
            for (int v = 0; v < n; v++) {
                if (!has_t01_qk_exact(D, v, lim)) { ce_t01++; break; }
            }
        }
        cout << "  n=" << setw(2) << n << " (lim=" << lim << ", trials=" << trials
             << "): ce_va=" << ce_va << ", ce_t01=" << ce_t01 << "\n" << flush;
    }

    // Part 3: Oriented Sharp Thm 1.7: |S(r)| - |T(r)| >= d^+(r) (connected) and >= d^+(r)+1 (any)
    cout << "\n=== Part 3: Oriented Sharp Thm 1.7 SA (n=6..24) ===\n";
    auto eval_sharp = [&](const Digraph& D, int bonus, bool need_conn) {
        int E = 0;
        for (int i = 0; i < D.n; i++) { if (!D.in[i]) E += 100; if (!D.out[i]) E += 100; }
        if (need_conn && !D.is_connected()) E += 50;
        for (int r = 0; r < D.n; r++) {
            auto [S, T] = D.get_ST(r);
            int diff = __builtin_popcount(S) - __builtin_popcount(T);
            int dp = __builtin_popcount(D.out[r]);
            E += max(0, dp + bonus - diff);
        }
        return E;
    };
    for (int cfg = 0; cfg < 2; cfg++) {
        int bonus = (cfg == 0) ? 0 : 1;
        bool need_conn = (cfg == 0);
        cout << (cfg == 0 ? "  [Oriented CONNECTED |S|-|T| >= d^+]:\n" : "  [Oriented ANY |S|-|T| >= d^+ + 1]:\n");
        for (int n : {6, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24}) {
            int bestE = 1e9;
            for (int rep = 0; rep < 30; rep++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.add_arc(i, (i+1)%n);
                double p = 0.1 + 0.15 * (rep % 3);
                for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                    if (D.has_arc(i,j) || D.has_arc(j,i)) continue;
                    double r = uniform_real_distribution<double>(0,1)(rng);
                    if (r < p/2) D.add_arc(i, j); else if (r < p) D.add_arc(j, i);
                }
                int curE = eval_sharp(D, bonus, need_conn);
                if (curE < bestE) bestE = curE;
                for (int st = 0; st < 20000 && bestE > 0; st++) {
                    double Ttemp = 1.5 * pow(0.01 / 1.5, (double)st / 20000.0);
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                    int ch = rng() % 3;
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (ch == 1) D.add_arc(u, v); else if (ch == 2) D.add_arc(v, u);
                    int nxtE = eval_sharp(D, bonus, need_conn);
                    int dE = nxtE - curE;
                    if (dE <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-dE / Ttemp)) {
                        curE = nxtE;
                        if (curE < bestE) bestE = curE;
                    } else {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (huv) D.add_arc(u, v); if (hvu) D.add_arc(v, u);
                    }
                }
            }
            cout << "    n=" << setw(2) << n << ": bestE=" << bestE << "\n" << flush;
        }
    }
    return 0;
}
