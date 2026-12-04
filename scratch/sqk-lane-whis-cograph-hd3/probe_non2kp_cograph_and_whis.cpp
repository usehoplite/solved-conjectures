#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : N(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    g[e.to][e.rev].cap += tr;
                    return tr;
                }
            }
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, (long long)4e18)) flow += pushed;
        }
        return flow;
    }
};

// Returns (passes, violating_A_mask) where violating_A_mask is subset of U with m(A) > m(N_U(A) cap C)
pair<bool, uint32_t> check_wh_with_violator(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return {true, 0};
    int S = n, T = n + 1;
    Dinic d(n + 2);
    long long need = 0;
    const long long INF = (long long)1e15;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            if (m[u] > 0) {
                d.add_edge(S, u, m[u]);
                need += m[u];
                uint32_t nbrs = adjU[u] & C;
                while (nbrs) {
                    int v = __builtin_ctz(nbrs); nbrs &= nbrs - 1;
                    d.add_edge(u, v, INF);
                }
            }
        } else {
            if (m[u] > 0) d.add_edge(u, T, m[u]);
        }
    }
    if (need == 0) return {true, 0};
    long long f = d.max_flow(S, T);
    if (f == need) return {true, 0};
    // BFS in residual graph from S to find violating A = reachable cap U
    vector<int> vis(n + 2, 0);
    queue<int> q;
    vis[S] = 1; q.push(S);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) {
            if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
        }
    }
    uint32_t A = 0;
    for (int u = 0; u < n; ++u) if ((U & (1u << u)) && vis[u]) A |= (1u << u);
    return {false, A};
}

// Part 1: Test explicitly non-2-KP cographs:
// (a) T5 bowtie (T5 u T5) (n=15, omega=10, chi=10, every QK has size 1 in left or size 2 in right!)
// (b) (C3 u C3) bowtie (C3 u C3 u C3) (n=15, omega=6, chi=6)
// (c) T5 bowtie (C3 u K1) (n=9, omega=8)
void test_non2kp_cographs(mt19937_64& rng) {
    auto test_family = [&](const string& name, int n, const vector<uint32_t>& adjU, int trials) {
        int wh_fails = 0, non_okp = 0, plain_fails = 0, min_pass = 999999;
        // Precompute all maximal IS (for cographs, QKs are a subset of ISs; in fact in a join H1 bowtie H2,
        // any QK is an IS inside H1 or inside H2; let's enumerate all ISs via Bron-Kerbosch? No, QK might not be maximal IS!)
        // Enumerate all nonempty ISs!
        vector<uint32_t> all_is;
        function<void(int, uint32_t, uint32_t)> dfs_is = [&](int idx, uint32_t S, uint32_t forbid) {
            if (idx == n) { if (S != 0) all_is.push_back(S); return; }
            if (!(forbid & (1u << idx))) dfs_is(idx + 1, S | (1u << idx), forbid | adjU[idx] | (1u << idx));
            dfs_is(idx + 1, S, forbid);
        };
        dfs_is(0, 0, 0);

        uint32_t all = (1u << n) - 1u;
        for (int it = 0; it < trials; ++it) {
            vector<uint32_t> out(n, 0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (adjU[u] & (1u << v)) {
                        int r = rng() % 10;
                        if (r < 4) out[u] |= (1u << v);
                        else if (r < 8) out[v] |= (1u << u);
                        else { out[u] |= (1u << v); out[v] |= (1u << u); }
                    }
            vector<long long> m(n);
            static const long long W[5] = {1, 5, 50, 500, 5000};
            for (int u = 0; u < n; ++u) m[u] = W[rng() % 5];
            long long tot_m = accumulate(m.begin(), m.end(), 0LL);

            bool has_ok = false, has_plain = false;
            int pass_cnt = 0;
            for (uint32_t Q : all_is) {
                uint32_t cov1 = Q, tmp = Q;
                while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov1 |= out[u]; }
                uint32_t cov2 = cov1; tmp = cov1;
                while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov2 |= out[u]; }
                if (cov2 != all) continue;
                if (cov1 == all) has_ok = true;
                long long cm = 0;
                for (int u = 0; u < n; ++u) if (cov1 & (1u << u)) cm += m[u];
                if (2 * cm >= tot_m) has_plain = true;
                if (check_wh_with_violator(n, adjU, m, cov1).first) pass_cnt++;
            }
            if (!has_ok) non_okp++;
            if (!has_plain) plain_fails++;
            if (pass_cnt == 0) {
                wh_fails++;
                cout << "!!! COGRAPH WH-WLQK COUNTEREXAMPLE in " << name << " !!!\n";
                return;
            }
            min_pass = min(min_pass, pass_cnt);
        }
        cout << "[Non-2KP Cograph " << name << " n=" << n << " |IS|=" << all_is.size()
             << "] trials=" << trials << " non_okp=" << non_okp
             << " plain_fails=" << plain_fails << " wh_fails=" << wh_fails
             << " min_pass=" << min_pass << "\n";
    };

    // (a) K5 bowtie (K5 u K5) (n=15)
    {
        int n = 15; vector<uint32_t> adjU(n, 0);
        auto clique = [&](int l, int r) { for (int u = l; u < r; ++u) for (int v = u + 1; v < r; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); } };
        clique(0, 5); clique(5, 10); clique(10, 15);
        for (int u = 0; u < 5; ++u) for (int v = 5; v < 15; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
        test_family("K5_bowtie_(K5_u_K5)", n, adjU, 3000);
    }
    // (b) (K3 u K3) bowtie (K3 u K3 u K3) (n=15, omega=6)
    {
        int n = 15; vector<uint32_t> adjU(n, 0);
        auto clique = [&](int l, int r) { for (int u = l; u < r; ++u) for (int v = u + 1; v < r; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); } };
        for (int b = 0; b < 5; ++b) clique(3*b, 3*b + 3);
        for (int u = 0; u < 6; ++u) for (int v = 6; v < 15; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
        test_family("(K3_u_K3)_bowtie_(3xK3)", n, adjU, 2000);
    }
    // (c) K5 bowtie (K3 u K1) (n=9, omega=8)
    {
        int n = 9; vector<uint32_t> adjU(n, 0);
        auto clique = [&](int l, int r) { for (int u = l; u < r; ++u) for (int v = u + 1; v < r; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); } };
        clique(0, 5); clique(5, 8);
        for (int u = 0; u < 5; ++u) for (int v = 5; v < 9; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
        test_family("K5_bowtie_(K3_u_K1)", n, adjU, 5000);
    }
}

// Part 2: Test Hall-Violator Swap Algorithm for Weighted-Hall-IS!
// Start from any maximal IS S. While S fails WH-IS with violator A (m(A) > m(B), B = N_U(A) cap N^+[S]):
// Pick an IS I_A subset A using Lane 56 weighted IS 1-domination on H[A], set S <- extend((S \ B) u I_A).
uint32_t lane56_is(int n, const vector<uint32_t>& out, const vector<uint32_t>& in,
                   const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t mask) {
    uint32_t S = 0;
    while (mask) {
        // Pick v in mask maximizing m(N^+[v] cap mask) - m((in[v] \ N^+[v]) cap mask)
        int best_v = -1;
        long long best_val = (long long)-4e18;
        uint32_t tmp = mask;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t Np = (out[v] | (1u << v)) & mask;
            uint32_t R = (in[v] & ~Np) & mask;
            long long val = 0;
            for (int u = 0; u < n; ++u) {
                if (Np & (1u << u)) val += m[u];
                if (R & (1u << u)) val -= m[u];
            }
            if (val > best_val) { best_val = val; best_v = v; }
        }
        S |= (1u << best_v);
        mask &= ~(adjU[best_v] | (1u << best_v));
    }
    return S;
}

void test_hall_swap_whis(mt19937_64& rng) {
    int total = 0, converged = 0, cycled = 0, max_steps = 0;
    for (int it = 0; it < 5000; ++it) {
        int n = 6 + (it % 8); // 6..13
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        double p = 0.25 + 0.55 * (it % 5) / 4.0;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                    if (rng() & 1) { out[u] |= (1u << v); in[v] |= (1u << u); }
                    else { out[v] |= (1u << u); in[u] |= (1u << v); }
                }
        vector<long long> m(n);
        static const long long W[5] = {1, 3, 10, 100, 1000};
        for (int u = 0; u < n; ++u) m[u] = W[rng() % 5];

        uint32_t all = (1u << n) - 1u;
        uint32_t S = lane56_is(n, out, in, adjU, m, all);
        set<uint32_t> seen;
        int steps = 0;
        bool ok = false;
        while (steps < 50) {
            uint32_t cov = S, tmp = S;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov |= out[u]; }
            auto [pass, A] = check_wh_with_violator(n, adjU, m, cov);
            if (pass) { ok = true; break; }
            if (seen.count(S)) break;
            seen.insert(S);
            // B = N_U(A) cap cov
            uint32_t NA = 0; tmp = A;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; NA |= adjU[u]; }
            uint32_t B = NA & cov;
            uint32_t I_A = lane56_is(n, out, in, adjU, m, A);
            uint32_t S_new = (S & ~B) | I_A;
            // Extend S_new to maximal IS using Lane 56 on remaining non-neighbors
            uint32_t forbid = S_new; tmp = S_new;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; forbid |= adjU[u]; }
            S_new |= lane56_is(n, out, in, adjU, m, all & ~forbid);
            S = S_new;
            steps++;
        }
        total++;
        if (ok) { converged++; max_steps = max(max_steps, steps); }
        else cycled++;
    }
    cout << "[Hall-Violator Swap WH-IS n=6..13] total=" << total << " converged=" << converged
         << " cycled=" << cycled << " max_steps=" << max_steps << "\n";
}

int main() {
    mt19937_64 rng(314159);
    test_non2kp_cographs(rng);
    test_hall_swap_whis(rng);
    return 0;
}
