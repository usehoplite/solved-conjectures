#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out;
    vector<uint64_t> in;
    vector<uint64_t> und;
    vector<long long> w;
    long long wV;

    void init(int N) {
        n = N;
        out.assign(n, 0);
        in.assign(n, 0);
        und.assign(n, 0);
        w.assign(n, 1);
        wV = n;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
        und[u] |= (1ULL << v);
        und[v] |= (1ULL << u);
    }
    void recompute_wV() {
        wV = 0;
        for (int i = 0; i < n; i++) wV += w[i];
    }
    bool is_alpha2() const {
        for (int i = 0; i < n; i++) {
            uint64_t non_i = (~und[i]) & ((1ULL << n) - 1) & ~(1ULL << i);
            for (int j = i + 1; j < n; j++) {
                if (!(non_i & (1ULL << j))) continue;
                uint64_t non_ij = non_i & (~und[j]) & ~(1ULL << j);
                if (non_ij >> (j + 1)) return false;
            }
        }
        return true;
    }
    uint64_t cov_mask(uint64_t S) const {
        uint64_t C = S;
        uint64_t tmp = S;
        while (tmp) {
            int v = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            C |= out[v];
        }
        return C;
    }
    long long weight(uint64_t mask) const {
        long long s = 0;
        while (mask) {
            int v = __builtin_ctzll(mask);
            mask &= mask - 1;
            s += w[v];
        }
        return s;
    }
};

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> lvl, ptr;
    Dinic(int n) : N(n), g(n), lvl(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(lvl.begin(), lvl.end(), -1);
        queue<int> q;
        lvl[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) {
                if (e.cap > 0 && lvl[e.to] < 0) {
                    lvl[e.to] = lvl[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return lvl[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); cid++) {
            auto &e = g[u][cid];
            if (e.cap > 0 && lvl[e.to] == lvl[u] + 1) {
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
            while (long long pushed = dfs(s, t, (1LL << 60))) flow += pushed;
        }
        return flow;
    }
};

struct HallRes {
    long long deficit;
    uint64_t minA;
    uint64_t maxA;
    uint64_t C;
    uint64_t U;
};

HallRes check_hall(const Digraph &H, uint64_t S) {
    uint64_t all = (1ULL << H.n) - 1;
    uint64_t C = H.cov_mask(S);
    uint64_t U = all & ~C;
    int s = H.n, t = H.n + 1;
    Dinic d(H.n + 2);
    long long wU = 0;
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; u++) {
        if (U & (1ULL << u)) {
            d.add_edge(s, u, H.w[u]);
            wU += H.w[u];
            uint64_t nb = H.und[u] & C;
            while (nb) {
                int c = __builtin_ctzll(nb);
                nb &= nb - 1;
                d.add_edge(u, c, INF);
            }
        } else {
            d.add_edge(u, t, H.w[u]);
        }
    }
    long long mf = d.max_flow(s, t);
    long long def = wU - mf;
    vector<bool> vis(H.n + 2, false);
    queue<int> q;
    vis[s] = true; q.push(s);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) {
            if (e.cap > 0 && !vis[e.to]) {
                vis[e.to] = true;
                q.push(e.to);
            }
        }
    }
    uint64_t minA = 0;
    for (int u = 0; u < H.n; u++) if ((U & (1ULL << u)) && vis[u]) minA |= (1ULL << u);

    vector<bool> rvis(H.n + 2, false);
    rvis[t] = true; q.push(t);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) {
            if (d.g[e.to][e.rev].cap > 0 && !rvis[e.to]) {
                rvis[e.to] = true;
                q.push(e.to);
            }
        }
    }
    uint64_t maxA = 0;
    for (int u = 0; u < H.n; u++) if ((U & (1ULL << u)) && !rvis[u]) maxA |= (1ULL << u);
    return {def, minA, maxA, C, U};
}

Digraph gen_alpha2(int n, mt19937_64 &rng, bool allow_digons, int mode) {
    Digraph H;
    H.init(n);
    vector<uint64_t> comp(n, 0);
    if (mode == 0) {
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = uniform_real_distribution<double>(0.15, 0.85)(rng);
        for (auto [u, v] : pairs) {
            if ((comp[u] & comp[v]) == 0 && uniform_real_distribution<double>(0, 1)(rng) < p) {
                comp[u] |= (1ULL << v);
                comp[v] |= (1ULL << u);
            }
        }
    } else if (mode == 1) {
        int a = uniform_int_distribution<int>(1, n - 1)(rng);
        double p = uniform_real_distribution<double>(0.2, 0.9)(rng);
        for (int i = 0; i < a; i++)
            for (int j = a; j < n; j++)
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    comp[i] |= (1ULL << j);
                    comp[j] |= (1ULL << i);
                }
    } else {
        vector<int> grp(n);
        for (int i = 0; i < n; i++) grp[i] = i % 5;
        double p = uniform_real_distribution<double>(0.4, 1.0)(rng);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int d = (grp[i] - grp[j] + 5) % 5;
                if ((d == 1 || d == 4) && uniform_real_distribution<double>(0, 1)(rng) < p) {
                    comp[i] |= (1ULL << j);
                    comp[j] |= (1ULL << i);
                }
            }
    }
    double digon_p = allow_digons ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (comp[i] & (1ULL << j)) continue;
            double r = uniform_real_distribution<double>(0, 1)(rng);
            if (r < digon_p) {
                H.add_arc(i, j);
                H.add_arc(j, i);
            } else if (rng() & 1) {
                H.add_arc(i, j);
            } else {
                H.add_arc(j, i);
            }
        }
    }
    int wmode = rng() % 3;
    for (int i = 0; i < n; i++) {
        if (wmode == 0) H.w[i] = uniform_int_distribution<long long>(1, 100)(rng);
        else if (wmode == 1) H.w[i] = 1LL << uniform_int_distribution<int>(0, 10)(rng);
        else H.w[i] = uniform_int_distribution<long long>(1, 10)(rng);
    }
    H.recompute_wV();
    return H;
}

vector<uint64_t> all_IS_alpha2(const Digraph &H) {
    vector<uint64_t> res;
    for (int i = 0; i < H.n; i++) {
        res.push_back(1ULL << i);
        for (int j = i + 1; j < H.n; j++) {
            if (!(H.und[i] & (1ULL << j))) res.push_back((1ULL << i) | (1ULL << j));
        }
    }
    return res;
}

uint64_t compute_K(const Digraph &H, uint64_t A, uint64_t C) {
    uint64_t nu = 0;
    uint64_t tmp = A;
    while (tmp) {
        int a = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        nu |= H.und[a];
    }
    return C & ~nu;
}

int main() {
    mt19937_64 rng(2026120490ULL);

    int total_trials = 0, maxcov_fails = 0, gbp_fails = 0, all_AK_fails = 0, whis_fails = 0;
    for (int t = 0; t < 40000; t++) {
        int n = 6 + (t % 11);
        bool dig = (t % 3 == 0);
        int mode = t % 3;
        Digraph H = gen_alpha2(n, rng, dig, mode);
        total_trials++;
        auto ISs = all_IS_alpha2(H);
        uint64_t bestS = 0;
        long long bestCov = -1;
        for (uint64_t S : ISs) {
            long long c = H.weight(H.cov_mask(S));
            if (c > bestCov) { bestCov = c; bestS = S; }
        }
        auto hr = check_hall(H, bestS);
        if (hr.deficit > 0) {
            maxcov_fails++;
            uint64_t A = hr.maxA;
            uint64_t K = compute_K(H, A, hr.C);
            uint64_t bestP = 0;
            long long bestPCov = -1;
            bool any_AK_pass = false;
            uint64_t tA = A;
            while (tA) {
                int a = __builtin_ctzll(tA); tA &= tA - 1;
                uint64_t tK = K;
                while (tK) {
                    int k = __builtin_ctzll(tK); tK &= tK - 1;
                    uint64_t P = (1ULL << a) | (1ULL << k);
                    long long pc = H.weight(H.cov_mask(P));
                    if (pc > bestPCov) { bestPCov = pc; bestP = P; }
                    if (!any_AK_pass && check_hall(H, P).deficit == 0) any_AK_pass = true;
                }
            }
            if (bestP != 0 && check_hall(H, bestP).deficit > 0) gbp_fails++;
            if (!any_AK_pass) all_AK_fails++;
            bool any_pass = any_AK_pass;
            if (!any_pass) {
                for (uint64_t S : ISs) if (check_hall(H, S).deficit == 0) { any_pass = true; break; }
            }
            if (!any_pass) whis_fails++;
        }
    }
    cout << "[PART 1 Random] trials=" << total_trials
         << " maxcov_fails=" << maxcov_fails
         << " gbp_fails=" << gbp_fails
         << " all_AK_fails=" << all_AK_fails
         << " whis_fails=" << whis_fails << "\n";

    int sa_gbp_fails = 0, sa_all_AK_fails = 0, sa_whis_fails = 0, sa_maxcov_fails = 0;
    bool printed_gbp = false;
    for (int restart = 0; restart < 120; restart++) {
        int n = 7 + (restart % 8);
        Digraph H = gen_alpha2(n, rng, (restart % 4 == 0), restart % 3);
        auto eval = [&](const Digraph &D) -> tuple<long long, long long, bool, bool> {
            auto ISs = all_IS_alpha2(D);
            uint64_t bestS = 0; long long bestCov = -1;
            for (uint64_t S : ISs) {
                long long c = D.weight(D.cov_mask(S));
                if (c > bestCov) { bestCov = c; bestS = S; }
            }
            auto hr = check_hall(D, bestS);
            if (hr.deficit == 0) return {0, -bestCov, false, false};
            uint64_t A = hr.maxA;
            uint64_t K = compute_K(D, A, hr.C);
            uint64_t bestP = 0; long long bestPCov = -1;
            bool any_AK_pass = false;
            uint64_t tA = A;
            while (tA) {
                int a = __builtin_ctzll(tA); tA &= tA - 1;
                uint64_t tK = K;
                while (tK) {
                    int k = __builtin_ctzll(tK); tK &= tK - 1;
                    uint64_t P = (1ULL << a) | (1ULL << k);
                    long long pc = D.weight(D.cov_mask(P));
                    if (pc > bestPCov) { bestPCov = pc; bestP = P; }
                    if (!any_AK_pass && check_hall(D, P).deficit == 0) any_AK_pass = true;
                }
            }
            long long gbp_def = (bestP ? check_hall(D, bestP).deficit : 0);
            long long score = 1000000LL + gbp_def * 10000LL + (D.wV - 2 * bestPCov) + hr.deficit;
            return {score, gbp_def, gbp_def > 0, !any_AK_pass};
        };

        auto [cur_score, cur_gdef, cur_gf, cur_akf] = eval(H);
        for (int step = 0; step < 300; step++) {
            Digraph cand = H;
            int op = rng() % 3;
            if (op == 0) {
                int u = rng() % n, v = rng() % n;
                if (u != v && (cand.und[u] & (1ULL << v))) {
                    bool uv = cand.out[u] & (1ULL << v);
                    bool vu = cand.out[v] & (1ULL << u);
                    cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                    cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                    if (uv && !vu) cand.add_arc(v, u);
                    else cand.add_arc(u, v);
                }
            } else if (op == 1) {
                int u = rng() % n;
                long long mult = (rng() & 1) ? 2 : 1;
                long long delta = uniform_int_distribution<long long>(-20, 40)(rng);
                cand.w[u] = max(1LL, min(10000LL, cand.w[u] * mult + delta));
                cand.recompute_wV();
            } else {
                int u = rng() % n, v = rng() % n;
                if (u != v) {
                    if (cand.und[u] & (1ULL << v)) {
                        cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                        cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                        cand.und[u] &= ~(1ULL << v); cand.und[v] &= ~(1ULL << u);
                        if (!cand.is_alpha2()) continue;
                    } else {
                        cand.add_arc(u, v);
                    }
                }
            }
            auto [sc, gdef, gf, akf] = eval(cand);
            if (sc >= 1000000LL) sa_maxcov_fails++;
            if (gf) {
                sa_gbp_fails++;
                if (!printed_gbp) {
                    printed_gbp = true;
                    cout << "  FOUND GBP FAIL in SA! n=" << n << " gbp_def=" << gdef << " all_AK_fail=" << akf << "\n";
                }
                if (akf) sa_all_AK_fails++;
                bool any_p = false;
                for (uint64_t S : all_IS_alpha2(cand)) if (check_hall(cand, S).deficit == 0) { any_p = true; break; }
                if (!any_p) sa_whis_fails++;
            }
            if (sc >= cur_score || uniform_real_distribution<double>(0, 1)(rng) < 0.05) {
                H = cand; cur_score = sc;
            }
        }
    }
    cout << "[PART 2 SA GBP] sa_maxcov_fails=" << sa_maxcov_fails
         << " sa_gbp_fails=" << sa_gbp_fails
         << " sa_all_AK_fails=" << sa_all_AK_fails
         << " sa_whis_fails=" << sa_whis_fails << "\n";

    int swap_trials = 0, cycles_cov_ge_half = 0, cycles_any_start = 0;
    int max_chain_ge_half = 0, max_chain_any = 0;
    for (int t = 0; t < 20000; t++) {
        int n = 6 + (t % 9);
        Digraph H = gen_alpha2(n, rng, (t % 3 == 0), t % 3);
        auto ISs = all_IS_alpha2(H);
        uint64_t bestS = 0; long long bestCov = -1;
        for (uint64_t S : ISs) {
            long long c = H.weight(H.cov_mask(S));
            if (c > bestCov) { bestCov = c; bestS = S; }
        }
        vector<pair<uint64_t, bool>> starts = {{bestS, true}, {1ULL << (rng() % n), false}};
        for (auto [startS, ge_half] : starts) {
            swap_trials++;
            uint64_t S = startS;
            map<uint64_t, int> seen;
            int steps = 0;
            bool cycled = false;
            while (steps < 40) {
                if (seen.count(S)) { cycled = true; break; }
                seen[S] = steps;
                auto hr = check_hall(H, S);
                if (hr.deficit == 0) break;
                uint64_t A = hr.maxA;
                uint64_t bestIA = 0; long long bestIACov = -1;
                for (uint64_t I : ISs) {
                    if ((I & ~A) != 0) continue;
                    uint64_t covA = H.cov_mask(I) & A;
                    long long c = H.weight(covA);
                    if (c > bestIACov) { bestIACov = c; bestIA = I; }
                }
                uint64_t nuIA = bestIA, tmp = bestIA;
                while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; nuIA |= H.und[v]; }
                S = bestIA | (S & ~nuIA);
                steps++;
            }
            if (cycled) {
                if (ge_half) cycles_cov_ge_half++;
                else cycles_any_start++;
            } else {
                if (ge_half) max_chain_ge_half = max(max_chain_ge_half, steps);
                else max_chain_any = max(max_chain_any, steps);
            }
        }
    }
    cout << "[PART 3 Swap alpha<=2] trials=" << swap_trials
         << " cycles_ge_half=" << cycles_cov_ge_half
         << " cycles_any_start=" << cycles_any_start
         << " max_chain_ge_half=" << max_chain_ge_half
         << " max_chain_any=" << max_chain_any << "\n";
    return 0;
}
