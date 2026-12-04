#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int n;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : n(n), g(n), level(n), ptr(n) {}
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
            if (level[e.to] != level[u] + 1 || e.cap == 0) continue;
            long long tr = dfs(e.to, t, min(pushed, e.cap));
            if (tr == 0) continue;
            e.cap -= tr;
            g[e.to][e.rev].cap += tr;
            return tr;
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        const long long INF = (1LL << 60);
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, INF)) flow += pushed;
        }
        return flow;
    }
    vector<bool> reachable(int s) {
        vector<bool> vis(n, false);
        queue<int> q;
        vis[s] = true; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) {
                if (e.cap > 0 && !vis[e.to]) {
                    vis[e.to] = true; q.push(e.to);
                }
            }
        }
        return vis;
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out_mask;
    vector<uint32_t> in_mask;
    vector<uint32_t> undir_mask;
    vector<long long> w;

    Digraph(int n = 0) : n(n), out_mask(n, 0), in_mask(n, 0), undir_mask(n, 0), w(n, 1) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_mask[u] |= (1u << v);
        in_mask[v] |= (1u << u);
        undir_mask[u] |= (1u << v);
        undir_mask[v] |= (1u << u);
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t C = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            C |= out_mask[u];
            tmp &= tmp - 1;
        }
        return C;
    }
    uint32_t undir_nb(uint32_t A) const {
        uint32_t nb = 0, tmp = A;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            nb |= undir_mask[u];
            tmp &= tmp - 1;
        }
        return nb;
    }
    long long weight(uint32_t M) const {
        long long s = 0, tmp = M;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            s += w[u];
            tmp &= tmp - 1;
        }
        return s;
    }
    bool is_indep(uint32_t S) const {
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            if (undir_mask[u] & S) return false;
            tmp &= tmp - 1;
        }
        return true;
    }
    bool is_qk(uint32_t Q) const {
        if (!is_indep(Q)) return false;
        uint32_t C = closed_out(Q);
        uint32_t C2 = closed_out(C);
        return C2 == ((1u << n) - 1u);
    }
};

struct HallResult {
    bool ok;
    long long deficit;
    long long flow;
    long long cov_w;
    long long F_val;
    uint32_t min_violator;
    uint32_t max_violator;
};

HallResult check_hall(const Digraph &H, uint32_t S) {
    uint32_t all = (1u << H.n) - 1u;
    uint32_t C = H.closed_out(S);
    uint32_t U = all & ~C;
    long long cov_w = H.weight(C);
    long long U_w = H.weight(U);
    if (U == 0) {
        return {true, 0, 0, cov_w, cov_w, 0, 0};
    }
    int SRC = H.n, SNK = H.n + 1;
    Dinic dinic(H.n + 2);
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; ++u) {
        if ((U >> u) & 1) {
            dinic.add_edge(SRC, u, H.w[u]);
            uint32_t nb = H.undir_mask[u] & C;
            while (nb) {
                int c = __builtin_ctz(nb);
                dinic.add_edge(u, c, INF);
                nb &= nb - 1;
            }
        } else {
            dinic.add_edge(u, SNK, H.w[u]);
        }
    }
    long long flow = dinic.max_flow(SRC, SNK);
    long long deficit = U_w - flow;
    if (deficit == 0) {
        return {true, 0, flow, cov_w, cov_w + flow, 0, 0};
    }
    auto reach = dinic.reachable(SRC);
    uint32_t minA = 0;
    for (int u = 0; u < H.n; ++u) {
        if (((U >> u) & 1) && reach[u]) minA |= (1u << u);
    }
    vector<bool> rev_vis(H.n + 2, false);
    queue<int> q;
    rev_vis[SNK] = true; q.push(SNK);
    while (!q.empty()) {
        int v = q.front(); q.pop();
        for (auto &e : dinic.g[v]) {
            if (dinic.g[e.to][e.rev].cap > 0 && !rev_vis[e.to]) {
                rev_vis[e.to] = true; q.push(e.to);
            }
        }
    }
    uint32_t maxA = 0;
    for (int u = 0; u < H.n; ++u) {
        if (((U >> u) & 1) && !rev_vis[u]) maxA |= (1u << u);
    }
    return {false, deficit, flow, cov_w, cov_w + flow, minA, maxA};
}

uint32_t lane56_is(const Digraph &H, uint32_t A, int variant = 0) {
    uint32_t rem = A, I = 0;
    while (rem) {
        int best_v = -1;
        long long best_score = -(1LL << 60);
        uint32_t tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            uint32_t outv = (H.out_mask[v] | (1u << v)) & rem;
            uint32_t rv = (H.in_mask[v] & ~outv) & rem;
            long long diff = H.weight(outv) - H.weight(rv);
            if (diff > 0) {
                long long score = (variant == 0) ? diff : (variant == 1 ? -diff : H.w[v]);
                if (best_v == -1 || score > best_score) {
                    best_score = score;
                    best_v = v;
                }
            }
            tmp &= tmp - 1;
        }
        assert(best_v != -1);
        I |= (1u << best_v);
        rem &= ~(H.undir_mask[best_v] | (1u << best_v));
    }
    return I;
}

vector<uint32_t> all_lemma1_is(const Digraph &H, uint32_t A) {
    vector<int> verts;
    for (int u = 0; u < H.n; ++u) if ((A >> u) & 1) verts.push_back(u);
    long long wA = H.weight(A);
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == (int)verts.size()) {
            uint32_t cov = H.closed_out(cur) & A;
            if (2 * H.weight(cov) > wA) res.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!((forb >> v) & 1)) {
            dfs(idx + 1, cur | (1u << v), forb | H.undir_mask[v] | (1u << v));
        }
    };
    dfs(0, 0, 0);
    return res;
}

struct SwapStats {
    int total_runs = 0;
    int cycles = 0;
    int max_steps = 0;
    int cov_w_drops = 0;
    int cov_sz_drops = 0;
    int F_val_drops = 0;
    int F_val_ties = 0;
    int deficit_increases = 0;
};

bool run_swap(const Digraph &H, uint32_t S0, bool use_maxA, int l56_var, SwapStats &st, bool print_first_F_drop = false, bool *printed_F = nullptr) {
    st.total_runs++;
    unordered_set<uint32_t> seen;
    uint32_t S = S0;
    HallResult hr = check_hall(H, S);
    int steps = 0;
    while (!hr.ok) {
        if (seen.count(S)) {
            st.cycles++;
            return false;
        }
        seen.insert(S);
        uint32_t A = use_maxA ? hr.max_violator : hr.min_violator;
        uint32_t IA = lane56_is(H, A, l56_var);
        uint32_t B = S & H.undir_nb(IA);
        uint32_t S_next = (S & ~B) | IA;
        HallResult hr_next = check_hall(H, S_next);
        if (hr_next.cov_w <= hr.cov_w) st.cov_w_drops++;
        if (__builtin_popcount(H.closed_out(S_next)) <= __builtin_popcount(H.closed_out(S))) st.cov_sz_drops++;
        if (hr_next.F_val < hr.F_val) {
            st.F_val_drops++;
            if (print_first_F_drop && printed_F && !(*printed_F)) {
                *printed_F = true;
                cout << "  [F_val DROP] n=" << H.n << " S=" << S << "->S'=" << S_next
                     << " F: " << hr.F_val << " -> " << hr_next.F_val
                     << " cov_w: " << hr.cov_w << " -> " << hr_next.cov_w
                     << " def: " << hr.deficit << " -> " << hr_next.deficit << "\n";
            }
        } else if (hr_next.F_val == hr.F_val) {
            st.F_val_ties++;
        }
        if (hr_next.deficit >= hr.deficit) st.deficit_increases++;
        S = S_next;
        hr = hr_next;
        steps++;
        if (steps > 200) { st.cycles++; return false; }
    }
    st.max_steps = max(st.max_steps, steps);
    return true;
}

Digraph gen_random_digraph(int n, double p_edge, double p_digon, int w_mode, mt19937_64 &rng) {
    Digraph H(n);
    uniform_real_distribution<double> uni(0.0, 1.0);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (uni(rng) < p_edge) {
                if (uni(rng) < p_digon) {
                    H.add_arc(u, v); H.add_arc(v, u);
                } else if (uni(rng) < 0.5) {
                    H.add_arc(u, v);
                } else {
                    H.add_arc(v, u);
                }
            }
        }
    }
    for (int u = 0; u < n; ++u) {
        if (w_mode == 0) H.w[u] = 1;
        else if (w_mode == 1) H.w[u] = 1 + (rng() % 20);
        else {
            int r = rng() % 4;
            H.w[u] = (r == 0 ? 1 : (r == 1 ? 10 : (r == 2 ? 100 : 1000)));
        }
    }
    return H;
}

bool has_any_lemma1_cycle(const Digraph &H, bool use_maxA) {
    int n = H.n;
    vector<uint32_t> iss;
    for (uint32_t m = 0; m < (1u << n); ++m) {
        if (H.is_indep(m)) iss.push_back(m);
    }
    unordered_map<uint32_t, int> id;
    for (int i = 0; i < (int)iss.size(); ++i) id[iss[i]] = i;
    int N = iss.size();
    vector<vector<int>> adj(N);
    for (int i = 0; i < N; ++i) {
        HallResult hr = check_hall(H, iss[i]);
        if (hr.ok) continue;
        uint32_t A = use_maxA ? hr.max_violator : hr.min_violator;
        auto IAs = all_lemma1_is(H, A);
        for (uint32_t IA : IAs) {
            uint32_t B = iss[i] & H.undir_nb(IA);
            uint32_t nxt = (iss[i] & ~B) | IA;
            adj[i].push_back(id[nxt]);
        }
    }
    vector<int> color(N, 0);
    function<bool(int)> dfs = [&](int u) {
        color[u] = 1;
        for (int v : adj[u]) {
            if (color[v] == 1) return true;
            if (color[v] == 0 && dfs(v)) return true;
        }
        color[u] = 2;
        return false;
    };
    for (int i = 0; i < N; ++i) {
        if (color[i] == 0 && dfs(i)) return true;
    }
    return false;
}

Digraph gen_cograph(int n, double p_digon, int w_mode, mt19937_64 &rng) {
    Digraph H(n);
    uniform_real_distribution<double> uni(0.0, 1.0);
    function<void(int, int, bool)> build = [&](int l, int r, bool is_join) {
        int len = r - l;
        if (len <= 1) return;
        int mid = l + 1 + (rng() % (len - 1));
        if (is_join) {
            for (int u = l; u < mid; ++u) {
                for (int v = mid; v < r; ++v) {
                    if (uni(rng) < p_digon) { H.add_arc(u, v); H.add_arc(v, u); }
                    else if (uni(rng) < 0.5) H.add_arc(u, v);
                    else H.add_arc(v, u);
                }
            }
        }
        build(l, mid, !is_join);
        build(mid, r, !is_join);
    };
    build(0, n, true);
    for (int u = 0; u < n; ++u) {
        if (w_mode == 0) H.w[u] = 1;
        else if (w_mode == 1) H.w[u] = 1 + (rng() % 50);
        else {
            int r = rng() % 4;
            H.w[u] = (r == 0 ? 1 : (r == 1 ? 10 : (r == 2 ? 100 : 1000)));
        }
    }
    return H;
}

int main() {
    mt19937_64 rng(42);
    cout << "=== PART 1: Hall-Violator Swap Potential & Cycle Probe ===\n";
    SwapStats st_min, st_max;
    bool printed_F_min = false, printed_F_max = false;
    for (int t = 0; t < 20000; ++t) {
        int n = 5 + (rng() % 11);
        double p = 0.25 + 0.55 * ((rng() % 100) / 100.0);
        double pd = (t % 3 == 0) ? 0.2 : 0.0;
        int wm = t % 3;
        Digraph H = gen_random_digraph(n, p, pd, wm, rng);
        uint32_t S0 = 0, forb = 0;
        vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int v : perm) {
            if (!((forb >> v) & 1)) {
                S0 |= (1u << v);
                forb |= H.undir_mask[v] | (1u << v);
            }
        }
        run_swap(H, S0, false, 0, st_min, true, &printed_F_min);
        run_swap(H, S0, true, 0, st_max, true, &printed_F_max);
    }
    cout << "[minA] runs=" << st_min.total_runs << " cycles=" << st_min.cycles
         << " max_steps=" << st_min.max_steps
         << " cov_w_drops=" << st_min.cov_w_drops
         << " cov_sz_drops=" << st_min.cov_sz_drops
         << " F_drops=" << st_min.F_val_drops
         << " F_ties=" << st_min.F_val_ties
         << " def_inc=" << st_min.deficit_increases << "\n";
    cout << "[maxA] runs=" << st_max.total_runs << " cycles=" << st_max.cycles
         << " max_steps=" << st_max.max_steps
         << " cov_w_drops=" << st_max.cov_w_drops
         << " cov_sz_drops=" << st_max.cov_sz_drops
         << " F_drops=" << st_max.F_val_drops
         << " F_ties=" << st_max.F_val_ties
         << " def_inc=" << st_max.deficit_increases << "\n";

    cout << "\n=== PART 2: Exhaustive ALL-Lemma1-IS State-Graph Cycle Check (n=5..9) ===\n";
    int cyc_minA = 0, cyc_maxA = 0;
    int tested_sg = 3000;
    for (int t = 0; t < tested_sg; ++t) {
        int n = 5 + (t % 5);
        double p = 0.3 + 0.5 * ((rng() % 100) / 100.0);
        double pd = (t % 3 == 0) ? 0.2 : 0.0;
        int wm = t % 3;
        Digraph H = gen_random_digraph(n, p, pd, wm, rng);
        if (has_any_lemma1_cycle(H, false)) {
            cyc_minA++;
            if (cyc_minA == 1) cout << "  FOUND ALL-LEMMA1 CYCLE (minA) at n=" << n << "!\n";
        }
        if (has_any_lemma1_cycle(H, true)) {
            cyc_maxA++;
            if (cyc_maxA == 1) cout << "  FOUND ALL-LEMMA1 CYCLE (maxA) at n=" << n << "!\n";
        }
    }
    cout << "Tested " << tested_sg << " state graphs: cyc_minA=" << cyc_minA << " cyc_maxA=" << cyc_maxA << "\n";

    cout << "\n=== PART 3: Cograph Join Structure & WH-WLQK Probe ===\n";
    int cog_tested = 5000, cog_wh_fail = 0;
    for (int t = 0; t < cog_tested; ++t) {
        int n = 5 + (rng() % 7);
        Digraph H = gen_cograph(n, (t % 3 == 0) ? 0.2 : 0.0, t % 3, rng);
        bool any_pass = false;
        for (uint32_t Q = 1; Q < (1u << n); ++Q) {
            if (!H.is_qk(Q)) continue;
            if (check_hall(H, Q).ok) { any_pass = true; break; }
        }
        if (!any_pass) cog_wh_fail++;
    }
    cout << "Cographs tested=" << cog_tested << " WH-WLQK fails=" << cog_wh_fail << "\n";
    return 0;
}
