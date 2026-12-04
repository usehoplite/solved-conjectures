#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n = 0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    void toggle_arc(int u, int v) { if (has_arc(u, v)) rem_arc(u, v); else add_arc(u, v); }
    uint32_t n2(uint32_t S) const {
        uint32_t n1 = S;
        for (int u = 0; u < n; ++u) if ((S >> u) & 1u) n1 |= out[u];
        uint32_t r = n1;
        for (int u = 0; u < n; ++u) if ((n1 >> u) & 1u) r |= out[u];
        return r;
    }
    bool source_free() const {
        for (int u = 0; u < n; ++u) if (in[u] == 0) return false;
        return true;
    }
};

static uint32_t E_mask(int i) {
    uint32_t m = 0;
    for (int d : {0, 1, 2, 4}) m |= (1u << (7 + (i + d) % 7));
    return m;
}

int max_indep_bounded(const Digraph &D, int limit) {
    uint32_t adj[32];
    for (int u = 0; u < D.n; ++u) adj[u] = D.out[u] | D.in[u] | (1u << u);
    int best = 0;
    function<void(uint32_t, int)> dfs = [&](uint32_t cand, int sz) {
        if (best > limit) return;
        if (sz + __builtin_popcount(cand) <= best) return;
        if (cand == 0) { best = max(best, sz); return; }
        int best_v = -1, best_d = -1;
        for (uint32_t m = cand; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            int d = __builtin_popcount(cand & adj[v]);
            if (d > best_d) { best_d = d; best_v = v; }
        }
        dfs(cand & ~adj[best_v], sz + 1);
        dfs(cand & ~(1u << best_v), sz);
    };
    dfs((1u << D.n) - 1, 0);
    return best;
}

uint32_t get_B_star2(const Digraph &D, int i) {
    uint32_t all_mask = (1u << D.n) - 1;
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    uint32_t Xi = all_mask & ~D.n2(1u << i);
    uint32_t Q_minus_Ei = Q_mask & ~E_mask(i);
    return (Xi & D.in[i]) & ~D.n2(Q_minus_Ei);
}

struct Stats { int max_av = 0, cnt_av7 = 0, cnt_av6 = 0, cnt_av5 = 0; };

Stats analyze(const Digraph &D, int cap = 20000) {
    Stats st;
    uint32_t all_mask = (1u << D.n) - 1;
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    uint32_t adj[32], out2[32], in2[32];
    for (int v = 0; v < D.n; ++v) {
        adj[v] = D.out[v] | D.in[v] | (1u << v);
        out2[v] = D.n2(1u << v);
        uint32_t r = (1u << v) | D.in[v];
        uint32_t r2 = r;
        for (int u = 0; u < D.n; ++u) if ((r >> u) & 1u) r2 |= D.in[u];
        in2[v] = r2;
    }
    int qks = 0;
    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t C, uint32_t cov) {
        if (qks >= cap) return;
        uint32_t uncov = all_mask & ~cov;
        if (uncov == 0) {
            qks++;
            int av = 7 - __builtin_popcount(S & Q_mask);
            if (av > st.max_av) st.max_av = av;
            if (av == 7) st.cnt_av7++;
            if (av >= 6) st.cnt_av6++;
            if (av >= 5) st.cnt_av5++;
            return;
        }
        int best_v = -1, best_cnt = 100;
        for (uint32_t m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            int cnt = __builtin_popcount(C & in2[v]);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_v = v; if (cnt == 1) break; }
        }
        uint32_t opts = C & in2[best_v];
        uint32_t curC = C;
        for (uint32_t m = opts; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            dfs(S | (1u << u), curC & ~adj[u], cov | out2[u]);
            curC &= ~(1u << u);
        }
    };
    dfs(0, all_mask, 0);
    return st;
}

Digraph base_paley7(int r_cnt) {
    Digraph D(14 + r_cnt);
    for (int i = 0; i < 7; ++i) {
        for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
        D.add_arc(i, 7 + i);
    }
    return D;
}

bool is_valid_007(const Digraph &D) {
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    for (int r = 14; r < D.n; ++r) {
        if ((D.out[r] & Q_mask) != 0) return false;
        if ((D.in[r] & Q_mask) == 0) return false;
    }
    if (!D.source_free()) return false;
    for (int i = 0; i < 7; ++i) if (get_B_star2(D, i) == 0) return false;
    return max_indep_bounded(D, 7) <= 7;
}

void search_007(int r_cnt, int steps, int restarts) {
    mt19937 rng(7777 + r_cnt);
    vector<pair<int,int>> arcs;
    for (int q = 7; q < 14; ++q)
        for (int r = 14; r < 14 + r_cnt; ++r)
            arcs.push_back({q, r});
    for (int r = 14; r < 14 + r_cnt; ++r) {
        for (int u = 0; u < 7; ++u) {
            arcs.push_back({r, u});
            arcs.push_back({u, r});
        }
        for (int r2 = 14; r2 < 14 + r_cnt; ++r2)
            if (r != r2) arcs.push_back({r, r2});
    }
    int best_sc = 1e9;
    Stats best_st;
    for (int rep = 0; rep < restarts; ++rep) {
        Digraph D = base_paley7(r_cnt);
        if (r_cnt < 7) {
            // Use overlapping B_i** with c = 0, 1, 3, ...
            int cs[6] = {0, 1, 3, 2, 4, 5};
            for (int t = 0; t < r_cnt; ++t) {
                int r = 14 + t, c = cs[t];
                D.add_arc(7 + c, r);
                D.add_arc(r, c);
                for (int d : {3, 5, 6}) D.add_arc(r, (c + d) % 7);
            }
        } else {
            for (int t = 0; t < 7; ++t) {
                int r = 14 + t;
                D.add_arc(r, t);
                int mode = rep % 2; // 0: inQ=1, 1: inQ=2
                if (mode == 0) {
                    int c = (t + 1) % 7;
                    D.add_arc(7 + c, r);
                    D.add_arc(r, c);
                } else {
                    D.add_arc(7 + (t + 1) % 7, r);
                    D.add_arc(7 + (t + 2) % 7, r);
                }
            }
            for (int t = 7; t < r_cnt; ++t) {
                int r = 14 + t;
                for (int q = 7; q < 14; ++q) D.add_arc(q, r);
                for (int s = 14; s < r; ++s) D.add_arc(s, r);
            }
        }
        if (!is_valid_007(D)) continue;
        auto st = analyze(D);
        int cur = st.max_av * 100000 + min(st.cnt_av7, 999) * 100 + min(st.cnt_av6, 99);
        if (cur < best_sc) { best_sc = cur; best_st = st; }
        for (int step = 0; step < steps; ++step) {
            // Allow 1-arc or 2-arc moves!
            int k = (rng() % 3 == 0) ? 2 : 1;
            pair<int,int> mv[2];
            for (int j = 0; j < k; ++j) {
                mv[j] = arcs[rng() % arcs.size()];
                D.toggle_arc(mv[j].first, mv[j].second);
            }
            if (!is_valid_007(D)) {
                for (int j = k - 1; j >= 0; --j) D.toggle_arc(mv[j].first, mv[j].second);
                continue;
            }
            auto st2 = analyze(D);
            int sc2 = st2.max_av * 100000 + min(st2.cnt_av7, 999) * 100 + min(st2.cnt_av6, 99);
            double temp = 5000.0 * pow(0.005, (double)step / steps);
            if (sc2 <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - sc2) / temp)) {
                cur = sc2; st = st2;
                if (cur < best_sc) { best_sc = cur; best_st = st; }
            } else {
                for (int j = k - 1; j >= 0; --j) D.toggle_arc(mv[j].first, mv[j].second);
            }
        }
    }
    cout << "(0,0,7) r=" << r_cnt << " | min_max_av=" << best_st.max_av
         << " cnt_av7=" << best_st.cnt_av7 << " cnt_av6=" << best_st.cnt_av6
         << " cnt_av5=" << best_st.cnt_av5 << endl;
}

int main() {
    for (int r : {3, 4, 5, 6, 7}) search_007(r, 2500, 8);
    return 0;
}
