#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n = 0) : n(n) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    void toggle_arc(int u, int v) {
        if (has_arc(u, v)) rem_arc(u, v);
        else add_arc(u, v);
    }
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
    int ds[4] = {0, 1, 2, 4};
    for (int d : ds) m |= (1u << (7 + (i + d) % 7));
    return m;
}

int max_indep_bounded(const Digraph &D, int limit) {
    uint32_t adj[32];
    for (int u = 0; u < D.n; ++u) adj[u] = D.out[u] | D.in[u] | (1u << u);
    int best = 0;
    function<void(uint32_t, int)> dfs = [&](uint32_t cand, int sz) {
        if (best > limit) return;
        if (sz + __builtin_popcount(cand) <= best) return;
        if (cand == 0) {
            best = max(best, sz);
            return;
        }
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
    uint32_t n2_QmEi = D.n2(Q_minus_Ei);
    return (Xi & D.in[i]) & ~n2_QmEi;
}

struct QKStats {
    int total_qks = 0;
    int max_avoid_Q = 0;
    int avoidable_kings = 0;
    int cnt_av5 = 0;
    int cnt_av4 = 0;
    vector<uint32_t> qks_av5;
    vector<uint32_t> qks_av4;
};

QKStats analyze_qks(const Digraph &D, int max_qks_cap = 30000) {
    QKStats st;
    uint32_t all_mask = (1u << D.n) - 1;
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    uint32_t adj[32];
    for (int u = 0; u < D.n; ++u) adj[u] = D.out[u] | D.in[u] | (1u << u);
    uint32_t king_avoid_mask = 0;

    uint32_t in2[32], out2[32];
    for (int v = 0; v < D.n; ++v) {
        out2[v] = D.n2(1u << v);
        uint32_t r = (1u << v) | D.in[v];
        uint32_t r2 = r;
        for (int u = 0; u < D.n; ++u) if ((r >> u) & 1u) r2 |= D.in[u];
        in2[v] = r2;
    }

    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t C, uint32_t cov) {
        if (st.total_qks >= max_qks_cap) return;
        uint32_t uncov = all_mask & ~cov;
        if (uncov == 0) {
            st.total_qks++;
            int av = 7 - __builtin_popcount(S & Q_mask);
            if (av > st.max_avoid_Q) st.max_avoid_Q = av;
            if (av >= 4) {
                st.cnt_av4++;
                if (st.qks_av4.size() < 20) st.qks_av4.push_back(S);
            }
            if (av >= 5) {
                st.cnt_av5++;
                if (st.qks_av5.size() < 20) st.qks_av5.push_back(S);
            }
            for (int i = 0; i < 7; ++i) {
                if ((S & E_mask(i)) == 0) king_avoid_mask |= (1u << i);
            }
            return;
        }
        int best_v = -1, best_cnt = 100;
        for (uint32_t m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            int cnt = __builtin_popcount(C & in2[v]);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_v = v;
                if (cnt == 1) break;
            }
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
    st.avoidable_kings = __builtin_popcount(king_avoid_mask);
    return st;
}

Digraph base_paley7(int r_cnt) {
    Digraph D(14 + r_cnt);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i) {
        for (int d : qr) D.add_arc(i, (i + d) % 7);
        D.add_arc(i, 7 + i);
    }
    return D;
}

void print_qk(uint32_t F, int n) {
    cout << "{";
    bool first = true;
    for (int v = 0; v < n; ++v) if ((F >> v) & 1u) {
        if (!first) cout << ",";
        first = false;
        if (v < 7) cout << "u" << v;
        else if (v < 14) cout << "q" << (v - 7);
        else cout << "r" << (v - 14);
    }
    cout << "}";
}

bool is_valid_instance(const Digraph &D, int mode) {
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    for (int r = 14; r < D.n; ++r) {
        if ((D.out[r] & Q_mask) != 0) return false;
        if ((D.in[r] & Q_mask) == 0) return false;
    }
    if (!D.source_free()) return false;
    if (mode == 0) {
        for (int i : {3, 5, 6}) if (get_B_star2(D, i) == 0) return false;
        uint32_t QmE0 = Q_mask & ~E_mask(0);
        if ((D.in[0] & QmE0) != 0) return false;
        if (get_B_star2(D, 0) != 0) return false;
        for (int i : {1, 2, 4}) {
            uint32_t QmEi = Q_mask & ~E_mask(i);
            if ((D.in[i] & QmEi) == 0) return false;
        }
    } else {
        for (int i = 0; i < 7; ++i) if (get_B_star2(D, i) == 0) return false;
    }
    if (max_indep_bounded(D, 7) > 7) return false;
    return true;
}

// Build a (0,0,7) with 7 vertices in B_0**..B_6** having inQ=1 or 2, plus extra vertices in R_in
void test_007_inQ_modes(int inQ_init, int extra_r, int steps, int restarts) {
    int r_cnt = 7 + extra_r;
    mt19937 rng(999 + inQ_init * 100 + extra_r * 10);
    int global_best_score = 1e9;
    Digraph global_best_D;
    QKStats global_best_st;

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

    for (int rep = 0; rep < restarts; ++rep) {
        Digraph D = base_paley7(r_cnt);
        for (int i = 0; i < 7; ++i) {
            int r = 14 + i;
            D.add_arc(r, i);
            if (inQ_init == 1) {
                int c = (i + 1) % 7;
                D.add_arc(7 + c, r);
                D.add_arc(r, c); // avoid alpha=8 on {r, u_c} U (Q\{q_c})
            } else if (inQ_init == 2) {
                D.add_arc(7 + (i + 1) % 7, r);
                D.add_arc(7 + (i + 2) % 7, r);
            }
        }
        for (int e = 0; e < extra_r; ++e) {
            int r = 14 + 7 + e;
            // Connect from all Q so it doesn't increase alpha, and add arcs to all B_i**?
            // Wait: if q_j -> r -> s (s in B_i**), we need q_j in E_i!
            // So give extra_r inQ=1 (e.g. q_e -> r) and r -> u_e
            D.add_arc(7 + (e % 7), r);
            D.add_arc(r, e % 7);
        }
        if (!is_valid_instance(D, 1)) {
            cerr << "Init invalid inQ=" << inQ_init << " extra=" << extra_r << endl;
            continue;
        }
        auto st = analyze_qks(D);
        int cur_score = st.max_avoid_Q * 10000 + st.avoidable_kings * 1000 + min(st.cnt_av5, 999);
        if (cur_score < global_best_score) {
            global_best_score = cur_score;
            global_best_D = D;
            global_best_st = st;
        }
        for (int step = 0; step < steps; ++step) {
            auto [u, v] = arcs[rng() % arcs.size()];
            D.toggle_arc(u, v);
            if (!is_valid_instance(D, 1)) {
                D.toggle_arc(u, v);
                continue;
            }
            auto st2 = analyze_qks(D);
            int sc2 = st2.max_avoid_Q * 10000 + st2.avoidable_kings * 1000 + min(st2.cnt_av5, 999);
            double temp = 1500.0 * pow(0.01, (double)step / steps);
            if (sc2 <= cur_score || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_score - sc2) / temp)) {
                cur_score = sc2;
                st = st2;
                if (cur_score < global_best_score) {
                    global_best_score = cur_score;
                    global_best_D = D;
                    global_best_st = st;
                }
            } else {
                D.toggle_arc(u, v);
            }
        }
    }
    cout << "(0,0,7) inQ_init=" << inQ_init << " extra_r=" << extra_r
         << " | min_max_avoid_Q=" << global_best_st.max_avoid_Q
         << " min_kings=" << global_best_st.avoidable_kings
         << " cnt_av5=" << global_best_st.cnt_av5
         << " cnt_av4=" << global_best_st.cnt_av4 << endl;
    if (!global_best_st.qks_av5.empty()) {
        cout << "  Sample av>=5 QKs: ";
        for (int i = 0; i < min((int)global_best_st.qks_av5.size(), 5); ++i) {
            print_qk(global_best_st.qks_av5[i], global_best_D.n);
            cout << " ";
        }
        cout << endl;
    }
}

// Also test (1,3,3) with inQ=1 and inQ=2 on B_3**, B_5**, B_6**!
void test_133_inQ_modes(int inQ_init, int extra_r, int steps, int restarts) {
    int r_cnt = 3 + extra_r;
    mt19937 rng(777 + inQ_init * 100 + extra_r * 10);
    int global_best_score = 1e9;
    Digraph global_best_D;
    QKStats global_best_st;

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
    for (int q = 7; q < 14; ++q)
        for (int u = 0; u < 7; ++u)
            if (!(u == 0 && !((E_mask(0) >> q) & 1u)))
                arcs.push_back({q, u});

    int ks[3] = {3, 5, 6};
    for (int rep = 0; rep < restarts; ++rep) {
        Digraph D = base_paley7(r_cnt);
        D.add_arc(7 + 6, 1);
        D.add_arc(7 + 5, 2);
        D.add_arc(7 + 3, 4);
        for (int t = 0; t < 3; ++t) {
            int r = 14 + t, a = ks[t];
            D.add_arc(r, a);
            if (inQ_init == 1) {
                int c = (a + 1) % 7;
                D.add_arc(7 + c, r);
                D.add_arc(r, c);
            } else if (inQ_init == 2) {
                D.add_arc(7 + (a + 1) % 7, r);
                D.add_arc(7 + (a + 2) % 7, r);
            }
        }
        for (int e = 0; e < extra_r; ++e) {
            int r = 14 + 3 + e;
            D.add_arc(7 + (e % 7), r);
            D.add_arc(r, e % 7);
        }
        if (!is_valid_instance(D, 0)) {
            cerr << "Init invalid (1,3,3) inQ=" << inQ_init << " extra=" << extra_r << endl;
            continue;
        }
        auto st = analyze_qks(D);
        int cur_score = st.max_avoid_Q * 10000 + st.avoidable_kings * 1000 + min(st.cnt_av5, 999);
        if (cur_score < global_best_score) {
            global_best_score = cur_score;
            global_best_D = D;
            global_best_st = st;
        }
        for (int step = 0; step < steps; ++step) {
            auto [u, v] = arcs[rng() % arcs.size()];
            D.toggle_arc(u, v);
            if (!is_valid_instance(D, 0)) {
                D.toggle_arc(u, v);
                continue;
            }
            auto st2 = analyze_qks(D);
            int sc2 = st2.max_avoid_Q * 10000 + st2.avoidable_kings * 1000 + min(st2.cnt_av5, 999);
            double temp = 1500.0 * pow(0.01, (double)step / steps);
            if (sc2 <= cur_score || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_score - sc2) / temp)) {
                cur_score = sc2;
                st = st2;
                if (cur_score < global_best_score) {
                    global_best_score = cur_score;
                    global_best_D = D;
                    global_best_st = st;
                }
            } else {
                D.toggle_arc(u, v);
            }
        }
    }
    cout << "(1,3,3) inQ_init=" << inQ_init << " extra_r=" << extra_r
         << " | min_max_avoid_Q=" << global_best_st.max_avoid_Q
         << " min_kings=" << global_best_st.avoidable_kings
         << " cnt_av5=" << global_best_st.cnt_av5
         << " cnt_av4=" << global_best_st.cnt_av4 << endl;
    if (!global_best_st.qks_av5.empty()) {
        cout << "  Sample av>=5 QKs: ";
        for (int i = 0; i < min((int)global_best_st.qks_av5.size(), 5); ++i) {
            print_qk(global_best_st.qks_av5[i], global_best_D.n);
            cout << " ";
        }
        cout << endl;
    }
}

int main() {
    test_133_inQ_modes(1, 0, 1500, 6);
    test_133_inQ_modes(2, 0, 1500, 6);
    test_133_inQ_modes(1, 2, 1500, 6);
    test_007_inQ_modes(1, 0, 1500, 5);
    test_007_inQ_modes(2, 0, 1500, 5);
    test_007_inQ_modes(1, 1, 1500, 4);
    return 0;
}
