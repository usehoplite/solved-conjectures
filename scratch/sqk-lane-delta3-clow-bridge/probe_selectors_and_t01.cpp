#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
};

struct VStat {
    int s_sz, e_sz, d_out, d_in;
    bool v_in;
    int m_str, m_t1;
};

vector<VStat> compute_stats(const Digraph& g) {
    int n = g.n;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<VStat> st(n);
    for (int v = 0; v < n; ++v) {
        st[v].d_out = g.d_out(v);
        st[v].d_in = g.d_in(v);
        uint64_t np = g.out[v] | (1ULL << v);
        uint64_t R = all & ~np;
        uint64_t S = 0, rem = R;
        while (rem) {
            int u = __builtin_ctzll(rem); rem &= rem - 1;
            if ((g.in[u] & ~np) == 0) S |= (1ULL << u);
        }
        uint64_t nps = 0, srem = S;
        while (srem) {
            int u = __builtin_ctzll(srem); srem &= srem - 1;
            nps |= g.out[u];
        }
        bool vin = (nps >> v) & 1ULL;
        uint64_t E = (g.out[v] | nps) & ~(1ULL << v);
        st[v].s_sz = __builtin_popcountll(S);
        st[v].e_sz = __builtin_popcountll(E);
        st[v].v_in = vin;
        st[v].m_str = st[v].e_sz - st[v].s_sz - 1;
        st[v].m_t1 = st[v].e_sz - st[v].s_sz - 1 + (vin ? 2 : 0);
    }
    return st;
}

// Selectors on sink-free 2 <= d+ <= 3 (digons allowed):
// 0: argmin (|S(v)|, -d+(v), -d-(v))
// 1: argmin (|S(v)| - d+(v))
// 2: argmin (|S(v)| - d+(v), -d-(v))
// 3: argmax d-(v)
// 4: argmin |S(v)| broken by max d-(v)
void test_selector(const string& name, int sel, bool oriented, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_m = 1e9;
    Digraph best_g;
    long long evals = 0;
    vector<int> ns = {6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24};

    auto eval = [&](const Digraph& g, int& raw) {
        auto st = compute_stats(g);
        int n = g.n;
        vector<int> chosen;
        if (sel == 0) {
            tuple<int,int,int> best_key = {1e9, 1e9, 1e9};
            for (int v = 0; v < n; ++v) {
                tuple<int,int,int> k = {st[v].s_sz, -st[v].d_out, -st[v].d_in};
                if (k < best_key) { best_key = k; chosen = {v}; }
                else if (k == best_key) chosen.push_back(v);
            }
        } else if (sel == 1) {
            int bk = 1e9;
            for (int v = 0; v < n; ++v) {
                int k = st[v].s_sz - st[v].d_out;
                if (k < bk) { bk = k; chosen = {v}; }
                else if (k == bk) chosen.push_back(v);
            }
        } else if (sel == 2) {
            pair<int,int> bk = {1e9, 1e9};
            for (int v = 0; v < n; ++v) {
                pair<int,int> k = {st[v].s_sz - st[v].d_out, -st[v].d_in};
                if (k < bk) { bk = k; chosen = {v}; }
                else if (k == bk) chosen.push_back(v);
            }
        } else if (sel == 3) {
            int bk = -1e9;
            for (int v = 0; v < n; ++v) {
                if (st[v].d_in > bk) { bk = st[v].d_in; chosen = {v}; }
                else if (st[v].d_in == bk) chosen.push_back(v);
            }
        } else {
            pair<int,int> bk = {1e9, 1e9};
            for (int v = 0; v < n; ++v) {
                pair<int,int> k = {st[v].s_sz, -st[v].d_in};
                if (k < bk) { bk = k; chosen = {v}; }
                else if (k == bk) chosen.push_back(v);
            }
        }
        int wm = 1e9, sum = 0;
        for (int v : chosen) { wm = min(wm, st[v].m_t1); sum += st[v].m_t1; }
        raw = wm;
        return wm * 100.0 + (double)sum / chosen.size();
    };

    for (int n : ns) {
        for (int r = 0; r < 20; ++r) {
            Digraph g(n);
            for (int i = 0; i < n; ++i) {
                g.add_arc(i, (i + 1) % n);
                g.add_arc(i, (i + 2) % n);
            }
            for (int i = 0; i < n; ++i) {
                if (rng() & 1) {
                    int j = rng() % n;
                    if (j != i && !g.has_arc(i, j) && (!oriented || !g.has_arc(j, i)))
                        g.add_arc(i, j);
                }
            }
            int raw; double cur = eval(g, raw); evals++;
            if (raw < best_m) { best_m = raw; best_g = g; }
            for (int step = 0; step < 3000; ++step) {
                double T = 3.0 * pow(0.02, (double)step / 3000.0);
                Digraph ng = g;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool ok = false;
                if (ng.has_arc(u, v)) {
                    if (ng.d_out(u) > 2 && ng.d_in(v) > 1) { ng.del_arc(u, v); ok = true; }
                } else {
                    if (ng.d_out(u) < 3 && (!oriented || !ng.has_arc(v, u))) { ng.add_arc(u, v); ok = true; }
                }
                if (!ok) continue;
                int nraw; double nv = eval(ng, nraw); evals++;
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    g = std::move(ng); cur = nv;
                    if (nraw < best_m) { best_m = nraw; best_g = g; }
                }
            }
        }
    }
    cout << "[" << name << "] evals=" << evals << " best_m_t1=" << best_m << " (n=" << best_g.n << ")\n";
}

// Target 2: T01-SQK SA on even-order AND odd-order Delta^-(H) <= 3
int count_t01_fails(const Digraph& g, int& first_fail) {
    int n = g.n;
    int lim = n / 2;
    uint64_t all = (1ULL << n) - 1ULL;
    vector<uint64_t> n2(n, 0), adj(n, 0);
    for (int v = 0; v < n; ++v) {
        uint64_t np = g.out[v] | (1ULL << v);
        uint64_t reach2 = np, m = g.out[v];
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; reach2 |= g.out[u]; }
        n2[v] = reach2;
        adj[v] = g.out[v] | g.in[v] | (1ULL << v);
    }
    uint64_t covered_u = 0;
    function<void(uint64_t, uint64_t, uint64_t, uint64_t, int)> dfs =
        [&](uint64_t qmask, uint64_t forbidden, uint64_t cov2, uint64_t np_mask, int sz) {
        if (covered_u == all) return;
        if (cov2 == all) {
            covered_u |= np_mask;
            if (sz < lim) {
                uint64_t avail = all & ~forbidden;
                while (avail && covered_u != all) {
                    int v = __builtin_ctzll(avail); avail &= avail - 1;
                    covered_u |= (np_mask | g.out[v] | (1ULL << v));
                }
            }
            return;
        }
        if (sz >= lim) return;
        uint64_t uncov = all & ~cov2;
        int best_cnt = 1e9;
        uint64_t best_cands = 0, tmp = uncov;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            uint64_t cands = 0, avail = all & ~forbidden;
            while (avail) {
                int v = __builtin_ctzll(avail); avail &= avail - 1;
                if ((n2[v] >> u) & 1ULL) cands |= (1ULL << v);
            }
            int cnt = __builtin_popcountll(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        uint64_t rem = best_cands, extra = 0;
        while (rem && covered_u != all) {
            int v = __builtin_ctzll(rem); rem &= rem - 1;
            dfs(qmask | (1ULL << v), forbidden | adj[v] | extra,
                cov2 | n2[v], np_mask | g.out[v] | (1ULL << v), sz + 1);
            extra |= (1ULL << v);
        }
    };
    dfs(0, 0, 0, 0, 0);
    uint64_t missed = all & ~covered_u;
    first_fail = missed ? __builtin_ctzll(missed) : -1;
    return __builtin_popcountll(missed);
}

void test_t01_sa(const string& name, const vector<int>& ns, bool oriented, bool sink_free, uint64_t seed) {
    mt19937_64 rng(seed);
    int max_fails = 0;
    Digraph best_g;
    int best_fu = -1;
    long long evals = 0;
    for (int n : ns) {
        for (int r = 0; r < 15; ++r) {
            Digraph g(n);
            for (int i = 0; i < n; ++i) g.add_arc(i, (i + 1) % n);
            int extra = rng() % (2 * n + 1);
            for (int t = 0; t < extra; ++t) {
                int u = rng() % n, v = rng() % n;
                if (u == v || g.has_arc(u, v) || g.d_in(v) >= 3) continue;
                if (oriented && g.has_arc(v, u)) continue;
                g.add_arc(u, v);
            }
            int fu; int cur = count_t01_fails(g, fu); evals++;
            if (cur > max_fails) { max_fails = cur; best_g = g; best_fu = fu; }
            for (int step = 0; step < 300; ++step) {
                Digraph ng = g;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool ok = false;
                if (ng.has_arc(u, v)) {
                    if (ng.d_in(v) > 1 && (!sink_free || ng.d_out(u) > 1)) { ng.del_arc(u, v); ok = true; }
                } else {
                    if (ng.d_in(v) < 3 && (!oriented || !ng.has_arc(v, u))) { ng.add_arc(u, v); ok = true; }
                }
                if (!ok) continue;
                int nfu; int nv = count_t01_fails(ng, nfu); evals++;
                if (nv >= cur || (rng() % 5 == 0)) {
                    g = std::move(ng); cur = nv;
                    if (nv > max_fails) { max_fails = nv; best_g = g; best_fu = nfu; }
                }
            }
        }
    }
    cout << "[" << name << "] evals=" << evals << " max_t01_fails=" << max_fails;
    if (max_fails > 0) {
        cout << " (n=" << best_g.n << ", fail_u=" << best_fu << ")\n";
        for (int u = 0; u < best_g.n; ++u) {
            cout << "  " << u << " (d-=" << best_g.d_in(u) << ", d+=" << best_g.d_out(u) << "):";
            for (int v = 0; v < best_g.n; ++v) if (best_g.has_arc(u, v)) cout << " " << v;
            cout << "\n";
        }
    } else cout << "\n";
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    test_selector("SEL0_ARGMIN_S_MAX_DP_MAX_DM_DIG", 0, false, 801);
    test_selector("SEL1_ARGMIN_S_MINUS_DP_DIG",      1, false, 802);
    test_selector("SEL2_ARGMIN_S_MINUS_DP_DM_DIG",   2, false, 803);
    test_selector("SEL3_ARGMAX_DM_DIG",              3, false, 804);
    test_selector("SEL4_ARGMIN_S_MAX_DM_DIG",        4, false, 805);
    test_selector("SEL1_ARGMIN_S_MINUS_DP_ORI",      1, true,  806);

    test_t01_sa("T01_EVEN_DELTA_IN_LE3_ORI", {6, 8, 10, 12, 14}, true,  false, 901);
    test_t01_sa("T01_EVEN_DELTA_IN_LE3_DIG", {6, 8, 10, 12, 14}, false, false, 902);
    test_t01_sa("T01_ODD_DELTA_IN_LE3_ORI",  {5, 7, 9, 11, 13},  true,  false, 903);
    test_t01_sa("T01_ODD_DELTA_IN_LE3_DIG",  {5, 7, 9, 11, 13},  false, false, 904);
    return 0;
}
