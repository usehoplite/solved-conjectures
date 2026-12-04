#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 14;

struct Digraph {
    int n;
    uint32_t out[MAXN];
    uint32_t in[MAXN];
};

bool is_sf(const Digraph& g) {
    for (int i = 0; i < g.n; ++i) if (g.in[i] == 0) return false;
    return true;
}

int max_out_deg(const Digraph& g) {
    int d = 0;
    for (int i = 0; i < g.n; ++i) d = max(d, __builtin_popcount(g.out[i]));
    return d;
}

void enum_qks(const Digraph& g, int idx, uint32_t cur, uint32_t forbid, vector<uint32_t>& qks) {
    if (idx == g.n) {
        if (cur == 0) return;
        uint32_t r1 = cur;
        uint32_t t = cur;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r1 |= g.out[u]; }
        uint32_t r2 = r1;
        t = r1 & ~cur;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r2 |= g.out[u]; }
        if (r2 == ((1u << g.n) - 1)) qks.push_back(cur);
        return;
    }
    enum_qks(g, idx + 1, cur, forbid, qks);
    if (!((forbid >> idx) & 1)) {
        enum_qks(g, idx + 1, cur | (1u << idx), forbid | g.out[idx] | g.in[idx] | (1u << idx), qks);
    }
}

bool has_2_disjoint_qks(const Digraph& g) {
    vector<uint32_t> qks;
    enum_qks(g, 0, 0, 0, qks);
    int m = qks.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0) return true;
        }
    }
    return false;
}

int compute_alpha(const Digraph& g) {
    int best = 0;
    function<void(int, int, uint32_t)> dfs = [&](int idx, int sz, uint32_t forb) {
        if (sz + (g.n - idx) <= best) return;
        if (idx == g.n) { best = max(best, sz); return; }
        if (!((forb >> idx) & 1)) {
            dfs(idx + 1, sz + 1, forb | g.out[idx] | g.in[idx] | (1u << idx));
        }
        dfs(idx + 1, sz, forb);
    };
    dfs(0, 0, 0);
    return best;
}

void print_graph(const string& tag, const Digraph& g) {
    cout << "FAIL " << tag << " n=" << g.n << " arcs=[";
    bool first = true;
    for (int i = 0; i < g.n; ++i) {
        for (int j = 0; j < g.n; ++j) {
            if ((g.out[i] >> j) & 1) {
                if (!first) cout << ",";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
        }
    }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(998244353ULL);
    auto t0 = chrono::steady_clock::now();

    int cnt_dminus2 = 0, fail_dminus2 = 0;
    for (int it = 0; it < 200000; ++it) {
        if (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() >= 7) break;
        int n = 4 + (rng() % 9); // 4..12
        Digraph g{}; g.n = n;
        int p2 = 20 + (rng() % 80);
        for (int v = 0; v < n; ++v) {
            int deg = ((int)(rng() % 100) < p2) ? 2 : 1;
            int u1 = rng() % (n - 1); if (u1 >= v) u1++;
            g.in[v] |= (1u << u1); g.out[u1] |= (1u << v);
            if (deg == 2 && n >= 3) {
                int u2 = rng() % (n - 2);
                int c = 0;
                for (int x = 0; x < n; ++x) {
                    if (x == v || x == u1) continue;
                    if (c == u2) { g.in[v] |= (1u << x); g.out[x] |= (1u << v); break; }
                    c++;
                }
            }
        }
        cnt_dminus2++;
        if (!has_2_disjoint_qks(g)) {
            fail_dminus2++;
            if (fail_dminus2 <= 3) print_graph("Delta^-<=2", g);
        }
    }

    int cnt_dplus2 = 0, fail_dplus2 = 0;
    auto t1 = chrono::steady_clock::now();
    for (int it = 0; it < 400000; ++it) {
        if (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t1).count() >= 7) break;
        int n = 4 + (rng() % 9); // 4..12
        Digraph g{}; g.n = n;
        bool ok = true;
        int sinks = rng() % (n / 2 + 1);
        int non_sinks = n - sinks;
        if (2 * non_sinks < n) continue;
        for (int v = 0; v < n; ++v) {
            vector<int> cand;
            for (int u = 0; u < non_sinks; ++u) {
                if (u != v && __builtin_popcount(g.out[u]) < 2) cand.push_back(u);
            }
            if (cand.empty()) { ok = false; break; }
            int u = cand[rng() % cand.size()];
            g.out[u] |= (1u << v); g.in[v] |= (1u << u);
        }
        if (!ok) continue;
        for (int u = 0; u < non_sinks; ++u) {
            while (__builtin_popcount(g.out[u]) < 2 && (rng() % 3 != 0)) {
                int v = rng() % n;
                if (v == u || ((g.out[u] >> v) & 1)) break;
                g.out[u] |= (1u << v); g.in[v] |= (1u << u);
            }
        }
        if (!is_sf(g) || max_out_deg(g) > 2) continue;
        cnt_dplus2++;
        if (!has_2_disjoint_qks(g)) {
            fail_dplus2++;
            if (fail_dplus2 <= 3) print_graph("Delta^+<=2", g);
        }
    }

    int cnt_a3 = 0, fail_a3 = 0;
    auto t2 = chrono::steady_clock::now();
    for (int it = 0; it < 300000; ++it) {
        if (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t2).count() >= 7) break;
        int n = 5 + (rng() % 7); // 5..11
        Digraph g{}; g.n = n;
        int mode = rng() % 3;
        if (mode == 0) {
            int part[MAXN];
            for (int i = 0; i < n; ++i) part[i] = rng() % 3;
            bool digon = (rng() % 3 == 0);
            int cross_pct = 10 + (rng() % 70);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (part[i] != part[j] && (int)(rng() % 100) >= cross_pct) continue;
                    int r = rng() % (digon ? 8 : 2);
                    if (digon && r == 0) {
                        g.out[i] |= (1u << j); g.in[j] |= (1u << i);
                        g.out[j] |= (1u << i); g.in[i] |= (1u << j);
                    } else if (r & 1) {
                        g.out[i] |= (1u << j); g.in[j] |= (1u << i);
                    } else {
                        g.out[j] |= (1u << i); g.in[i] |= (1u << j);
                    }
                }
            }
        } else {
            int k = max(3, n - 3);
            n = k + 3; g.n = n;
            for (int i = 0; i < k; ++i) {
                for (int j = i + 1; j < k; ++j) {
                    if (rng() & 1) { g.out[i] |= (1u << j); g.in[j] |= (1u << i); }
                    else { g.out[j] |= (1u << i); g.in[i] |= (1u << j); }
                }
            }
            for (int s = k; s < n; ++s) {
                for (int i = 0; i < k; ++i) {
                    if ((rng() % 100) < 40) { g.out[i] |= (1u << s); g.in[s] |= (1u << i); }
                }
            }
        }
        if (!is_sf(g)) continue;
        if (compute_alpha(g) > 3) continue;
        cnt_a3++;
        if (!has_2_disjoint_qks(g)) {
            fail_a3++;
            if (fail_a3 <= 3) print_graph("alpha<=3", g);
        }
    }

    cout << "Delta^-<=2: tested=" << cnt_dminus2 << " fails=" << fail_dminus2 << "\n";
    cout << "Delta^+<=2: tested=" << cnt_dplus2 << " fails=" << fail_dplus2 << "\n";
    cout << "alpha<=3:   tested=" << cnt_a3 << " fails=" << fail_a3 << "\n";
    return 0;
}
