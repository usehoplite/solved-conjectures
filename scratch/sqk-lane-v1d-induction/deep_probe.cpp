#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
    Digraph(int n_=0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool source_free() const {
        for (int u = 0; u < n; ++u) if (in[u] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int u = 0; u < n; ++u) if (out[u] == 0) return false;
        return true;
    }
    bool oriented() const {
        for (int u = 0; u < n; ++u) if (out[u] & in[u]) return false;
        return true;
    }
    bool is_cycle_union() const {
        for (int u = 0; u < n; ++u) {
            if (__builtin_popcount(in[u]) != 1 || __builtin_popcount(out[u]) != 1) return false;
        }
        return true;
    }
    bool weakly_connected() const {
        if (n <= 1) return true;
        uint32_t all = (1u << n) - 1, vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = (out[u] | in[u]) & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == all;
    }
    bool strongly_connected() const {
        if (n <= 1) return true;
        uint32_t all = (1u << n) - 1;
        for (int dir = 0; dir < 2; ++dir) {
            uint32_t vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = (dir == 0 ? out[u] : in[u]) & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all) return false;
        }
        return true;
    }
};

struct QKResult {
    int min_qk;
    int worst_v1d;
    int worst_v1d_v;
    int worst_v1d_out;
    int worst_vavoid;
    int worst_vavoid_v;
    bool v1d_2_ok;
    int num_small;
    int min_v1d_cnt;
};

struct FastQKSolver {
    const Digraph* D;
    int n, cap;
    uint32_t all_mask;
    uint32_t adj[28];
    uint32_t reach2[28];
    int min_qk;
    int num_small;
    int best_v1d[28];
    int best_v1d_out[28];
    int best_vavoid[28];
    int cnt_v1d[28];
    vector<uint32_t> small_dom1;
    bool track_pairs;

    void dfs(int idx, uint32_t curQ, int sz, uint32_t banned, uint32_t dom1, uint32_t dom2) {
        if (dom2 == all_mask) {
            if (sz < min_qk) min_qk = sz;
            if (sz <= cap) {
                num_small++;
                if (track_pairs) small_dom1.push_back(dom1);
            }
            uint32_t outq = dom1 & ~curQ;
            for (int v = 0; v < n; ++v) {
                uint32_t bit = 1u << v;
                if (dom1 & bit) {
                    if (sz < best_v1d[v]) best_v1d[v] = sz;
                    if (sz <= cap) cnt_v1d[v]++;
                }
                if (outq & bit) {
                    if (sz < best_v1d_out[v]) best_v1d_out[v] = sz;
                }
                if (!(curQ & bit)) {
                    if (sz < best_vavoid[v]) best_vavoid[v] = sz;
                }
            }
            if (sz >= cap + 1) return;
        }
        if (sz >= cap + 1) return;
        uint32_t rem_cov = dom2;
        for (int v = idx; v < n; ++v) {
            if (!(banned & (1u << v))) rem_cov |= reach2[v];
        }
        if (rem_cov != all_mask) return;

        for (int v = idx; v < n; ++v) {
            if (banned & (1u << v)) continue;
            dfs(v + 1, curQ | (1u << v), sz + 1, banned | (1u << v) | adj[v],
                dom1 | (1u << v) | D->out[v], dom2 | reach2[v]);
        }
    }

    QKResult solve(const Digraph& d, bool check_pairs = false) {
        D = &d;
        n = d.n;
        cap = n / 2;
        all_mask = (1u << n) - 1;
        track_pairs = check_pairs;
        small_dom1.clear();
        for (int i = 0; i < n; ++i) {
            adj[i] = d.out[i] | d.in[i];
            uint32_t r = (1u << i) | d.out[i];
            uint32_t o = d.out[i];
            while (o) {
                int j = __builtin_ctz(o); o &= o - 1;
                r |= d.out[j];
            }
            reach2[i] = r;
            best_v1d[i] = cap + 2;
            best_v1d_out[i] = cap + 2;
            best_vavoid[i] = cap + 2;
            cnt_v1d[i] = 0;
        }
        min_qk = cap + 2;
        num_small = 0;
        dfs(0, 0, 0, 0, 0, 0);

        QKResult r;
        r.min_qk = min_qk;
        r.num_small = num_small;
        r.worst_v1d = 0; r.worst_v1d_v = 0;
        r.worst_v1d_out = 0;
        r.worst_vavoid = 0; r.worst_vavoid_v = 0;
        r.min_v1d_cnt = 1000000000;
        for (int v = 0; v < n; ++v) {
            if (best_v1d[v] > r.worst_v1d) { r.worst_v1d = best_v1d[v]; r.worst_v1d_v = v; }
            if (best_v1d_out[v] > r.worst_v1d_out) r.worst_v1d_out = best_v1d_out[v];
            if (best_vavoid[v] > r.worst_vavoid) { r.worst_vavoid = best_vavoid[v]; r.worst_vavoid_v = v; }
            if (cnt_v1d[v] < r.min_v1d_cnt) r.min_v1d_cnt = cnt_v1d[v];
        }
        r.v1d_2_ok = true;
        if (check_pairs) {
            for (int u = 0; u < n && r.v1d_2_ok; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    uint32_t pm = (1u << u) | (1u << v);
                    bool ok = false;
                    for (uint32_t d1 : small_dom1) {
                        if ((d1 & pm) == pm) { ok = true; break; }
                    }
                    if (!ok) { r.v1d_2_ok = false; break; }
                }
            }
        }
        return r;
    }
};

void exhaustive_n6_vavoid_all_digraphs() {
    cout << "=== 1. EXACT EXHAUSTIVE V-AVOID AT n=6 (ALL 2^30 DIGRAPHS, INCL. DIGONS) ===\n";
    vector<pair<int,int>> arcs;
    for (int u = 0; u < 5; ++u)
        for (int v = 0; v < 5; ++v)
            if (u != v) arcs.push_back({u, v});

    uint32_t all5 = 31;
    uint64_t H_with_bad = 0;
    uint64_t D_checked = 0;
    uint64_t vavoid_fails_all = 0;
    uint64_t vavoid_fails_ori = 0;
    bool shown_all = false, shown_ori = false;

    for (uint32_t mask = 0; mask < (1u << 20); ++mask) {
        uint32_t out[5] = {0,0,0,0,0};
        uint32_t in[5] = {0,0,0,0,0};
        for (int e = 0; e < 20; ++e) {
            if ((mask >> e) & 1u) {
                int u = arcs[e].first, v = arcs[e].second;
                out[u] |= (1u << v);
                in[v] |= (1u << u);
            }
        }
        uint32_t reach2[5];
        for (int i = 0; i < 5; ++i) {
            uint32_t r = (1u << i) | out[i];
            uint32_t o = out[i];
            while (o) { int j = __builtin_ctz(o); o &= o - 1; r |= out[j]; }
            reach2[i] = r;
        }
        uint32_t dom1_union = 0;
        for (uint32_t q = 1; q < 32; ++q) {
            if (__builtin_popcount(q) > 3) continue;
            uint32_t oq = 0, r2 = 0;
            uint32_t t = q;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                oq |= out[u];
                r2 |= reach2[u];
            }
            if ((oq & q) == 0 && r2 == all5) {
                dom1_union |= (q | oq);
                if (dom1_union == all5) break;
            }
        }
        uint32_t bad = all5 & ~dom1_union;
        if (!bad) continue;
        H_with_bad++;

        uint32_t src_mask = 0;
        for (int i = 0; i < 5; ++i) if (in[i] == 0) src_mask |= (1u << i);

        for (uint32_t in5 = bad; in5 > 0; in5 = (in5 - 1) & bad) {
            uint32_t free_out = all5 & ~src_mask;
            for (uint32_t sub = free_out; ; sub = (sub - 1) & free_out) {
                uint32_t out5 = src_mask | sub;
                D_checked++;
                bool has_small_avoid5 = false;
                for (uint32_t q = 1; q < 32; ++q) {
                    if (__builtin_popcount(q) > 3) continue;
                    uint32_t oq = 0, r2 = 0;
                    uint32_t t = q;
                    while (t) {
                        int u = __builtin_ctz(t); t &= t - 1;
                        oq |= out[u];
                        r2 |= reach2[u];
                    }
                    if (oq & q) continue;
                    uint32_t dom1 = q | oq;
                    if ((dom1 & in5) == 0) continue;
                    if (q & in5) r2 |= out5;
                    if (r2 == all5) {
                        has_small_avoid5 = true;
                        break;
                    }
                }
                if (!has_small_avoid5) {
                    vavoid_fails_all++;
                    bool ori = ((in5 & out5) == 0);
                    for (int i = 0; i < 5 && ori; ++i) if (out[i] & in[i]) ori = false;
                    if (ori) vavoid_fails_ori++;
                    if (!shown_all || (ori && !shown_ori)) {
                        Digraph d(6);
                        for (int u = 0; u < 5; ++u)
                            for (int v = 0; v < 5; ++v)
                                if (out[u] & (1u << v)) d.add_arc(u, v);
                        for (int u = 0; u < 5; ++u) {
                            if (in5 & (1u << u)) d.add_arc(u, 5);
                            if (out5 & (1u << u)) d.add_arc(5, u);
                        }
                        if (!shown_all) {
                            shown_all = true;
                            cout << "  [FAIL V-Avoid n=6 (any)] ori=" << d.oriented() << " sc=" << d.strongly_connected() << " out=[";
                            for (int i = 0; i < 6; ++i) cout << (i?",":"") << d.out[i];
                            cout << "]\n";
                        }
                        if (ori && !shown_ori) {
                            shown_ori = true;
                            cout << "  [FAIL V-Avoid n=6 (ori)] sc=" << d.strongly_connected() << " out=[";
                            for (int i = 0; i < 6; ++i) cout << (i?",":"") << d.out[i];
                            cout << "]\n";
                        }
                    }
                }
                if (sub == 0) break;
            }
        }
    }
    cout << "n=6 ALL digraphs (2^30 space via exact 2^20 H-reduction): H_with_bad=" << H_with_bad
         << " D_checked=" << D_checked
         << " V-Avoid_fails=" << vavoid_fails_all << " (ori:" << vavoid_fails_ori << ")\n";
}

Digraph make_cycle(int n) {
    Digraph d(n);
    for (int i = 0; i < n; ++i) d.add_arc(i, (i + 1) % n);
    return d;
}

Digraph make_paley7() {
    Digraph d(7);
    for (int i = 0; i < 7; ++i) for (int r : {1, 2, 4}) d.add_arc(i, (i + r) % 7);
    return d;
}

Digraph make_paley7_plus_leaves(int k) {
    Digraph d(7 + 7 * k);
    for (int i = 0; i < 7; ++i) {
        for (int r : {1, 2, 4}) d.add_arc(i, (i + r) % 7);
        for (int j = 0; j < k; ++j) d.add_arc(i, 7 + i * k + j);
    }
    return d;
}

Digraph make_SC_Bridge_Tk(int k) {
    int n = 3 + 3 * k + 4;
    Digraph d(n);
    d.add_arc(0, 1); d.add_arc(1, 2); d.add_arc(2, 0);
    int x = 3 + 3 * k, y = x + 1, z = x + 2, b = x + 3;
    d.add_arc(x, y); d.add_arc(y, z); d.add_arc(z, x);
    d.add_arc(z, b); d.add_arc(b, 0); d.add_arc(1, b); d.add_arc(2, b);
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < k; ++j) {
            int v = 3 + i * k + j;
            d.add_arc(i, v);
            d.add_arc(v, x);
        }
    }
    return d;
}

void run_exact_gadgets() {
    cout << "\n=== 2. EXACT STRUCTURED GADGETS ===\n";
    FastQKSolver solver;
    vector<pair<string, Digraph>> gadgets;
    for (int c : {3, 4, 5, 6, 7, 8, 9}) gadgets.push_back({"C_" + to_string(c), make_cycle(c)});
    gadgets.push_back({"Paley_7", make_paley7()});
    gadgets.push_back({"Paley_7_plus_1leaf(14)", make_paley7_plus_leaves(1)});
    gadgets.push_back({"Paley_7_plus_2leaves(21)", make_paley7_plus_leaves(2)});
    for (int k : {1, 2, 3, 4}) gadgets.push_back({"SC_Bridge_T" + to_string(k), make_SC_Bridge_Tk(k)});

    for (auto& [name, d] : gadgets) {
        int cap = d.n / 2;
        bool check_pairs = (d.n <= 19);
        auto r = solver.solve(d, check_pairs);
        cout << "  " << name << " (n=" << d.n << ", cap=" << cap
             << ", ori=" << d.oriented() << ", sc=" << d.strongly_connected()
             << ", min_qk=" << r.min_qk << "): "
             << "V1D=" << (r.worst_v1d <= cap ? "OK" : "FAIL") << "(" << r.worst_v1d << ") | "
             << "V1D-Out=" << (r.worst_v1d_out <= cap ? "OK" : "FAIL") << " | "
             << "V1D-2=" << (check_pairs ? (r.v1d_2_ok ? "OK" : "FAIL") : "skip") << " | "
             << "V-Avoid=" << (r.worst_vavoid <= cap ? "OK" : "FAIL") << "(" << r.worst_vavoid << ")\n";
    }
}

void hunt_connected_tight_even() {
    cout << "\n=== 3. SA HUNT FOR NON-CYCLE-UNION TIGHT EVEN DIGRAPHS (n=6,8,10,12,14,16) ===\n";
    mt19937_64 rng(20261204ULL);
    FastQKSolver solver;

    for (int allow_digons : {1, 0}) {
        cout << "  [Mode: " << (allow_digons ? "WITH DIGONS" : "ORIENTED") << "]\n";
        for (int n : {6, 8, 10, 12, 14, 16}) {
            int cap = n / 2;
            int best_min_qk = 0;
            int tight_found = 0;
            int restarts = (n <= 10 ? 150 : (n <= 12 ? 80 : 40));
            int steps = (n <= 10 ? 500 : (n <= 12 ? 300 : 150));

            for (int r = 0; r < restarts; ++r) {
                Digraph cur(n);
                if (allow_digons && (r % 2 == 0)) {
                    for (int i = 0; i < n; i += 2) {
                        cur.add_arc(i, i + 1);
                        cur.add_arc(i + 1, i);
                    }
                    for (int i = 0; i + 2 < n; i += 2) cur.add_arc(i, i + 2);
                } else {
                    int i = 0;
                    while (i < n) {
                        int c = (n - i <= 5) ? (n - i) : ((n - i == 6) ? 3 : 4);
                        if (n - i == 2) { cur.add_arc(i, i+1); cur.add_arc(i+1, i); i += 2; break; }
                        for (int j = 0; j < c; ++j) cur.add_arc(i + j, i + (j + 1) % c);
                        if (i > 0) cur.add_arc(i - 1, i);
                        i += c;
                    }
                }
                if (!allow_digons && !cur.oriented()) continue;
                if (!cur.source_free() || cur.is_cycle_union()) continue;
                auto cur_r = solver.solve(cur, false);
                auto score = [&](const Digraph& d, const QKResult& x) -> double {
                    double s = x.min_qk * 10000.0 - min(x.num_small, 500) * 1.0;
                    if (!d.weakly_connected()) s -= 500.0;
                    if (d.is_cycle_union()) s -= 1e7;
                    return s;
                };
                double cur_sc = score(cur, cur_r);

                for (int step = 0; step < steps; ++step) {
                    if (!cur.is_cycle_union()) {
                        if (cur_r.min_qk > best_min_qk) best_min_qk = cur_r.min_qk;
                        if (cur_r.min_qk >= cap) {
                            tight_found++;
                            cout << "  [!!! FOUND NON-CYCLE-UNION TIGHT EVEN !!!] n=" << n
                                 << " min_qk=" << cur_r.min_qk << " wc=" << cur.weakly_connected()
                                 << " sc=" << cur.strongly_connected() << " out=[";
                            for (int i = 0; i < n; ++i) cout << (i?",":"") << cur.out[i];
                            cout << "]\n";
                            break;
                        }
                    }
                    Digraph nxt = cur;
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    if (nxt.out[u] & (1u << v)) {
                        nxt.del_arc(u, v);
                        if (!allow_digons && (rng() & 1)) nxt.add_arc(v, u);
                    } else {
                        if (!allow_digons && (nxt.out[v] & (1u << u))) nxt.del_arc(v, u);
                        nxt.add_arc(u, v);
                    }
                    if (!nxt.source_free() || nxt.is_cycle_union()) continue;
                    auto nxt_r = solver.solve(nxt, false);
                    double nxt_sc = score(nxt, nxt_r);
                    double temp = max(2.0, 300.0 * (1.0 - (double)step / steps));
                    if (nxt_sc >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt_sc - cur_sc) / temp)) {
                        cur = std::move(nxt);
                        cur_r = nxt_r;
                        cur_sc = nxt_sc;
                    }
                }
            }
            cout << "    n=" << n << " (cap=" << cap << ", restarts=" << restarts << ", steps=" << steps
                 << "): non_cycle_tight=" << tight_found << " best_min_qk=" << best_min_qk << "\n";
        }
    }
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    exhaustive_n6_vavoid_all_digraphs();
    run_exact_gadgets();
    hunt_connected_tight_even();
    return 0;
}
