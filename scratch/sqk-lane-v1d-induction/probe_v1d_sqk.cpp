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
    bool strongly_connected() const {
        if (n <= 1) return true;
        uint32_t all = (1u << n) - 1;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        return vis == all;
    }
};

struct QKStats {
    int n;
    int cap;
    int min_qk;
    int num_qks;
    int num_small_qks;
    uint32_t v1d_mask;
    uint32_t v1d_out_mask;
    uint32_t v_avoid_mask;
    uint32_t v_inq_mask;
    bool v1d_2_ok;
    int v1d_2_fail_u, v1d_2_fail_v;
    int worst_v1d_min_size;
    int worst_v1d_vertex;
    int worst_v1d_out_min_size;
};

struct QKEnumerator {
    const Digraph* D;
    int n;
    uint32_t all_mask;
    vector<uint32_t> adj;
    vector<uint32_t> qks;
    vector<uint32_t> qk_dom1;

    void dfs(int idx, uint32_t curQ, uint32_t banned, uint32_t dom1) {
        uint32_t dom2 = dom1;
        uint32_t m = dom1 & ~curQ;
        while (m) {
            int u = __builtin_ctz(m);
            dom2 |= D->out[u];
            m &= m - 1;
        }
        if (dom2 == all_mask) {
            qks.push_back(curQ);
            qk_dom1.push_back(dom1);
        }
        for (int v = idx; v < n; ++v) {
            if (banned & (1u << v)) continue;
            uint32_t nb = banned | (1u << v) | adj[v];
            uint32_t nd1 = dom1 | (1u << v) | D->out[v];
            dfs(v + 1, curQ | (1u << v), nb, nd1);
        }
    }

    QKStats analyze(const Digraph& d) {
        D = &d;
        n = d.n;
        all_mask = (1u << n) - 1;
        adj.assign(n, 0);
        for (int i = 0; i < n; ++i) adj[i] = d.out[i] | d.in[i];
        qks.clear();
        qk_dom1.clear();
        dfs(0, 0, 0, 0);

        QKStats st;
        st.n = n;
        st.cap = n / 2;
        st.min_qk = n + 1;
        st.num_qks = (int)qks.size();
        st.num_small_qks = 0;
        st.v1d_mask = 0;
        st.v1d_out_mask = 0;
        st.v_avoid_mask = 0;
        st.v_inq_mask = 0;
        st.v1d_2_ok = true;
        st.v1d_2_fail_u = -1;
        st.v1d_2_fail_v = -1;

        vector<int> best_v1d(n, n + 1);
        vector<int> best_v1d_out(n, n + 1);
        vector<uint32_t> small_dom1;

        for (size_t i = 0; i < qks.size(); ++i) {
            uint32_t q = qks[i];
            uint32_t d1 = qk_dom1[i];
            int sz = __builtin_popcount(q);
            if (sz < st.min_qk) st.min_qk = sz;
            uint32_t outq = d1 & ~q;
            for (int v = 0; v < n; ++v) {
                if (d1 & (1u << v)) best_v1d[v] = min(best_v1d[v], sz);
                if (outq & (1u << v)) best_v1d_out[v] = min(best_v1d_out[v], sz);
            }
            if (sz <= st.cap) {
                st.num_small_qks++;
                st.v1d_mask |= d1;
                st.v1d_out_mask |= outq;
                st.v_avoid_mask |= (~q & all_mask);
                st.v_inq_mask |= q;
                small_dom1.push_back(d1);
            }
        }
        st.worst_v1d_min_size = 0;
        st.worst_v1d_vertex = 0;
        st.worst_v1d_out_min_size = 0;
        for (int v = 0; v < n; ++v) {
            if (best_v1d[v] > st.worst_v1d_min_size) {
                st.worst_v1d_min_size = best_v1d[v];
                st.worst_v1d_vertex = v;
            }
            if (best_v1d_out[v] > st.worst_v1d_out_min_size) {
                st.worst_v1d_out_min_size = best_v1d_out[v];
            }
        }

        for (int u = 0; u < n && st.v1d_2_ok; ++u) {
            for (int v = u + 1; v < n; ++v) {
                uint32_t pair_m = (1u << u) | (1u << v);
                bool ok = false;
                for (uint32_t d1 : small_dom1) {
                    if ((d1 & pair_m) == pair_m) { ok = true; break; }
                }
                if (!ok) {
                    st.v1d_2_ok = false;
                    st.v1d_2_fail_u = u;
                    st.v1d_2_fail_v = v;
                    break;
                }
            }
        }
        return st;
    }
};

void print_digraph(const string& label, const Digraph& d, const QKStats& st) {
    cout << "  [" << label << "] n=" << d.n << " cap=" << st.cap
         << " oriented=" << d.oriented() << " sc=" << d.strongly_connected()
         << " sink_free=" << d.sink_free()
         << " min_qk=" << st.min_qk << " num_qks=" << st.num_qks
         << " small_qks=" << st.num_small_qks
         << " worst_v1d=" << st.worst_v1d_min_size << "(v=" << st.worst_v1d_vertex << ")"
         << "\n    out=[";
    for (int i = 0; i < d.n; ++i) {
        if (i) cout << ",";
        cout << d.out[i];
    }
    cout << "]\n    arcs:";
    for (int u = 0; u < d.n; ++u) {
        for (int v = 0; v < d.n; ++v) {
            if (d.out[u] & (1u << v)) cout << " " << u << "->" << v;
        }
    }
    cout << "\n";
}

void run_exhaustive() {
    cout << "=== 1. EXHAUSTIVE SEARCHES ===\n";
    QKEnumerator en;
    for (int n = 2; n <= 4; ++n) {
        int pairs = n * (n - 1);
        uint64_t total = 1ULL << pairs;
        uint64_t sf_cnt = 0;
        int f_v1d = 0, f_v1d_out = 0, f_v1d_2 = 0, f_vavoid = 0;
        int f_v1d_o = 0, f_v1d_out_o = 0, f_v1d_2_o = 0, f_vavoid_o = 0;
        int f_v1d_sc = 0, f_v1d_out_sc = 0, f_v1d_2_sc = 0, f_vavoid_sc = 0;
        bool shown_v1d = false, shown_out = false, shown_out_o = false, shown_2 = false, shown_2_sc = false, shown_av = false, shown_av_o = false;

        vector<pair<int,int>> arcs;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v) arcs.push_back({u, v});

        uint32_t all = (1u << n) - 1;
        for (uint64_t mask = 0; mask < total; ++mask) {
            Digraph d(n);
            for (int e = 0; e < pairs; ++e) {
                if ((mask >> e) & 1ULL) d.add_arc(arcs[e].first, arcs[e].second);
            }
            if (!d.source_free()) continue;
            sf_cnt++;
            auto st = en.analyze(d);
            bool ori = d.oriented();
            bool sc = d.strongly_connected();
            if (st.v1d_mask != all) {
                f_v1d++; if (ori) f_v1d_o++; if (sc) f_v1d_sc++;
                if (!shown_v1d) { shown_v1d = true; print_digraph("FAIL V1D", d, st); }
            }
            if (st.v1d_out_mask != all) {
                f_v1d_out++; if (ori) f_v1d_out_o++; if (sc) f_v1d_out_sc++;
                if (!shown_out) { shown_out = true; print_digraph("FAIL V1D-Out (any)", d, st); }
                if (ori && !shown_out_o) { shown_out_o = true; print_digraph("FAIL V1D-Out (ori)", d, st); }
            }
            if (!st.v1d_2_ok) {
                f_v1d_2++; if (ori) f_v1d_2_o++; if (sc) f_v1d_2_sc++;
                if (!shown_2) { shown_2 = true; print_digraph("FAIL V1D-2 (any)", d, st); }
                if (sc && !shown_2_sc) { shown_2_sc = true; print_digraph("FAIL V1D-2 (sc)", d, st); }
            }
            if (st.v_avoid_mask != all) {
                f_vavoid++; if (ori) f_vavoid_o++; if (sc) f_vavoid_sc++;
                if (!shown_av) { shown_av = true; print_digraph("FAIL V-Avoid (any)", d, st); }
                if (ori && !shown_av_o) { shown_av_o = true; print_digraph("FAIL V-Avoid (ori)", d, st); }
            }
        }
        cout << "n=" << n << " (all digraphs, sf=" << sf_cnt << "): "
             << "V1D=" << f_v1d << " (ori:" << f_v1d_o << ",sc:" << f_v1d_sc << ") | "
             << "V1D-Out=" << f_v1d_out << " (ori:" << f_v1d_out_o << ",sc:" << f_v1d_out_sc << ") | "
             << "V1D-2=" << f_v1d_2 << " (ori:" << f_v1d_2_o << ",sc:" << f_v1d_2_sc << ") | "
             << "V-Avoid=" << f_vavoid << " (ori:" << f_vavoid_o << ",sc:" << f_vavoid_sc << ")\n";
    }

    // Exhaustive oriented n=5 (3^10 = 59049)
    {
        int n = 5;
        uint32_t all = (1u << n) - 1;
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.push_back({u, v});
        uint64_t total = 1;
        for (int i = 0; i < (int)pairs.size(); ++i) total *= 3;
        uint64_t sf_cnt = 0;
        int f_v1d = 0, f_v1d_out = 0, f_v1d_2 = 0, f_vavoid = 0;
        int f_v1d_sc = 0, f_v1d_out_sc = 0, f_v1d_2_sc = 0, f_vavoid_sc = 0;
        bool s_v1d = false, s_out = false, s_2 = false, s_av = false, s_2_sc = false, s_out_sc = false, s_av_sc = false;
        for (uint64_t code = 0; code < total; ++code) {
            Digraph d(n);
            uint64_t t = code;
            for (auto [u, v] : pairs) {
                int r = t % 3; t /= 3;
                if (r == 1) d.add_arc(u, v);
                else if (r == 2) d.add_arc(v, u);
            }
            if (!d.source_free()) continue;
            sf_cnt++;
            auto st = en.analyze(d);
            bool sc = d.strongly_connected();
            if (st.v1d_mask != all) {
                f_v1d++; if (sc) f_v1d_sc++;
                if (!s_v1d) { s_v1d = true; print_digraph("FAIL V1D (ori n=5)", d, st); }
            }
            if (st.v1d_out_mask != all) {
                f_v1d_out++; if (sc) f_v1d_out_sc++;
                if (!s_out) { s_out = true; print_digraph("FAIL V1D-Out (ori n=5)", d, st); }
                if (sc && !s_out_sc) { s_out_sc = true; print_digraph("FAIL V1D-Out (ori sc n=5)", d, st); }
            }
            if (!st.v1d_2_ok) {
                f_v1d_2++; if (sc) f_v1d_2_sc++;
                if (!s_2) { s_2 = true; print_digraph("FAIL V1D-2 (ori n=5)", d, st); }
                if (sc && !s_2_sc) { s_2_sc = true; print_digraph("FAIL V1D-2 (ori sc n=5)", d, st); }
            }
            if (st.v_avoid_mask != all) {
                f_vavoid++; if (sc) f_vavoid_sc++;
                if (!s_av) { s_av = true; print_digraph("FAIL V-Avoid (ori n=5)", d, st); }
                if (sc && !s_av_sc) { s_av_sc = true; print_digraph("FAIL V-Avoid (ori sc n=5)", d, st); }
            }
        }
        cout << "n=5 (all oriented, sf=" << sf_cnt << "): "
             << "V1D=" << f_v1d << " (sc:" << f_v1d_sc << ") | "
             << "V1D-Out=" << f_v1d_out << " (sc:" << f_v1d_out_sc << ") | "
             << "V1D-2=" << f_v1d_2 << " (sc:" << f_v1d_2_sc << ") | "
             << "V-Avoid=" << f_vavoid << " (sc:" << f_vavoid_sc << ")\n";
    }
}

Digraph make_cycle(int n) {
    Digraph d(n);
    for (int i = 0; i < n; ++i) d.add_arc(i, (i + 1) % n);
    return d;
}

Digraph make_paley7_leaves() {
    Digraph d(14);
    for (int i = 0; i < 7; ++i) {
        for (int r : {1, 2, 4}) d.add_arc(i, (i + r) % 7);
        d.add_arc(i, 7 + i);
    }
    return d;
}

Digraph make_tk(int k) {
    int n = 3 + 3 * k;
    Digraph d(n);
    d.add_arc(0, 1); d.add_arc(1, 2); d.add_arc(2, 0);
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < k; ++j)
            d.add_arc(i, 3 + i * k + j);
    return d;
}

void run_gadgets() {
    cout << "\n=== 2. STRUCTURED GADGETS ===\n";
    QKEnumerator en;
    vector<pair<string, Digraph>> gadgets;
    for (int c : {3, 4, 5, 6, 7, 8, 9}) gadgets.push_back({"C_" + to_string(c), make_cycle(c)});
    {
        Digraph p7(7);
        for (int i = 0; i < 7; ++i) for (int r : {1, 2, 4}) p7.add_arc(i, (i + r) % 7);
        gadgets.push_back({"Paley_7", p7});
    }
    gadgets.push_back({"Paley_7_leaves(14)", make_paley7_leaves()});
    for (int k : {1, 2, 3, 4}) gadgets.push_back({"T_" + to_string(k), make_tk(k)});

    for (auto& [name, d] : gadgets) {
        auto st = en.analyze(d);
        uint32_t all = (1u << d.n) - 1;
        cout << "  " << name << " (n=" << d.n << ", cap=" << st.cap << ", min_qk=" << st.min_qk << "): "
             << "V1D=" << (st.v1d_mask == all ? "OK" : "FAIL")
             << " (worst_sz=" << st.worst_v1d_min_size << ") | "
             << "V1D-Out=" << (st.v1d_out_mask == all ? "OK" : "FAIL") << " | "
             << "V1D-2=" << (st.v1d_2_ok ? "OK" : "FAIL") << " | "
             << "V-Avoid=" << (st.v_avoid_mask == all ? "OK" : "FAIL") << "\n";
    }
}

void run_sa() {
    cout << "\n=== 3. AGGRESSIVE SA ATTACK ON V1D (n=6..15) ===\n";
    mt19937_64 rng(42);
    QKEnumerator en;

    for (int allow_digons : {1, 0}) {
        cout << "--- Mode: " << (allow_digons ? "WITH DIGONS" : "ORIENTED") << " ---\n";
        for (int n = 6; n <= 15; ++n) {
            int cap = n / 2;
            uint32_t all = (1u << n) - 1;
            int best_worst_v1d = 0;
            int best_min_qk = 0;
            int v1d_fails = 0;
            int sc_v1d_out_fails = 0, sc_v1d_2_fails = 0, sc_vavoid_fails = 0;
            bool shown_v1d = false, shown_sc_out = false, shown_sc_2 = false, shown_sc_av = false;

            int restarts = (n <= 10 ? 80 : (n <= 12 ? 40 : 15));
            int steps = (n <= 10 ? 400 : (n <= 12 ? 200 : 80));

            for (int r = 0; r < restarts; ++r) {
                Digraph cur(n);
                double p = (r % 3 == 0) ? 0.15 : ((r % 3 == 1) ? 0.30 : 0.45);
                for (int v = 0; v < n; ++v) {
                    int u = rng() % (n - 1);
                    if (u >= v) u++;
                    cur.add_arc(u, v);
                }
                for (int u = 0; u < n; ++u) {
                    for (int v = 0; v < n; ++v) {
                        if (u == v) continue;
                        if (!allow_digons && (cur.out[v] & (1u << u))) continue;
                        if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                            cur.add_arc(u, v);
                        }
                    }
                }
                if (!cur.source_free()) continue;
                auto cur_st = en.analyze(cur);
                auto score = [&](const QKStats& s) -> double {
                    return s.worst_v1d_min_size * 1000.0 + s.min_qk * 50.0 - min(s.num_small_qks, 200) * 0.1;
                };
                double cur_sc = score(cur_st);

                for (int step = 0; step < steps; ++step) {
                    if (cur_st.worst_v1d_min_size > best_worst_v1d) best_worst_v1d = cur_st.worst_v1d_min_size;
                    if (cur_st.min_qk > best_min_qk) best_min_qk = cur_st.min_qk;

                    if (cur_st.v1d_mask != all) {
                        v1d_fails++;
                        if (!shown_v1d) {
                            shown_v1d = true;
                            print_digraph("!!! FAIL V1D !!!", cur, cur_st);
                        }
                        break;
                    }
                    if (cur.strongly_connected()) {
                        if (cur_st.v1d_out_mask != all) {
                            sc_v1d_out_fails++;
                            if (!shown_sc_out && n <= 8) { shown_sc_out = true; print_digraph("FAIL SC V1D-Out", cur, cur_st); }
                        }
                        if (!cur_st.v1d_2_ok) {
                            sc_v1d_2_fails++;
                            if (!shown_sc_2 && n <= 8) { shown_sc_2 = true; print_digraph("FAIL SC V1D-2", cur, cur_st); }
                        }
                        if (cur_st.v_avoid_mask != all) {
                            sc_vavoid_fails++;
                            if (!shown_sc_av && n <= 8) { shown_sc_av = true; print_digraph("FAIL SC V-Avoid", cur, cur_st); }
                        }
                    }

                    Digraph nxt = cur;
                    int u = rng() % n;
                    int v = rng() % (n - 1);
                    if (v >= u) v++;
                    if (nxt.out[u] & (1u << v)) {
                        nxt.out[u] &= ~(1u << v);
                        nxt.in[v] &= ~(1u << u);
                        if (!allow_digons && (rng() & 1)) {
                            nxt.add_arc(v, u);
                        }
                    } else {
                        if (!allow_digons && (nxt.out[v] & (1u << u))) {
                            nxt.out[v] &= ~(1u << u);
                            nxt.in[u] &= ~(1u << v);
                        }
                        nxt.add_arc(u, v);
                    }
                    if (!nxt.source_free()) continue;
                    auto nxt_st = en.analyze(nxt);
                    double nxt_sc = score(nxt_st);
                    double temp = max(1.0, 200.0 * (1.0 - (double)step / steps));
                    if (nxt_sc >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt_sc - cur_sc) / temp)) {
                        cur = std::move(nxt);
                        cur_st = nxt_st;
                        cur_sc = nxt_sc;
                    }
                }
            }
            cout << "  n=" << n << " (cap=" << cap << "): V1D_fails=" << v1d_fails
                 << " best_worst_v1d=" << best_worst_v1d << " best_min_qk=" << best_min_qk
                 << " | SC fails: Out=" << sc_v1d_out_fails << " V1D-2=" << sc_v1d_2_fails << " Avoid=" << sc_vavoid_fails << "\n";
        }
    }
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    run_exhaustive();
    run_gadgets();
    run_sa();
    return 0;
}
