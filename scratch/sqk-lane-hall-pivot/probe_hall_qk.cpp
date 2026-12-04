#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 24; ++i) out[i] = in[i] = 0;
    }

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }

    void remove_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }

    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }

    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }

    bool is_sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }

    bool is_oriented() const {
        for (int i = 0; i < n; ++i)
            if (out[i] & in[i]) return false;
        return true;
    }

    bool is_strongly_connected() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        uint32_t all = (1u << n) - 1;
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

struct QKEnum {
    const Digraph& D;
    uint32_t reach2[24];
    uint32_t adj[24];
    uint32_t all_mask;
    vector<uint32_t> qks;
    int min_sz;

    QKEnum(const Digraph& d) : D(d), all_mask((1u << d.n) - 1), min_sz(d.n + 1) {
        for (int i = 0; i < d.n; ++i) {
            uint32_t r = (1u << i) | d.out[i];
            uint32_t o = d.out[i];
            while (o) {
                int j = __builtin_ctz(o);
                o &= o - 1;
                r |= d.out[j];
            }
            reach2[i] = r;
            adj[i] = (1u << i) | d.out[i] | d.in[i];
        }
        dfs(0, 0, 0, all_mask);
    }

    void dfs(int v, uint32_t cur, uint32_t cov, uint32_t avail) {
        if (cov == all_mask) {
            qks.push_back(cur);
            int sz = __builtin_popcount(cur);
            if (sz < min_sz) min_sz = sz;
        }
        if (v >= D.n) return;
        uint32_t rem = avail & (~((1u << v) - 1));
        if (cov != all_mask) {
            uint32_t max_cov = cov;
            uint32_t tmp = rem;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                max_cov |= reach2[u];
            }
            if (max_cov != all_mask) return;
        }
        if (!rem) return;
        int u = __builtin_ctz(rem);
        dfs(u + 1, cur | (1u << u), cov | reach2[u], avail & ~adj[u]);
        dfs(u + 1, cur, cov, avail & ~(1u << u));
    }
};

int max_matching(int n, uint32_t q_mask, const uint32_t nb[24]) {
    int match_r[24];
    for (int i = 0; i < n; ++i) match_r[i] = -1;
    uint32_t v_minus_q = ((1u << n) - 1) & ~q_mask;

    auto augment = [&](auto&& self, int u, uint32_t& vis) -> bool {
        uint32_t cand = nb[u] & v_minus_q & ~vis;
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            vis |= (1u << v);
            if (match_r[v] == -1 || self(self, match_r[v], vis)) {
                match_r[v] = u;
                return true;
            }
        }
        return false;
    };

    int matched = 0;
    uint32_t qm = q_mask;
    while (qm) {
        int u = __builtin_ctz(qm);
        qm &= qm - 1;
        uint32_t vis = 0;
        if (augment(augment, u, vis)) matched++;
    }
    return matched;
}

struct HallEval {
    bool h1_all_min = true, h1_any_min = false, h1_any = false;
    bool h2_all_min = true, h2_any_min = false, h2_any = false;
    bool h3_all_min = true, h3_any_min = false, h3_any = false;
    bool h25_any = false, h25_all_min = true;
    bool hd2_any = false, hd2_all_min = true;
    bool hd3_any = false, hd3_all_min = true;
    bool hout2_any = false, hout2_all_min = true;
    int min_qk_sz = 0;
    int num_qks = 0;
    int num_min_qks = 0;
    int best_h1_def = 999;
    int best_h2_def = 999;
    int best_h3_def = 999;
    int best_hd3_def = 999;
};

HallEval evaluate(const Digraph& D) {
    QKEnum qe(D);
    HallEval ev;
    ev.min_qk_sz = qe.min_sz;
    ev.num_qks = (int)qe.qks.size();

    uint32_t nb_h1[24], nb_h2[24], nb_h3[24], nb_h25[24], nb_hd2[24], nb_hd3[24], nb_hout2[24];
    uint32_t undir[24];
    for (int i = 0; i < D.n; ++i) {
        undir[i] = D.out[i] | D.in[i];
        nb_h1[i] = D.in[i];
        nb_h2[i] = undir[i];
        uint32_t out2 = D.out[i];
        uint32_t tmp = D.out[i];
        while (tmp) { int j = __builtin_ctz(tmp); tmp &= tmp - 1; out2 |= D.out[j]; }
        out2 &= ~(1u << i);
        nb_hout2[i] = out2;
        nb_h3[i] = D.in[i] | out2;

        uint32_t in2 = D.in[i];
        tmp = D.in[i];
        while (tmp) { int j = __builtin_ctz(tmp); tmp &= tmp - 1; in2 |= D.in[j]; }
        in2 &= ~(1u << i);
        nb_h25[i] = in2;
    }
    for (int i = 0; i < D.n; ++i) {
        uint32_t d1 = undir[i];
        uint32_t d2 = d1;
        uint32_t tmp = d1;
        while (tmp) { int j = __builtin_ctz(tmp); tmp &= tmp - 1; d2 |= undir[j]; }
        uint32_t d3 = d2;
        tmp = d2;
        while (tmp) { int j = __builtin_ctz(tmp); tmp &= tmp - 1; d3 |= undir[j]; }
        nb_hd2[i] = d2 & ~(1u << i);
        nb_hd3[i] = d3 & ~(1u << i);
    }

    for (uint32_t q : qe.qks) {
        int sz = __builtin_popcount(q);
        bool is_min = (sz == qe.min_sz);
        if (is_min) ev.num_min_qks++;

        int m1 = max_matching(D.n, q, nb_h1);
        int m2 = max_matching(D.n, q, nb_h2);
        int m3 = max_matching(D.n, q, nb_h3);
        int m25 = max_matching(D.n, q, nb_h25);
        int md2 = max_matching(D.n, q, nb_hd2);
        int md3 = max_matching(D.n, q, nb_hd3);
        int mo2 = max_matching(D.n, q, nb_hout2);

        ev.best_h1_def = min(ev.best_h1_def, sz - m1);
        ev.best_h2_def = min(ev.best_h2_def, sz - m2);
        ev.best_h3_def = min(ev.best_h3_def, sz - m3);
        ev.best_hd3_def = min(ev.best_hd3_def, sz - md3);

        if (m1 == sz) { ev.h1_any = true; if (is_min) ev.h1_any_min = true; }
        else if (is_min) ev.h1_all_min = false;

        if (m2 == sz) { ev.h2_any = true; if (is_min) ev.h2_any_min = true; }
        else if (is_min) ev.h2_all_min = false;

        if (m3 == sz) { ev.h3_any = true; if (is_min) ev.h3_any_min = true; }
        else if (is_min) ev.h3_all_min = false;

        if (m25 == sz) ev.h25_any = true; else if (is_min) ev.h25_all_min = false;
        if (md2 == sz) ev.hd2_any = true; else if (is_min) ev.hd2_all_min = false;
        if (md3 == sz) ev.hd3_any = true; else if (is_min) ev.hd3_all_min = false;
        if (mo2 == sz) ev.hout2_any = true; else if (is_min) ev.hout2_all_min = false;
    }
    return ev;
}

void print_digraph(const string& label, const Digraph& D, const HallEval& ev) {
    cout << "=== " << label << " (n=" << D.n
         << ", min_qk=" << ev.min_qk_sz
         << ", #qks=" << ev.num_qks
         << ", #min=" << ev.num_min_qks
         << ", ori=" << D.is_oriented()
         << ", sf=" << D.is_sink_free()
         << ", SC=" << D.is_strongly_connected() << ") ===\n";
    cout << "  H1 (in):       all_min=" << ev.h1_all_min << " any_min=" << ev.h1_any_min << " any=" << ev.h1_any << " best_def=" << ev.best_h1_def << "\n";
    cout << "  H2 (in+out):   all_min=" << ev.h2_all_min << " any_min=" << ev.h2_any_min << " any=" << ev.h2_any << " best_def=" << ev.best_h2_def << "\n";
    cout << "  H3 (in+out2):  all_min=" << ev.h3_all_min << " any_min=" << ev.h3_any_min << " any=" << ev.h3_any << " best_def=" << ev.best_h3_def << "\n";
    cout << "  H2.5 (in2):    all_min=" << ev.h25_all_min << " any=" << ev.h25_any << "\n";
    cout << "  Hout2 (out2):  all_min=" << ev.hout2_all_min << " any=" << ev.hout2_any << "\n";
    cout << "  Hd2 (udist2):  all_min=" << ev.hd2_all_min << " any=" << ev.hd2_any << "\n";
    cout << "  Hd3 (udist3):  all_min=" << ev.hd3_all_min << " any=" << ev.hd3_any << " best_def=" << ev.best_hd3_def << "\n";
    cout << "  out_masks: [";
    for (int i = 0; i < D.n; ++i) {
        if (i) cout << ", ";
        cout << D.out[i];
    }
    cout << "]\n";
}

void run_exhaustive() {
    cout << "\n--- EXHAUSTIVE SMALL-n SWEEP ---\n";
    for (int n = 3; n <= 5; ++n) {
        int m = n * (n - 1) / 2;
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                pairs.push_back({i, j});

        uint64_t total = 1;
        for (int k = 0; k < m; ++k) total *= 3;
        long long sf = 0, sfsf = 0, tight = 0;
        long long fail_h1_any = 0, fail_h1_allmin = 0, fail_h2_any = 0, fail_h2_allmin = 0;
        long long sf_fail_h1_any = 0, sf_fail_h1_allmin = 0, sf_fail_h2_any = 0, sf_fail_h2_allmin = 0;
        long long tight_fail_h1_any = 0, tight_fail_h2_any = 0;
        bool printed_h1_allmin = false;

        for (uint64_t code = 0; code < total; ++code) {
            Digraph D(n);
            uint64_t c = code;
            for (int k = 0; k < m; ++k) {
                int s = c % 3; c /= 3;
                if (s == 1) D.add_arc(pairs[k].first, pairs[k].second);
                else if (s == 2) D.add_arc(pairs[k].second, pairs[k].first);
            }
            if (!D.is_source_free()) continue;
            sf++;
            auto ev = evaluate(D);
            bool is_sf = D.is_sink_free();
            bool is_tight = (ev.min_qk_sz == n / 2);
            if (is_sf) sfsf++;
            if (is_tight) tight++;
            if (!ev.h1_any) fail_h1_any++;
            if (!ev.h1_all_min) {
                fail_h1_allmin++;
                if (!printed_h1_allmin) { print_digraph("First oriented H1 all_min fail n=" + to_string(n), D, ev); printed_h1_allmin = true; }
            }
            if (!ev.h2_any) fail_h2_any++;
            if (!ev.h2_all_min) fail_h2_allmin++;
            if (is_sf) {
                if (!ev.h1_any) sf_fail_h1_any++;
                if (!ev.h1_all_min) sf_fail_h1_allmin++;
                if (!ev.h2_any) sf_fail_h2_any++;
                if (!ev.h2_all_min) sf_fail_h2_allmin++;
            }
            if (is_tight) {
                if (!ev.h1_any) tight_fail_h1_any++;
                if (!ev.h2_any) tight_fail_h2_any++;
            }
        }
        cout << "Oriented n=" << n << ": sf=" << sf << " (sink_free=" << sfsf << ", tight=" << tight << ")"
             << " | H1_any=" << fail_h1_any << " H1_allmin=" << fail_h1_allmin
             << " H2_any=" << fail_h2_any << " H2_allmin=" << fail_h2_allmin
             << " | sinkfree: H1_any=" << sf_fail_h1_any << " H1_allmin=" << sf_fail_h1_allmin
             << " H2_any=" << sf_fail_h2_any << " H2_allmin=" << sf_fail_h2_allmin
             << " | tight: H1_any=" << tight_fail_h1_any << " H2_any=" << tight_fail_h2_any << "\n";
    }

    for (int n = 3; n <= 4; ++n) {
        int m = n * (n - 1);
        uint64_t total = 1ULL << m;
        vector<pair<int,int>> arcs;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j) arcs.push_back({i, j});
        long long sf = 0, sfsf = 0, fail_h1_any = 0, fail_h1_allmin = 0, fail_h2_any = 0, sf_fail_h1_any = 0;
        for (uint64_t code = 0; code < total; ++code) {
            Digraph D(n);
            for (int k = 0; k < m; ++k) if ((code >> k) & 1) D.add_arc(arcs[k].first, arcs[k].second);
            if (!D.is_source_free()) continue;
            sf++;
            auto ev = evaluate(D);
            if (!ev.h1_any) fail_h1_any++;
            if (!ev.h1_all_min) fail_h1_allmin++;
            if (!ev.h2_any) fail_h2_any++;
            if (D.is_sink_free()) {
                sfsf++;
                if (!ev.h1_any) sf_fail_h1_any++;
            }
        }
        cout << "General n=" << n << ": sf=" << sf << " (sink_free=" << sfsf << ")"
             << " | H1_any=" << fail_h1_any << " H1_allmin=" << fail_h1_allmin
             << " H2_any=" << fail_h2_any << " | sinkfree H1_any=" << sf_fail_h1_any << "\n";
    }
}

Digraph random_digraph(mt19937_64& rng, int n, double p, bool oriented, bool sink_free) {
    uniform_real_distribution<double> U(0.0, 1.0);
    while (true) {
        Digraph D(n);
        if (oriented) {
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    double r = U(rng);
                    if (r < p * 0.5) D.add_arc(i, j);
                    else if (r < p) D.add_arc(j, i);
                }
        } else {
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    if (i != j && U(rng) < p) D.add_arc(i, j);
        }
        if (!D.is_source_free()) continue;
        if (sink_free && !D.is_sink_free()) continue;
        return D;
    }
}

void run_random_sweep(mt19937_64& rng) {
    cout << "\n--- RANDOM SWEEP (n=6..12, source-free & sink-free, oriented & general) ---\n";
    for (int oriented = 1; oriented >= 0; --oriented) {
        for (int sink_free = 0; sink_free <= 1; ++sink_free) {
            for (int n : {6, 7, 8, 9, 10, 12}) {
                int trials = (n <= 9) ? 3000 : (n == 10 ? 1500 : 400);
                int c_h1_any = 0, c_h1_allmin = 0, c_h2_any = 0, c_h2_allmin = 0, c_h3_any = 0, c_hd3_any = 0;
                int c_tight = 0, c_tight_h1_any = 0, c_tight_h2_any = 0, c_sc = 0, c_sc_h1_any = 0, c_sc_h2_any = 0;
                Digraph sample_h1_fail(0), sample_h2_fail(0), sample_tight_h1_fail(0);
                HallEval ev_h1, ev_h2, ev_th1;

                for (int t = 0; t < trials; ++t) {
                    double p = (t % 3 == 0) ? 0.28 : ((t % 3 == 1) ? 0.40 : 0.55);
                    if (n >= 10) p = (t % 3 == 0) ? 0.22 : ((t % 3 == 1) ? 0.32 : 0.45);
                    Digraph D = random_digraph(rng, n, p, oriented, sink_free);
                    auto ev = evaluate(D);
                    bool sc = D.is_strongly_connected();
                    bool tight = (ev.min_qk_sz == n / 2);
                    if (!ev.h1_any) { c_h1_any++; if (sample_h1_fail.n == 0) { sample_h1_fail = D; ev_h1 = ev; } }
                    if (!ev.h1_all_min) c_h1_allmin++;
                    if (!ev.h2_any) { c_h2_any++; if (sample_h2_fail.n == 0) { sample_h2_fail = D; ev_h2 = ev; } }
                    if (!ev.h2_all_min) c_h2_allmin++;
                    if (!ev.h3_any) c_h3_any++;
                    if (!ev.hd3_any) c_hd3_any++;
                    if (sc) {
                        c_sc++;
                        if (!ev.h1_any) c_sc_h1_any++;
                        if (!ev.h2_any) c_sc_h2_any++;
                    }
                    if (tight) {
                        c_tight++;
                        if (!ev.h1_any) { c_tight_h1_any++; if (sample_tight_h1_fail.n == 0) { sample_tight_h1_fail = D; ev_th1 = ev; } }
                        if (!ev.h2_any) c_tight_h2_any++;
                    }
                }
                cout << (oriented ? "Ori" : "Gen") << (sink_free ? "+SinkFree" : "+AllSF   ")
                     << " n=" << n << " (" << trials << "):"
                     << " H1_any=" << c_h1_any << " H1_allmin=" << c_h1_allmin
                     << " H2_any=" << c_h2_any << " H2_allmin=" << c_h2_allmin
                     << " H3_any=" << c_h3_any << " Hd3_any=" << c_hd3_any
                     << " | SC(" << c_sc << "): H1=" << c_sc_h1_any << " H2=" << c_sc_h2_any
                     << " | Tight(" << c_tight << "): H1=" << c_tight_h1_any << " H2=" << c_tight_h2_any << "\n";
                if (sink_free && sample_h1_fail.n > 0)
                    print_digraph("Sample SinkFree H1_any fail", sample_h1_fail, ev_h1);
                if (sink_free && sample_h2_fail.n > 0)
                    print_digraph("Sample SinkFree H2_any fail", sample_h2_fail, ev_h2);
                if (sample_tight_h1_fail.n > 0)
                    print_digraph("Sample Tight H1_any fail", sample_tight_h1_fail, ev_th1);
            }
        }
    }
}

void run_targeted_sa(mt19937_64& rng, const string& name, int n, bool oriented, bool sink_free, bool sc_only, bool tight_only, int target_mode) {
    uniform_int_distribution<int> V(0, n - 1);
    uniform_real_distribution<double> U(0.0, 1.0);

    for (int restart = 0; restart < 30; ++restart) {
        Digraph D = random_digraph(rng, n, 0.30, oriented, sink_free);
        if (sc_only) {
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        }
        auto score_fn = [&](const Digraph& G, HallEval& ev) -> double {
            ev = evaluate(G);
            double sc = 0.0;
            if (tight_only) {
                sc += 10.0 * ev.min_qk_sz;
                if (ev.min_qk_sz < n / 2) return sc - 100.0;
            }
            if (target_mode == 1) sc += 50.0 * ev.best_h1_def - 0.1 * ev.num_qks;
            else if (target_mode == 2) sc += 50.0 * ev.best_h2_def - 0.1 * ev.num_qks;
            else if (target_mode == 3) sc += 50.0 * ev.best_h3_def - 0.1 * ev.num_qks;
            else if (target_mode == 4) sc += 50.0 * ev.best_hd3_def - 0.1 * ev.num_qks;
            else if (target_mode == 5) sc += (!ev.h1_all_min ? 100.0 : 0.0) + 20.0 * ev.best_h1_def;
            else if (target_mode == 6) sc += (!ev.h2_all_min ? 100.0 : 0.0) + 20.0 * ev.best_h2_def;
            return sc;
        };

        auto is_hit = [&](const HallEval& ev) -> bool {
            if (tight_only && ev.min_qk_sz < n / 2) return false;
            if (target_mode == 1) return !ev.h1_any;
            if (target_mode == 2) return !ev.h2_any;
            if (target_mode == 3) return !ev.h3_any;
            if (target_mode == 4) return !ev.hd3_any;
            if (target_mode == 5) return !ev.h1_all_min;
            if (target_mode == 6) return !ev.h2_all_min;
            return false;
        };

        HallEval cur_ev;
        double cur_sc = score_fn(D, cur_ev);
        if (is_hit(cur_ev)) {
            print_digraph("SA HIT: " + name, D, cur_ev);
            return;
        }

        for (int step = 0; step < 250; ++step) {
            int u = V(rng), v = V(rng);
            if (u == v) continue;
            Digraph nxt = D;
            if (oriented) {
                if (nxt.has_arc(u, v)) {
                    nxt.remove_arc(u, v);
                    if (U(rng) < 0.5) nxt.add_arc(v, u);
                } else if (nxt.has_arc(v, u)) {
                    nxt.remove_arc(v, u);
                    if (U(rng) < 0.5) nxt.add_arc(u, v);
                } else {
                    nxt.add_arc(u, v);
                }
            } else {
                if (nxt.has_arc(u, v)) nxt.remove_arc(u, v);
                else nxt.add_arc(u, v);
            }
            if (!nxt.is_source_free()) continue;
            if (sink_free && !nxt.is_sink_free()) continue;
            if (sc_only && !nxt.is_strongly_connected()) continue;

            HallEval nxt_ev;
            double nxt_sc = score_fn(nxt, nxt_ev);
            if (is_hit(nxt_ev)) {
                print_digraph("SA HIT: " + name, nxt, nxt_ev);
                return;
            }
            double temp = 2.0 * (1.0 - (double)step / 250.0) + 0.05;
            if (nxt_sc >= cur_sc || U(rng) < exp((nxt_sc - cur_sc) / temp)) {
                D = nxt;
                cur_sc = nxt_sc;
                cur_ev = nxt_ev;
            }
        }
    }
    cout << "SA NO HIT: " << name << " (n=" << n << ")\n";
}

void run_benchmarks() {
    cout << "\n--- BENCHMARK DIGRAPHS ---\n";
    for (int n : {4, 5, 6, 7}) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        print_digraph("C_" + to_string(n), D, evaluate(D));
    }
    {
        Digraph D(7);
        for (int i = 0; i < 7; ++i) { D.add_arc(i, (i + 1) % 7); D.add_arc(i, (i + 2) % 7); }
        print_digraph("C_7(1,2)", D, evaluate(D));
    }
    {
        Digraph D(9);
        for (int i = 0; i < 9; ++i) { D.add_arc(i, (i + 1) % 9); D.add_arc(i, (i + 4) % 9); }
        print_digraph("C_9(1,4)", D, evaluate(D));
    }
    for (int k : {1, 2}) {
        Digraph D(3 + 3 * k);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < k; ++j)
                D.add_arc(i, 3 + i * k + j);
        print_digraph("T_" + to_string(k) + " (C3 + " + to_string(k) + " sinks/vtx)", D, evaluate(D));
    }
    {
        Digraph D(14);
        int steps[3] = {1, 2, 4};
        for (int i = 0; i < 7; ++i) {
            for (int s : steps) D.add_arc(i, (i + s) % 7);
            D.add_arc(i, 7 + i);
        }
        print_digraph("Paley_7^+", D, evaluate(D));
    }
    {
        Digraph D(18);
        int part[9] = {0,0, 1,1, 2,2, 3,3, 4};
        for (int i = 0; i < 9; ++i) {
            for (int j = 0; j < 9; ++j)
                if (part[i] != part[j]) D.add_arc(i, j);
            D.add_arc(i, 9 + i);
        }
        print_digraph("(K_{2,2,2,2,1}^*)^+", D, evaluate(D));
    }
}

int main() {
    mt19937_64 rng(42);
    run_benchmarks();
    run_exhaustive();
    run_random_sweep(rng);

    cout << "\n--- TARGETED SA ATTACKS ---\n";
    for (int n : {6, 7, 8, 9, 10}) {
        run_targeted_sa(rng, "Ori+SinkFree H1_any", n, true, true, false, false, 1);
        run_targeted_sa(rng, "Ori+SinkFree H2_any", n, true, true, false, false, 2);
        run_targeted_sa(rng, "Ori+SC H1_any", n, true, true, true, false, 1);
        run_targeted_sa(rng, "Ori+SC H2_any", n, true, true, true, false, 2);
    }
    for (int n : {6, 7, 8, 9, 10}) {
        run_targeted_sa(rng, "Ori+Tight H1_any", n, true, false, false, true, 1);
        run_targeted_sa(rng, "Ori+Tight H2_any", n, true, false, false, true, 2);
        run_targeted_sa(rng, "Gen+Tight H1_any", n, false, false, false, true, 1);
    }
    for (int n : {8, 10, 12}) {
        run_targeted_sa(rng, "Ori+AllSF Hd3_any", n, true, false, false, false, 4);
        run_targeted_sa(rng, "Gen+AllSF Hd3_any", n, false, false, false, false, 4);
    }
    return 0;
}
