#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn;
    Digraph(int n=0) : n(n), out(n, 0), inn(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        inn[v] &= ~(1ULL << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (!inn[i]) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & inn[i]) return false;
        return true;
    }
};

struct QKInfo {
    vector<u64> qks;
    int min_sz = 1e9;
    bool truncated = false;
};

QKInfo enum_qks(const Digraph& D, int limit = 200000, int max_sz = -1) {
    int n = D.n;
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; i++) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) {
            int j = __builtin_ctzll(o);
            o &= o - 1;
            r |= D.out[j];
        }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    QKInfo info;
    function<void(int, u64, u64, u64, int)> dfs_all = [&](int v, u64 cur, u64 cov, u64 avail, int sz) {
        if ((int)info.qks.size() >= limit) { info.truncated = true; return; }
        if (cov == all) {
            info.qks.push_back(cur);
            if (sz < info.min_sz) info.min_sz = sz;
        }
        if (max_sz >= 0 && sz >= max_sz) return;
        if (v >= n) return;
        u64 rem = avail & (~((1ULL << v) - 1));
        if (cov != all) {
            u64 mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != all) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        dfs_all(u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u], sz + 1);
        dfs_all(u + 1, cur, cov, avail & ~(1ULL << u), sz);
    };
    dfs_all(0, 0, 0, all, 0);
    return info;
}

vector<vector<u64>> build_balls(const Digraph& D, int max_r = 6) {
    int n = D.n;
    vector<u64> undir(n, 0);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    vector<vector<u64>> ball(max_r + 1, vector<u64>(n, 0));
    for (int i = 0; i < n; i++) ball[0][i] = (1ULL << i);
    for (int r = 1; r <= max_r; r++) {
        for (int i = 0; i < n; i++) {
            u64 prev = ball[r - 1][i];
            u64 cur = prev;
            u64 t = prev;
            while (t) {
                int j = __builtin_ctzll(t);
                t &= t - 1;
                cur |= undir[j];
            }
            ball[r][i] = cur;
        }
    }
    return ball;
}

int max_matching(int n, u64 q_mask, const vector<u64>& nb) {
    int mr[64];
    fill(mr, mr + n, -1);
    u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    u64 vmq = all & ~q_mask;
    function<bool(int, u64&)> aug = [&](int u, u64& vis) -> bool {
        u64 cand = nb[u] & vmq & ~vis;
        while (cand) {
            int v = __builtin_ctzll(cand);
            cand &= cand - 1;
            vis |= (1ULL << v);
            if (mr[v] == -1 || aug(mr[v], vis)) {
                mr[v] = u;
                return true;
            }
        }
        return false;
    };
    int m = 0;
    u64 qm = q_mask;
    while (qm) {
        int u = __builtin_ctzll(qm);
        qm &= qm - 1;
        u64 vis = 0;
        if (aug(u, vis)) m++;
    }
    return m;
}

int cluster_hall_deficit(int n, u64 q_mask, int k, const vector<vector<u64>>& ball) {
    u64 rem = q_mask;
    int max_def = -1000000;
    while (rem) {
        int s = __builtin_ctzll(rem);
        u64 comp = (1ULL << s);
        u64 frontier = comp;
        rem &= ~comp;
        while (frontier) {
            int u = __builtin_ctzll(frontier);
            frontier &= frontier - 1;
            u64 nxt = ball[2 * k][u] & rem;
            comp |= nxt;
            frontier |= nxt;
            rem &= ~nxt;
        }
        u64 bk = 0;
        u64 t = comp;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            bk |= ball[k][u];
        }
        bk &= ~q_mask;
        int def = __builtin_popcountll(comp) - __builtin_popcountll(bk);
        if (def > max_def) max_def = def;
    }
    return max_def;
}

struct EvalResult {
    int n, min_qk, n_qks;
    bool ch1_allmin = true, ch1_any = false;
    bool ch2_allmin = true, ch2_any = false;
    bool ch3_allmin = true, ch3_any = false;
    bool h2_allmin = true, h2_any = false;
    bool hd2_allmin = true, hd2_any = false;
    bool hd3_allmin = true, hd3_any = false;
    int best_ch1_def = 1e9, best_hd3_def = 1e9;
};

EvalResult evaluate(const Digraph& D, int limit = 200000) {
    auto info = enum_qks(D, limit);
    auto ball = build_balls(D, 6);
    EvalResult res;
    res.n = D.n;
    res.min_qk = info.min_sz;
    res.n_qks = info.qks.size();
    vector<u64> nb1(D.n), nb2(D.n), nb3(D.n);
    for (int i = 0; i < D.n; i++) {
        nb1[i] = ball[1][i] & ~(1ULL << i);
        nb2[i] = ball[2][i] & ~(1ULL << i);
        nb3[i] = ball[3][i] & ~(1ULL << i);
    }
    for (u64 q : info.qks) {
        int sz = __builtin_popcountll(q);
        int d1 = cluster_hall_deficit(D.n, q, 1, ball);
        int d2 = cluster_hall_deficit(D.n, q, 2, ball);
        int d3 = cluster_hall_deficit(D.n, q, 3, ball);
        res.best_ch1_def = min(res.best_ch1_def, d1);
        if (d1 <= 0) res.ch1_any = true;
        if (d2 <= 0) res.ch2_any = true;
        if (d3 <= 0) res.ch3_any = true;

        int m1 = max_matching(D.n, q, nb1);
        int m2 = max_matching(D.n, q, nb2);
        int m3 = max_matching(D.n, q, nb3);
        res.best_hd3_def = min(res.best_hd3_def, sz - m3);
        if (m1 == sz) res.h2_any = true;
        if (m2 == sz) res.hd2_any = true;
        if (m3 == sz) res.hd3_any = true;

        if (sz == info.min_sz) {
            if (d1 > 0) res.ch1_allmin = false;
            if (d2 > 0) res.ch2_allmin = false;
            if (d3 > 0) res.ch3_allmin = false;
            if (m1 < sz) res.h2_allmin = false;
            if (m2 < sz) res.hd2_allmin = false;
            if (m3 < sz) res.hd3_allmin = false;
        }
    }
    return res;
}

void print_eval(const string& name, const EvalResult& r) {
    cout << name << " (n=" << r.n << ", min_qk=" << r.min_qk << ", #qks=" << r.n_qks << "): "
         << "C_H1[min=" << r.ch1_allmin << ",any=" << r.ch1_any << ",def=" << r.best_ch1_def << "] "
         << "C_H2[min=" << r.ch2_allmin << "] "
         << "H2[min=" << r.h2_allmin << ",any=" << r.h2_any << "] "
         << "Hd2[min=" << r.hd2_allmin << ",any=" << r.hd2_any << "] "
         << "Hd3[min=" << r.hd3_allmin << ",any=" << r.hd3_any << ",def=" << r.best_hd3_def << "]\n";
}

Digraph make_Tk(int k) {
    Digraph D(3 + 3 * k);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < k; j++)
            D.add_arc(i, 3 + i * k + j);
    return D;
}

Digraph make_SC_Bridge_Tk(int k) {
    int n = 3 + 3 * k + 4;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int x = 3 + 3 * k, y = x + 1, z = x + 2, b = x + 3;
    D.add_arc(x, y); D.add_arc(y, z); D.add_arc(z, x);
    D.add_arc(z, b); D.add_arc(b, 0); D.add_arc(1, b); D.add_arc(2, b);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < k; j++) {
            int v = 3 + i * k + j;
            D.add_arc(i, v); D.add_arc(v, x);
        }
    return D;
}

Digraph make_2level_petal(int m, int a, int b, bool make_sc = false) {
    int n = m + m * a + m * a * b + (make_sc ? 3 : 0);
    Digraph D(n);
    for (int i = 0; i < m; i++) D.add_arc(i, (i + 1) % m);
    int id = m;
    vector<int> leaves;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < a; j++) {
            int p = id++;
            D.add_arc(i, p);
            for (int l = 0; l < b; l++) {
                int lf = id++;
                D.add_arc(p, lf);
                leaves.push_back(lf);
            }
        }
    }
    if (make_sc) {
        int x = id++, y = id++, z = id++;
        D.add_arc(x, y); D.add_arc(y, z); D.add_arc(z, x);
        for (int lf : leaves) D.add_arc(lf, x);
        D.add_arc(z, 0);
    }
    return D;
}

Digraph make_3level_petal(int m, int l1, int l2, int l3, bool back_to_hub = false) {
    int n = m + m * l1 + m * l1 * l2 + m * l1 * l2 * l3 + (back_to_hub ? 1 : 0);
    Digraph D(n);
    for (int i = 0; i < m; i++) D.add_arc(i, (i + 1) % m);
    int id = m;
    vector<int> leaves;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < l1; j++) {
            int p = id++;
            D.add_arc(i, p);
            for (int r = 0; r < l2; r++) {
                int q = id++;
                D.add_arc(p, q);
                for (int s = 0; s < l3; s++) {
                    int lf = id++;
                    D.add_arc(q, lf);
                    leaves.push_back(lf);
                }
            }
        }
    }
    if (back_to_hub) {
        int h = id++;
        for (int lf : leaves) D.add_arc(lf, h);
        D.add_arc(h, 0);
    }
    return D;
}

Digraph make_asym_petal(int a, int b) {
    int n = 3 + a + 2 + b;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int id = 3;
    for (int i = 0; i < a; i++) D.add_arc(0, id++);
    int p = id++, q = id++;
    D.add_arc(1, p); D.add_arc(p, q);
    for (int i = 0; i < b; i++) D.add_arc(q, id++);
    return D;
}

Digraph make_multihub(int k1, int k2) {
    int n = 8 + k1 + k2 + k2;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    D.add_arc(3, 4); D.add_arc(4, 5); D.add_arc(5, 3);
    D.add_arc(1, 6); D.add_arc(6, 7); D.add_arc(7, 3);
    int id = 8;
    for (int i = 0; i < k1; i++) D.add_arc(2, id++);
    for (int i = 0; i < k2; i++) D.add_arc(4, id++);
    for (int i = 0; i < k2; i++) D.add_arc(7, id++);
    return D;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    cout << "=== 1. Structured Gadgets (C_H1, C_H2, H2, Hd2, Hd3) ===\n";
    print_eval("T_1", evaluate(make_Tk(1)));
    print_eval("T_2", evaluate(make_Tk(2)));
    print_eval("T_3", evaluate(make_Tk(3)));
    print_eval("SC_Bridge_T2", evaluate(make_SC_Bridge_Tk(2)));
    print_eval("SC_Bridge_T3", evaluate(make_SC_Bridge_Tk(3)));
    print_eval("SC_Bridge_T4", evaluate(make_SC_Bridge_Tk(4)));
    print_eval("2level_C3(2,2)", evaluate(make_2level_petal(3, 2, 2, false)));
    print_eval("2level_C3(2,2)_SC", evaluate(make_2level_petal(3, 2, 2, true)));
    print_eval("3level_C3(1,2,2)", evaluate(make_3level_petal(3, 1, 2, 2, false)));
    print_eval("3level_C3(1,2,2)_hub", evaluate(make_3level_petal(3, 1, 2, 2, true)));
    print_eval("3level_C3(1,2,3)", evaluate(make_3level_petal(3, 1, 2, 3, false), 50000));
    print_eval("asym_petal(4,5)", evaluate(make_asym_petal(4, 5)));
    print_eval("multihub(3,3)", evaluate(make_multihub(3, 3)));

    cout << "\n=== 2. Targeted SA for Tight H2_allmin / Hd2_allmin & C_H1 ===\n";
    mt19937_64 rng(20261204);

    for (int n : {7, 9, 11}) {
        int target_qk = n / 2;
        int tight_found = 0, h2_fail = 0, hd2_fail = 0, ch1_fail = 0;
        for (int trial = 0; trial < 200; trial++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            bool allow_digon = (trial % 2 == 1);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (i != j && (rng() % 100) < 12) {
                        if (!allow_digon && ((D.out[j] >> i) & 1)) continue;
                        D.add_arc(i, j);
                    }
            auto cur_info = enum_qks(D, 5000);
            int cur_min = cur_info.min_sz;
            for (int step = 0; step < 300; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = (D.out[u] >> v) & 1;
                if (had) {
                    if (__builtin_popcountll(D.inn[v]) <= 1) continue;
                    D.del_arc(u, v);
                } else {
                    if (!allow_digon && ((D.out[v] >> u) & 1)) continue;
                    D.add_arc(u, v);
                }
                auto nxt = enum_qks(D, 5000);
                if (nxt.min_sz >= cur_min) {
                    cur_min = nxt.min_sz;
                    if (cur_min == target_qk) {
                        tight_found++;
                        auto ev = evaluate(D, 5000);
                        if (!ev.h2_allmin) {
                            h2_fail++;
                            cout << "[FOUND TIGHT H2_allmin FAIL] n=" << n << " ori=" << D.is_oriented() << " masks:";
                            for (int i = 0; i < n; i++) cout << " " << D.out[i];
                            cout << "\n";
                            print_eval("  tight_ce", ev);
                        }
                        if (!ev.hd2_allmin) hd2_fail++;
                        if (!ev.ch1_allmin) ch1_fail++;
                        if (h2_fail >= 3) break;
                    }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
            if (h2_fail >= 3) break;
        }
        cout << "Tight SA n=" << n << " (target=" << target_qk << "): tight_hits=" << tight_found
             << ", H2_allmin_fails=" << h2_fail << ", Hd2_allmin_fails=" << hd2_fail
             << ", C_H1_allmin_fails=" << ch1_fail << "\n";
    }

    for (int n : {8, 10, 12, 14}) {
        int ch1_min_fails = 0, ch1_any_fails = 0;
        for (int trial = 0; trial < 80; trial++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (i != j && (rng() % 100) < 10) D.add_arc(i, j);
            auto ev = evaluate(D, 3000);
            int cur_score = ev.best_ch1_def * 10 + (ev.ch1_allmin ? 0 : 5);
            for (int step = 0; step < 200; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = (D.out[u] >> v) & 1;
                if (had) {
                    if (__builtin_popcountll(D.inn[v]) <= 1) continue;
                    D.del_arc(u, v);
                } else {
                    D.add_arc(u, v);
                }
                auto nev = evaluate(D, 3000);
                int nscore = nev.best_ch1_def * 10 + (nev.ch1_allmin ? 0 : 5);
                if (nscore >= cur_score) {
                    cur_score = nscore;
                    ev = nev;
                    if (!ev.ch1_allmin) {
                        ch1_min_fails++;
                        if (ch1_min_fails <= 2) {
                            cout << "[FOUND C_H1_allmin FAIL] n=" << n << " ori=" << D.is_oriented() << " masks:";
                            for (int i = 0; i < n; i++) cout << " " << D.out[i];
                            cout << "\n";
                            print_eval("  ch1_min_ce", ev);
                        }
                    }
                    if (!ev.ch1_any) {
                        ch1_any_fails++;
                        cout << "[FOUND C_H1_any FAIL] n=" << n << " ori=" << D.is_oriented() << " masks:";
                        for (int i = 0; i < n; i++) cout << " " << D.out[i];
                        cout << "\n";
                        print_eval("  ch1_any_ce", ev);
                        break;
                    }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
            if (ch1_any_fails > 0) break;
        }
        cout << "C_H1 SA n=" << n << ": C_H1_allmin_fails=" << ch1_min_fails << ", C_H1_any_fails=" << ch1_any_fails << "\n";
    }
    return 0;
}
