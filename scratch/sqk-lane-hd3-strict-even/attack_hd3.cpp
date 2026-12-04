#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir, r2, d3;

    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), r2(n_, 0), d3(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }

    void finalize() {
        for (int i = 0; i < n; i++) {
            undir[i] = out[i] | inn[i];
        }
        for (int i = 0; i < n; i++) {
            u64 r = (1ULL << i) | out[i];
            u64 t = out[i];
            while (t) {
                int j = __builtin_ctzll(t);
                t &= t - 1;
                r |= out[j];
            }
            r2[i] = r;

            u64 b1 = undir[i];
            u64 b2 = b1;
            t = b1;
            while (t) {
                int j = __builtin_ctzll(t);
                t &= t - 1;
                b2 |= undir[j];
            }
            u64 b3 = b2;
            t = b2;
            while (t) {
                int j = __builtin_ctzll(t);
                t &= t - 1;
                b3 |= undir[j];
            }
            d3[i] = b3 & ~(1ULL << i);
        }
    }

    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (inn[i] == 0) return false;
        return true;
    }

    bool is_qk(u64 q) const {
        u64 cov = 0, t = q;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            if (out[u] & q) return false;
            cov |= r2[u];
        }
        u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        return cov == all;
    }
};

pair<int, u64> hd3_match_and_violator(const Digraph& D, u64 q, const vector<u64>& nb) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 vmq = all & ~q;
    vector<int> matchR(n, -1), matchL(n, -1);

    function<bool(int, u64&)> dfs = [&](int u, u64& visR) -> bool {
        u64 cand = nb[u] & vmq & ~visR;
        while (cand) {
            int v = __builtin_ctzll(cand);
            cand &= cand - 1;
            visR |= (1ULL << v);
            if (matchR[v] == -1 || dfs(matchR[v], visR)) {
                matchR[v] = u;
                matchL[u] = v;
                return true;
            }
        }
        return false;
    };

    int m = 0;
    u64 t = q;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        u64 visR = 0;
        if (dfs(u, visR)) m++;
    }

    int qsz = __builtin_popcountll(q);
    if (m == qsz) return {m, 0ULL};

    u64 visL = 0, visR = 0;
    vector<int> st;
    t = q;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        if (matchL[u] == -1) {
            visL |= (1ULL << u);
            st.push_back(u);
        }
    }
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        u64 cand = nb[u] & vmq & ~visR;
        while (cand) {
            int v = __builtin_ctzll(cand);
            cand &= cand - 1;
            visR |= (1ULL << v);
            int u2 = matchR[v];
            if (u2 != -1 && !(visL & (1ULL << u2))) {
                visL |= (1ULL << u2);
                st.push_back(u2);
            }
        }
    }
    return {m, visL};
}

u64 cl_qk_induced(const Digraph& D, u64 S) {
    if (S == 0) return 0;
    int v = __builtin_ctzll(S);
    u64 rem = S & ~((1ULL << v) | (D.out[v] & S));
    u64 Qp = cl_qk_induced(D, rem);
    if ((D.inn[v] & Qp) == 0) {
        return Qp | (1ULL << v);
    }
    return Qp;
}

u64 cl_repair(const Digraph& D, u64 P) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 nplusP = P;
    u64 t = P;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        nplusP |= D.out[u];
    }
    u64 W = all & ~nplusP;
    u64 QW = cl_qk_induced(D, W);
    u64 nplusQW = 0;
    t = QW;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        nplusQW |= D.out[u];
    }
    return QW | (P & ~nplusQW);
}

struct PivotResult {
    bool converged;
    int steps;
    bool cycled;
    int cycle_len;
    u64 final_q;
};

PivotResult run_pivot(const Digraph& D, u64 init_q, int variant, int max_steps = 200) {
    u64 q = init_q;
    unordered_map<u64, int> seen;
    for (int step = 0; step < max_steps; step++) {
        auto [m, A] = hd3_match_and_violator(D, q, D.d3);
        int qsz = __builtin_popcountll(q);
        if (m == qsz) {
            return {true, step, false, 0, q};
        }
        if (seen.count(q)) {
            return {false, step, true, step - seen[q], q};
        }
        seen[q] = step;

        u64 target = 0;
        u64 t = A;
        if (variant == 0 || variant == 1 || variant == 4) {
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                target |= D.undir[u];
            }
            if (variant == 1) target &= ~q;
            else target &= ~A;
        } else if (variant == 2) {
            u64 b1 = 0;
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                b1 |= D.undir[u];
            }
            target = b1;
            t = b1;
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                target |= D.undir[u];
            }
            target &= ~A;
        } else if (variant == 3) {
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                target |= D.inn[u];
            }
            target &= ~A;
        }

        u64 Q_rep = cl_qk_induced(D, target);
        u64 P = Q_rep;
        if (variant != 4) {
            u64 adj_rep = Q_rep;
            t = Q_rep;
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                adj_rep |= D.undir[u];
            }
            P |= (q & ~A) & ~adj_rep;
        }
        q = cl_repair(D, P);
    }
    return {false, max_steps, false, 0, q};
}

bool has_hd3_qk(const Digraph& D, u64* witness = nullptr, int* total_qks = nullptr, int max_qks = 500000) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> adj(n);
    for (int i = 0; i < n; i++) adj[i] = (1ULL << i) | D.undir[i];

    bool found = false;
    int cnt = 0;

    function<void(int, u64, u64, u64)> dfs = [&](int v, u64 cur, u64 cov, u64 avail) {
        if (found || cnt >= max_qks) return;
        if (cov == all) {
            cnt++;
            auto [m, A] = hd3_match_and_violator(D, cur, D.d3);
            if (m == __builtin_popcountll(cur)) {
                found = true;
                if (witness) *witness = cur;
                return;
            }
        }
        if (v >= n) return;
        u64 rem = avail & ~((1ULL << v) - 1);
        if (cov != all) {
            u64 mc = cov, t = rem;
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                mc |= D.r2[u];
            }
            if (mc != all) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        dfs(u + 1, cur | (1ULL << u), cov | D.r2[u], avail & ~adj[u]);
        dfs(u + 1, cur, cov, avail & ~(1ULL << u));
    };

    dfs(0, 0, 0, all);
    if (total_qks) *total_qks = cnt;
    return found;
}

Digraph make_SC_Bridge_Tk(int k) {
    int n = 3 + 3 * k + 4;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int x = 3 + 3 * k, y = x + 1, z = x + 2, b = x + 3;
    D.add_arc(x, y); D.add_arc(y, z); D.add_arc(z, x);
    D.add_arc(z, b); D.add_arc(b, 0); D.add_arc(1, b); D.add_arc(2, b);
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < k; j++) {
            int v = 3 + i * k + j;
            D.add_arc(i, v); D.add_arc(v, x);
        }
    }
    D.finalize();
    return D;
}

Digraph make_CH1_ANY_CE(int d) {
    int a = 3 + d, t1 = 8 + 4 * d, t2 = 4 + 2 * d;
    int n = 3 + a + t1 + t2;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < a; i++) {
        int u = 3 + i;
        D.add_arc(0, u);
        D.add_arc(u, 1);
        D.add_arc(u, 2);
    }
    for (int i = 0; i < t1; i++) D.add_arc(1, 3 + a + i);
    for (int i = 0; i < t2; i++) D.add_arc(2, 3 + a + t1 + i);
    D.finalize();
    return D;
}

Digraph make_Petal(int k1, int k2) {
    int n = 3 + 3 * k1 + 3 * k1 * k2;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int idx = 3;
    vector<int> l1;
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < k1; j++) {
            D.add_arc(i, idx);
            l1.push_back(idx++);
        }
    }
    for (int u : l1) {
        for (int j = 0; j < k2; j++) {
            D.add_arc(u, idx++);
        }
    }
    D.finalize();
    return D;
}

Digraph make_Petal3(int k1, int k2, int k3) {
    int n = 3 + 3 * k1 + 3 * k1 * k2 + 3 * k1 * k2 * k3;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int idx = 3;
    vector<int> l1, l2;
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < k1; j++) {
            D.add_arc(i, idx);
            l1.push_back(idx++);
        }
    }
    for (int u : l1) {
        for (int j = 0; j < k2; j++) {
            D.add_arc(u, idx);
            l2.push_back(idx++);
        }
    }
    for (int u : l2) {
        for (int j = 0; j < k3; j++) {
            D.add_arc(u, idx++);
        }
    }
    D.finalize();
    return D;
}

Digraph random_sf(int n, double p, bool oriented, mt19937_64& rng) {
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (oriented) {
                double r = U(rng);
                if (r < p / 2) D.add_arc(i, j);
                else if (r < p) D.add_arc(j, i);
            } else {
                if (U(rng) < p) D.add_arc(i, j);
                if (U(rng) < p) D.add_arc(j, i);
            }
        }
    }
    for (int v = 0; v < n; v++) {
        if (D.inn[v] == 0) {
            int u = rng() % (n - 1);
            if (u >= v) u++;
            if (oriented && ((D.out[v] >> u) & 1)) {
                bool placed = false;
                for (int tries = 0; tries < 20; tries++) {
                    int w = rng() % n;
                    if (w != v && !((D.out[v] >> w) & 1)) {
                        D.add_arc(w, v);
                        placed = true;
                        break;
                    }
                }
                if (!placed) {
                    D.out[v] &= ~(1ULL << u);
                    D.inn[u] &= ~(1ULL << v);
                    D.add_arc(u, v);
                    if (D.inn[u] == 0) {
                        int w = (u + 1) % n;
                        if (w == v) w = (w + 1) % n;
                        D.add_arc(w, u);
                    }
                }
            } else {
                D.add_arc(u, v);
            }
        }
    }
    D.finalize();
    return D;
}

int main() {
    mt19937_64 rng(20261204ULL);

    cout << "=== 1. Structured Gadgets: Hd3_any & Cluster-QK Pivot ===\n";
    vector<pair<string, Digraph>> gadgets;
    gadgets.push_back({"SC_Bridge_T2(n=13)", make_SC_Bridge_Tk(2)});
    gadgets.push_back({"SC_Bridge_T3(n=16)", make_SC_Bridge_Tk(3)});
    gadgets.push_back({"SC_Bridge_T4(n=19)", make_SC_Bridge_Tk(4)});
    gadgets.push_back({"CH1_ANY_CE(d=1,n=25)", make_CH1_ANY_CE(1)});
    gadgets.push_back({"CH1_ANY_CE(d=2,n=32)", make_CH1_ANY_CE(2)});
    gadgets.push_back({"Petal(2,4)(n=33)", make_Petal(2, 4)});
    gadgets.push_back({"Petal(3,4)(n=48)", make_Petal(3, 4)});
    gadgets.push_back({"Petal3(1,2,3)(n=30)", make_Petal3(1, 2, 3)});
    gadgets.push_back({"Petal3(2,2,2)(n=45)", make_Petal3(2, 2, 2)});

    for (auto& [name, D] : gadgets) {
        u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
        u64 q0 = cl_qk_induced(D, all);
        cout << name << " (n=" << D.n << "):";
        for (int var = 0; var <= 4; var++) {
            auto res = run_pivot(D, q0, var, 100);
            cout << " v" << var << "=" << (res.converged ? ("OK:" + to_string(res.steps)) : (res.cycled ? ("CYC:" + to_string(res.cycle_len)) : "MAX"));
        }
        cout << "\n";
    }

    cout << "\n=== 2. Large-Scale Random Stress Test of Cluster-QK Pivot (15,750 digraphs, n=10..24) ===\n";
    for (int var = 0; var <= 4; var++) {
        int total = 0, init_fail = 0, conv = 0, cyc = 0, max_out = 0, max_steps_seen = 0;
        Digraph first_fail;
        u64 first_fail_q0 = 0;
        int first_fail_clen = 0;
        for (int n : {10, 12, 14, 16, 18, 20, 24}) {
            for (int t = 0; t < 450; t++) {
                bool ori = (t % 2 == 0);
                double p = (t % 3 == 0) ? 0.15 : ((t % 3 == 1) ? 0.25 : 0.40);
                Digraph D = random_sf(n, p, ori, rng);
                if (!D.is_source_free()) continue;
                total++;
                u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
                u64 q0 = cl_qk_induced(D, all);
                auto res = run_pivot(D, q0, var, 100);
                if (res.steps > 0 || !res.converged) init_fail++;
                if (res.converged) {
                    conv++;
                    max_steps_seen = max(max_steps_seen, res.steps);
                } else {
                    if (res.cycled) cyc++;
                    else max_out++;
                    if (first_fail.n == 0) {
                        first_fail = D;
                        first_fail_q0 = q0;
                        first_fail_clen = res.cycle_len;
                    }
                }
            }
        }
        cout << "Variant " << var << ": total=" << total << " init_hd3_fail=" << init_fail
             << " converged=" << conv << " cycled=" << cyc << " max_out=" << max_out
             << " max_steps=" << max_steps_seen << "\n";
        if (first_fail.n > 0) {
            cout << "  FIRST FAIL (n=" << first_fail.n << ", cycle_len=" << first_fail_clen << "): out_masks=[";
            for (int i = 0; i < first_fail.n; i++) {
                if (i) cout << ",";
                cout << first_fail.out[i];
            }
            cout << "] init_q=" << first_fail_q0 << "\n";
            if (first_fail.n <= 24) {
                u64 w = 0; int qcnt = 0;
                bool ok = has_hd3_qk(first_fail, &w, &qcnt, 200000);
                cout << "  has_hd3_qk on first_fail: " << ok << " (checked " << qcnt << " QKs)\n";
            }
        }
    }

    cout << "\n=== 3. Targeted SA Attacking Pivot Cycling & Hd3_any (n=10..20) ===\n";
    for (int n : {10, 12, 14, 16, 18, 20}) {
        int best_steps = -1;
        int cyc_found = 0;
        int hd3_any_fails = 0;
        Digraph best_D;
        for (int restart = 0; restart < 40; restart++) {
            bool ori = (restart % 2 == 0);
            Digraph D = random_sf(n, 0.2, ori, rng);
            auto eval = [&](const Digraph& G) -> int {
                u64 all = (1ULL << G.n) - 1;
                int worst = 0;
                for (int s = 0; s < 3; s++) {
                    int v0 = (s * 3) % G.n;
                    u64 rem = all & ~((1ULL << v0) | G.out[v0]);
                    u64 qp = cl_qk_induced(G, rem);
                    u64 q0 = ((G.inn[v0] & qp) == 0) ? (qp | (1ULL << v0)) : qp;
                    auto res = run_pivot(G, q0, 0, 60);
                    if (!res.converged) return 1000;
                    worst = max(worst, res.steps);
                }
                return worst;
            };
            int cur_score = eval(D);
            for (int it = 0; it < 600; it++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                if ((D2.out[u] >> v) & 1) {
                    if (__builtin_popcountll(D2.inn[v]) <= 1) continue;
                    D2.out[u] &= ~(1ULL << v);
                    D2.inn[v] &= ~(1ULL << u);
                } else {
                    if (ori && ((D2.out[v] >> u) & 1)) continue;
                    D2.add_arc(u, v);
                }
                D2.finalize();
                if (!D2.is_source_free()) continue;
                int sc = eval(D2);
                if (sc >= cur_score || (rng() % 100 < 5)) {
                    D = D2;
                    cur_score = sc;
                    if (sc > best_steps) {
                        best_steps = sc;
                        best_D = D;
                    }
                    if (sc >= 1000) {
                        cyc_found++;
                        u64 w = 0; int qcnt = 0;
                        bool ok = has_hd3_qk(D, &w, &qcnt, 200000);
                        if (!ok && qcnt < 200000) hd3_any_fails++;
                        break;
                    }
                }
            }
        }
        cout << "SA n=" << n << ": best_pivot_v0_steps=" << best_steps
             << " cycles_found=" << cyc_found << " hd3_any_fails=" << hd3_any_fails << "\n";
        if (best_steps >= 1000) {
            cout << "  CYCLED DIGRAPH (n=" << best_D.n << "): out_masks=[";
            for (int i = 0; i < best_D.n; i++) {
                if (i) cout << ",";
                cout << best_D.out[i];
            }
            cout << "]\n";
        }
    }
    return 0;
}
