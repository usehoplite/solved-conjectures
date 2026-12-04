#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    uint64_t reach2(uint64_t S) const {
        uint64_t r = S;
        uint64_t n1 = 0;
        for (uint64_t m = S; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            n1 |= out[u];
        }
        r |= n1;
        for (uint64_t m = n1; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            r |= out[u];
        }
        return r;
    }
    uint64_t nplus_closed(uint64_t S) const {
        uint64_t r = S;
        for (uint64_t m = S; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            r |= out[u];
        }
        return r;
    }
    bool is_indep(uint64_t S) const {
        for (uint64_t m = S; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            if (out[u] & S) return false;
        }
        return true;
    }
    int alpha() const {
        int best = 0;
        function<void(int, uint64_t, int)> dfs = [&](int u, uint64_t avail, int cur) {
            if (cur + __builtin_popcountll(avail) <= best) return;
            if (avail == 0) { best = max(best, cur); return; }
            int v = __builtin_ctzll(avail);
            uint64_t next_avail = avail & ~(1ULL << v);
            dfs(v + 1, next_avail & ~out[v] & ~in[v], cur + 1);
            dfs(v + 1, next_avail, cur);
        };
        dfs(0, (1ULL << n) - 1, 0);
        return best;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        for (int s = 0; s < n; s++) {
            uint64_t vis = 1ULL << s, q = 1ULL << s;
            while (q) {
                int u = __builtin_ctzll(q);
                q &= q - 1;
                uint64_t nxt = out[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            if (vis != ((1ULL << n) - 1)) return false;
        }
        return true;
    }
};

vector<uint64_t> all_qks_sub(const Digraph& D, uint64_t mask) {
    vector<uint64_t> res;
    function<void(uint64_t, uint64_t)> dfs_all = [&](uint64_t cur, uint64_t avail) {
        if (avail == 0) {
            if ((D.reach2(cur) & mask) == mask) res.push_back(cur);
            return;
        }
        int v = __builtin_ctzll(avail);
        uint64_t rest = avail & ~(1ULL << v);
        dfs_all(cur | (1ULL << v), rest & ~D.out[v] & ~D.in[v]);
        dfs_all(cur, rest);
    };
    dfs_all(0, mask);
    return res;
}

double weight_of(uint64_t mask, const vector<double>& w) {
    double s = 0;
    for (uint64_t m = mask; m; m &= m - 1) s += w[__builtin_ctzll(m)];
    return s;
}

uint64_t cl_repair(const Digraph& D, uint64_t I, const vector<double>& w, bool best_mode, bool& cycled) {
    uint64_t full = (1ULL << D.n) - 1;
    uint64_t Q = I;
    unordered_set<uint64_t> seen;
    cycled = false;
    while (true) {
        uint64_t B = full & ~D.reach2(Q);
        if (B == 0) return Q;
        if (seen.count(Q)) {
            cycled = true;
            return 0;
        }
        seen.insert(Q);
        auto qbs = all_qks_sub(D, B);
        uint64_t bestQ = 0;
        double bestW = -1;
        for (uint64_t qb : qbs) {
            uint64_t nplus_qb = D.nplus_closed(qb);
            uint64_t cand = qb | (Q & ~nplus_qb);
            double val = best_mode ? weight_of(D.nplus_closed(cand), w)
                                   : weight_of(D.nplus_closed(qb) & B, w);
            if (val > bestW) {
                bestW = val;
                bestQ = cand;
            }
        }
        Q = bestQ;
    }
}

struct EvalRes {
    double exp_raw;
    double exp_cl_best;
    double exp_cl_local;
    double max_qk;
    double Fw;
    int cycles_best;
    int cycles_local;
};

EvalRes eval_normgreedy(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    double W = weight_of(full, w);
    double sum_sq = 0;
    for (double x : w) sum_sq += x * x;
    double Fw = W / 2.0 + sum_sq / (2.0 * W);

    unordered_map<uint64_t, double> dist;
    function<void(uint64_t, uint64_t, double)> rec = [&](uint64_t curI, uint64_t avail, double prob) {
        double Wa = weight_of(avail, w);
        if (Wa <= 1e-15) {
            dist[curI] += prob;
            return;
        }
        for (uint64_t m = avail; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            if (w[v] <= 0) continue;
            double p = prob * (w[v] / Wa);
            uint64_t nxt = avail & ~(1ULL << v) & ~D.out[v] & ~D.in[v];
            rec(curI | (1ULL << v), nxt, p);
        }
    };
    rec(0, full, 1.0);

    double eraw = 0, ebest = 0, eloc = 0;
    int cyc_b = 0, cyc_l = 0;
    auto allq = all_qks_sub(D, full);
    double mqk = 0;
    uint64_t best_global_qk = allq[0];
    for (uint64_t q : allq) {
        double val = weight_of(D.nplus_closed(q), w);
        if (val > mqk) { mqk = val; best_global_qk = q; }
    }

    for (auto& [I, p] : dist) {
        eraw += p * weight_of(D.nplus_closed(I), w);
        bool c1 = false, c2 = false;
        uint64_t q1 = cl_repair(D, I, w, true, c1);
        if (c1) { cyc_b++; q1 = best_global_qk; }
        uint64_t q2 = cl_repair(D, I, w, false, c2);
        if (c2) { cyc_l++; q2 = best_global_qk; }
        ebest += p * weight_of(D.nplus_closed(q1), w);
        eloc += p * weight_of(D.nplus_closed(q2), w);
    }
    return {eraw / W, ebest / W, eloc / W, mqk / W, Fw / W, cyc_b, cyc_l};
}

Digraph rand_digraph(int n, double p_edge, double p_digon, mt19937_64& rng) {
    Digraph D(n);
    uniform_real_distribution<double> U(0, 1);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (U(rng) < p_edge) {
                if (U(rng) < p_digon) {
                    D.add_arc(i, j); D.add_arc(j, i);
                } else {
                    if (U(rng) < 0.5) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(42);
    for (int target_alpha : {2, 3, 99}) {
        double min_best = 1e9, min_loc = 1e9, min_maxqk = 1e9, min_gap_F = 1e9;
        int total_tested = 0, fail_best = 0, fail_loc = 0, fail_F = 0, tot_cyc_b = 0, tot_cyc_l = 0;
        Digraph worstD;
        vector<double> worstW;
        double worst_val = 1e9;

        for (int n = 4; n <= 8; n++) {
            int trials = (n <= 6) ? 800 : 400;
            for (int t = 0; t < trials; t++) {
                double pe = (target_alpha == 2) ? 0.78 : (target_alpha == 3 ? 0.55 : 0.40);
                double pd = (t % 3 == 0) ? 0.2 : 0.0;
                Digraph D = rand_digraph(n, pe, pd, rng);
                if (!D.is_source_free()) continue;
                int a = D.alpha();
                if (target_alpha == 2 && a > 2) continue;
                if (target_alpha == 3 && a != 3) continue;
                if (target_alpha == 99 && a < 3) continue;

                for (int wt = 0; wt < 5; wt++) {
                    vector<double> w(n);
                    if (wt == 0) fill(w.begin(), w.end(), 1.0);
                    else if (wt == 1) {
                        for (int i = 0; i < n; i++) w[i] = (rng() % 5);
                    } else if (wt == 2) {
                        for (int i = 0; i < n; i++) w[i] = (rng() % 2) ? (1 << (rng() % 6)) : 0;
                    } else {
                        for (int i = 0; i < n; i++) w[i] = 1 + (rng() % 100);
                    }
                    double W = 0; for (double x : w) W += x;
                    if (W == 0) continue;

                    auto res = eval_normgreedy(D, w);
                    total_tested++;
                    tot_cyc_b += res.cycles_best;
                    tot_cyc_l += res.cycles_local;
                    min_best = min(min_best, res.exp_cl_best);
                    min_loc = min(min_loc, res.exp_cl_local);
                    min_maxqk = min(min_maxqk, res.max_qk);
                    min_gap_F = min(min_gap_F, res.max_qk - res.Fw);
                    if (res.exp_cl_best < 0.5 - 1e-12) fail_best++;
                    if (res.exp_cl_local < 0.5 - 1e-12) fail_loc++;
                    if (res.max_qk < res.Fw - 1e-12) fail_F++;
                    if (res.exp_cl_best < worst_val) {
                        worst_val = res.exp_cl_best;
                        worstD = D;
                        worstW = w;
                    }
                }
            }
        }
        cout << "=== target_alpha=" << target_alpha << " ===\n";
        cout << "tested=" << total_tested
             << " min_cl_best=" << fixed << setprecision(6) << min_best << " (fails<0.5: " << fail_best << ", cyc=" << tot_cyc_b << ")"
             << " min_cl_loc=" << min_loc << " (fails<0.5: " << fail_loc << ", cyc=" << tot_cyc_l << ")"
             << " min_maxqk=" << min_maxqk << " min(maxqk-F)=" << min_gap_F << " (fails<F: " << fail_F << ")\n";
        if (worst_val < 0.5) {
            cout << "  WORST WITNESS (n=" << worstD.n << ", alpha=" << worstD.alpha() << ", sc=" << worstD.is_sc() << ", val=" << worst_val << "):\n  w=";
            for (double x : worstW) cout << x << " ";
            cout << "\n  arcs:";
            for (int i = 0; i < worstD.n; i++)
                for (int j = 0; j < worstD.n; j++)
                    if (worstD.out[i] & (1ULL << j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
    }
    return 0;
}
