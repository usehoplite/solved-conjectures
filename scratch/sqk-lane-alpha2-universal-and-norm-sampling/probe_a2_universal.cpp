#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> adj;
};

static inline void compute_B_M(const Digraph& D, vector<u64>& B, vector<u64>& M, vector<u64>& in_adj) {
    int n = D.n;
    u64 full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    B.assign(n, 0);
    in_adj.assign(n, 0);
    M.assign(n, 0);
    for (int u = 0; u < n; ++u) {
        u64 m = D.adj[u];
        u64 r = (1ULL << u) | m;
        while (m) {
            int w = __builtin_ctzll(m);
            in_adj[w] |= (1ULL << u);
            r |= D.adj[w];
            m &= m - 1;
        }
        B[u] = full ^ r;
    }
    for (int u = 0; u < n; ++u) {
        M[u] = full & ~((1ULL << u) | D.adj[u] | in_adj[u]);
    }
}

static inline bool has_indep3(int n, const vector<u64>& M) {
    for (int u = 0; u < n; ++u) {
        u64 mu = M[u];
        u64 m = mu & ~((1ULL << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctzll(m);
            if ((mu & M[v]) & ~((1ULL << (v + 1)) - 1)) return true;
            m &= m - 1;
        }
    }
    return false;
}

static inline void get_qks_alpha2(const Digraph& D, const vector<u64>& B, const vector<u64>& M,
                                  vector<u64>& q_masks, vector<u64>& cov_masks) {
    int n = D.n;
    q_masks.clear();
    cov_masks.clear();
    for (int u = 0; u < n; ++u) {
        if (B[u] == 0) {
            q_masks.push_back(1ULL << u);
            cov_masks.push_back((1ULL << u) | D.adj[u]);
        }
    }
    for (int u = 0; u < n; ++u) {
        u64 m = M[u] & ~((1ULL << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctzll(m);
            if ((B[u] & B[v]) == 0) {
                q_masks.push_back((1ULL << u) | (1ULL << v));
                cov_masks.push_back((1ULL << u) | (1ULL << v) | D.adj[u] | D.adj[v]);
            }
            m &= m - 1;
        }
    }
}

// MWU to estimate min_w max_Q w(N^+[Q]) / W AND min_w (max_Q w(N^+[Q])/W - (0.5 + 0.5*sum(w^2)))
struct EvalRes {
    double min_wlqk;
    double min_strict_gap;
    double strongsim_val; // min over v of min(Pr[v in N+[Q]], 1 - Pr[v in Q])
    vector<double> worst_w;
};

EvalRes eval_digraph(const Digraph& D, int iters = 400) {
    int n = D.n;
    vector<u64> B, M, in_adj;
    compute_B_M(D, B, M, in_adj);
    vector<u64> qm, cm;
    get_qks_alpha2(D, B, M, qm, cm);
    int k = (int)qm.size();

    // 1. Plain WLQK & strict gap via MWU
    vector<double> w(n, 1.0 / n);
    double min_wlqk = 1.0;
    double min_gap = 1.0;
    vector<double> best_w = w;
    double eta = 0.25;
    for (int t = 1; t <= iters; ++t) {
        double best = -1.0;
        int bi = 0;
        for (int i = 0; i < k; ++i) {
            double s = 0.0;
            u64 mask = cm[i];
            while (mask) {
                int v = __builtin_ctzll(mask);
                s += w[v];
                mask &= mask - 1;
            }
            if (s > best) { best = s; bi = i; }
        }
        double sw2 = 0.0;
        for (double x : w) sw2 += x * x;
        double lb = 0.5 + 0.5 * sw2;
        if (best < min_wlqk) { min_wlqk = best; best_w = w; }
        if (best - lb < min_gap) { min_gap = best - lb; best_w = w; }

        u64 mask = cm[bi];
        double sumw = 0.0;
        for (int v = 0; v < n; ++v) {
            if ((mask >> v) & 1) w[v] *= (1.0 - eta);
            sumw += w[v];
        }
        for (int v = 0; v < n; ++v) w[v] /= sumw;
        if (t % 150 == 0) eta *= 0.5;
    }

    // 2. StrongSim via MWU
    vector<double> a(n, 0.5 / n), b(n, 0.5 / n);
    vector<double> p(k, 0.0);
    eta = 0.25;
    for (int t = 1; t <= iters; ++t) {
        double sumb = 0.0;
        for (double x : b) sumb += x;
        double best = -1.0;
        int bi = 0;
        for (int i = 0; i < k; ++i) {
            double val = sumb;
            u64 m1 = cm[i];
            while (m1) { int v = __builtin_ctzll(m1); val += a[v]; m1 &= m1 - 1; }
            u64 m2 = qm[i];
            while (m2) { int v = __builtin_ctzll(m2); val -= b[v]; m2 &= m2 - 1; }
            if (val > best) { best = val; bi = i; }
        }
        p[bi] += 1.0;
        double tot = 0.0;
        for (int v = 0; v < n; ++v) {
            if ((cm[bi] >> v) & 1) a[v] *= (1.0 - eta);
            if (!((qm[bi] >> v) & 1)) b[v] *= (1.0 - eta);
            tot += a[v] + b[v];
        }
        for (int v = 0; v < n; ++v) { a[v] /= tot; b[v] /= tot; }
        if (t % 150 == 0) eta *= 0.5;
    }
    double ss_min = 1.0;
    for (int v = 0; v < n; ++v) {
        double cov_v = 0.0, inq_v = 0.0;
        for (int i = 0; i < k; ++i) {
            if ((cm[i] >> v) & 1) cov_v += p[i];
            if ((qm[i] >> v) & 1) inq_v += p[i];
        }
        cov_v /= iters;
        inq_v /= iters;
        ss_min = min(ss_min, min(cov_v, 1.0 - inq_v));
    }
    return {min_wlqk, min_gap, ss_min, best_w};
}

Digraph random_alpha2(int n, mt19937_64& rng, double p_ne, double p_dig, bool sf) {
    while (true) {
        vector<u64> M(n, 0);
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        uniform_real_distribution<double> U(0.0, 1.0);
        for (auto [i, j] : pairs) {
            if (U(rng) < p_ne && (M[i] & M[j]) == 0) {
                M[i] |= (1ULL << j);
                M[j] |= (1ULL << i);
            }
        }
        Digraph D{n, vector<u64>(n, 0)};
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if ((M[i] >> j) & 1) continue;
                double r = U(rng);
                if (r < p_dig) {
                    D.adj[i] |= (1ULL << j);
                    D.adj[j] |= (1ULL << i);
                } else if (r < p_dig + (1.0 - p_dig) * 0.5) {
                    D.adj[i] |= (1ULL << j);
                } else {
                    D.adj[j] |= (1ULL << i);
                }
            }
        }
        if (sf) {
            vector<u64> B, M2, in_adj;
            compute_B_M(D, B, M2, in_adj);
            bool ok = true;
            for (int u = 0; u < n; ++u) if (in_adj[u] == 0) ok = false;
            if (!ok) continue;
        }
        return D;
    }
}

int main() {
    mt19937_64 rng(20261204);
    double global_min_wlqk = 1.0;
    double global_min_gap = 1.0;
    double global_min_ss = 1.0;
    Digraph worst_gap_D, worst_ss_D;
    vector<double> worst_gap_w;

    int total = 0;
    for (int n : {4, 5, 6, 7, 8, 10, 12, 16}) {
        for (int rep = 0; rep < 300; ++rep) {
            double p_ne = uniform_real_distribution<double>(0.0, 0.5)(rng);
            double p_dig = uniform_real_distribution<double>(0.0, 0.2)(rng);
            Digraph D = random_alpha2(n, rng, p_ne, p_dig, true);
            auto res = eval_digraph(D, 300);
            if (res.min_wlqk < global_min_wlqk) global_min_wlqk = res.min_wlqk;
            if (res.min_strict_gap < global_min_gap) {
                global_min_gap = res.min_strict_gap;
                worst_gap_D = D;
                worst_gap_w = res.worst_w;
            }
            if (res.strongsim_val < global_min_ss) {
                global_min_ss = res.strongsim_val;
                worst_ss_D = D;
            }
            total++;
        }
    }
    cout << "Random sweep (" << total << " sf alpha<=2 graphs, n=4..16):\n";
    cout << "  min_wlqk       = " << fixed << setprecision(6) << global_min_wlqk << "\n";
    cout << "  min_strict_gap = " << global_min_gap << "\n";
    cout << "  min_strongsim  = " << global_min_ss << "\n";
    if (global_min_gap < -1e-6) {
        cout << "  FOUND STRICT GAP VIOLATION at n=" << worst_gap_D.n << "!\n";
        for (int u = 0; u < worst_gap_D.n; ++u) cout << "    adj[" << u << "]=" << worst_gap_D.adj[u] << " w=" << worst_gap_w[u] << "\n";
    }
    if (global_min_ss < 0.495) {
        cout << "  FOUND STRONGSIM SUSPECT at n=" << worst_ss_D.n << " (val=" << global_min_ss << ")!\n";
        for (int u = 0; u < worst_ss_D.n; ++u) cout << "    adj[" << u << "]=" << worst_ss_D.adj[u] << "\n";
    }

    // Now run SA specifically minimizing min_strict_gap and min_strongsim!
    cout << "\nRunning SA to minimize strict_gap and strongsim on n=6,8,10,12...\n";
    for (int n : {6, 8, 10, 12}) {
        Digraph D = random_alpha2(n, rng, 0.3, 0.05, true);
        auto cur = eval_digraph(D, 250);
        double best_gap = cur.min_strict_gap;
        double best_ss = cur.strongsim_val;
        double best_wlqk = cur.min_wlqk;
        Digraph best_gap_D = D, best_ss_D = D;
        for (int step = 0; step < 1500; ++step) {
            Digraph D2 = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            int mode = rng() % 4; // 0: u->v, 1: v->u, 2: digon, 3: non-edge
            D2.adj[u] &= ~(1ULL << v);
            D2.adj[v] &= ~(1ULL << u);
            if (mode == 0) D2.adj[u] |= (1ULL << v);
            else if (mode == 1) D2.adj[v] |= (1ULL << u);
            else if (mode == 2) { D2.adj[u] |= (1ULL << v); D2.adj[v] |= (1ULL << u); }
            vector<u64> B, M, in_adj;
            compute_B_M(D2, B, M, in_adj);
            if (has_indep3(n, M)) continue;
            bool sf = true;
            for (int x = 0; x < n; ++x) if (in_adj[x] == 0) sf = false;
            if (!sf) continue;
            auto r2 = eval_digraph(D2, 200);
            double e1 = min(cur.min_strict_gap, cur.strongsim_val - 0.5);
            double e2 = min(r2.min_strict_gap, r2.strongsim_val - 0.5);
            if (e2 <= e1 || uniform_real_distribution<double>(0,1)(rng) < exp((e1 - e2) / 0.01)) {
                D = D2; cur = r2;
            }
            if (r2.min_wlqk < best_wlqk) best_wlqk = r2.min_wlqk;
            if (r2.min_strict_gap < best_gap) { best_gap = r2.min_strict_gap; best_gap_D = D2; }
            if (r2.strongsim_val < best_ss) { best_ss = r2.strongsim_val; best_ss_D = D2; }
        }
        cout << "  n=" << n << ": best_wlqk=" << best_wlqk << " best_gap=" << best_gap << " best_ss=" << best_ss << "\n";
        if (best_gap < -1e-4) {
            cout << "    STRICT GAP < 0 witness at n=" << n << ":\n";
            for (int u = 0; u < n; ++u) cout << "      adj[" << u << "]=" << best_gap_D.adj[u] << "\n";
        }
        if (best_ss < 0.49) {
            cout << "    STRONGSIM < 0.49 witness at n=" << n << ":\n";
            for (int u = 0; u < n; ++u) cout << "      adj[" << u << "]=" << best_ss_D.adj[u] << "\n";
        }
    }
    return 0;
}
