#include <bits/stdc++.h>
using namespace std;

// Bitmask digraph up to n=16
struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
};

vector<uint32_t> get_qks(const Digraph& D, uint32_t submask) {
    // Enumerate all QKs of D[submask]
    int verts[16], k = 0;
    for (int i = 0; i < D.n; ++i) if ((submask >> i) & 1) verts[k++] = i;
    vector<uint32_t> qks;
    if (k == 0) { qks.push_back(0); return qks; }
    // Backtrack independent sets
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == k) {
            if (cur == 0) return;
            // Check 2-reachability within submask
            uint32_t n1 = cur;
            for (int i = 0; i < k; ++i) {
                int v = verts[i];
                if ((cur >> v) & 1) n1 |= (D.out[v] & submask);
            }
            uint32_t n2 = n1;
            for (int i = 0; i < k; ++i) {
                int v = verts[i];
                if ((n1 >> v) & 1) n2 |= (D.out[v] & submask);
            }
            if ((n2 & submask) == submask) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!((forb >> v) & 1)) {
            uint32_t nf = forb | D.out[v] | D.in[v] | (1u << v);
            dfs(idx + 1, cur | (1u << v), nf);
        }
    };
    dfs(0, 0, 0);
    return qks;
}

uint32_t closed_out(const Digraph& D, uint32_t S, uint32_t submask) {
    uint32_t res = S;
    for (int i = 0; i < D.n; ++i) if ((S >> i) & 1) res |= D.out[i];
    return res & submask;
}

double sum_w(const vector<double>& w, uint32_t mask) {
    double s = 0;
    for (int i = 0; i < (int)w.size(); ++i) if ((mask >> i) & 1) s += w[i];
    return s;
}

// Check CL lift for (D, w)
// Returns pair(best_univ_gap, best_exist_gap) where gap >= 0 means success
pair<double, double> check_cl_plain(const Digraph& D, const vector<double>& w) {
    uint32_t full = (1u << D.n) - 1;
    double W = sum_w(w, full);
    double best_univ = -1e9;
    double best_exist = -1e9;
    for (int v = 0; v < D.n; ++v) {
        uint32_t nv = (1u << v) | D.out[v];
        uint32_t H = full & ~nv;
        double WH = sum_w(w, H);
        auto qksH = get_qks(D, H);
        double worst_for_v = 1e9;
        double best_for_v = -1e9;
        int cnt = 0;
        for (uint32_t qp : qksH) {
            uint32_t covH = closed_out(D, qp, H);
            if (sum_w(w, covH) + 1e-12 >= 0.5 * WH) {
                cnt++;
                // CL lift
                uint32_t covD_qp = closed_out(D, qp, full);
                uint32_t Q = ((covD_qp >> v) & 1) ? qp : (qp | (1u << v));
                uint32_t covD = closed_out(D, Q, full);
                double gap = sum_w(w, covD) - 0.5 * W;
                worst_for_v = min(worst_for_v, gap);
                best_for_v = max(best_for_v, gap);
            }
        }
        if (cnt > 0) {
            best_univ = max(best_univ, worst_for_v);
            best_exist = max(best_exist, best_for_v);
        }
    }
    return {best_univ, best_exist};
}

// Check (w,c)-dual algebraic inequalities:
// (1) w(v) + c(N+[v]) >= w(N+(v))
// (2) w(N+[v]) + c(N+(v)) >= c(v)
// Returns max_v min(lhs1 - rhs1, lhs2 - rhs2)
double check_wc_alg(const Digraph& D, const vector<double>& w, const vector<double>& c) {
    double best = -1e9;
    for (int v = 0; v < D.n; ++v) {
        double wv = w[v], cv = c[v];
        double w_nout = sum_w(w, D.out[v]);
        double c_nout = sum_w(c, D.out[v]);
        double g1 = wv + cv + c_nout - w_nout;
        double g2 = wv + w_nout + c_nout - cv;
        best = max(best, min(g1, g2));
    }
    return best;
}

Digraph rand_digraph(int n, double p_arc, bool allow_digons, mt19937& rng) {
    Digraph D(n);
    uniform_real_distribution<double> U(0, 1);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (allow_digons) {
                if (U(rng) < p_arc) D.add_arc(i, j);
                if (U(rng) < p_arc) D.add_arc(j, i);
            } else {
                if (U(rng) < p_arc) {
                    if (U(rng) < 0.5) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        }
    }
    return D;
}

Digraph rand_alpha2(int n, double p_nonedge, bool allow_digons, mt19937& rng) {
    // Co-bipartite or general alpha<=2 (triangle-free complement)
    Digraph D(n);
    uniform_real_distribution<double> U(0, 1);
    // Start with tournament/semicomplete, then delete edges without creating K_3 in complement
    bool nonadj[16][16] = {};
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [i, j] : pairs) {
        if (U(rng) < p_nonedge) {
            bool tri = false;
            for (int k = 0; k < n; ++k) if (nonadj[i][k] && nonadj[j][k]) { tri = true; break; }
            if (!tri) nonadj[i][j] = nonadj[j][i] = true;
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (nonadj[i][j]) continue;
            if (allow_digons && U(rng) < 0.25) {
                D.add_arc(i, j); D.add_arc(j, i);
            } else if (U(rng) < 0.5) D.add_arc(i, j);
            else D.add_arc(j, i);
        }
    }
    return D;
}

int main() {
    mt19937 rng(42);
    uniform_real_distribution<double> U(0, 1);

    cout << "=== Part 1A: Plain WLQK Best-Pivot CL Safe Lift (General Digraphs) ===" << endl;
    for (int n = 4; n <= 8; ++n) {
        int univ_fail = 0, exist_fail = 0, trials = (n <= 6 ? 2000 : 800);
        double min_univ = 1e9, min_exist = 1e9;
        Digraph worst_D; vector<double> worst_w;
        Digraph worst_ex_D; vector<double> worst_ex_w;
        for (int t = 0; t < trials; ++t) {
            bool dig = (t % 2 == 1);
            double p = dig ? (0.2 + 0.5 * U(rng)) : (0.3 + 0.7 * U(rng));
            Digraph D = rand_digraph(n, p, dig, rng);
            vector<double> w(n);
            double s = 0;
            for (int i = 0; i < n; ++i) { w[i] = (U(rng) < 0.2 ? 0.0 : U(rng)); s += w[i]; }
            if (s < 1e-9) { w[0] = 1.0; s = 1.0; }
            for (int i = 0; i < n; ++i) w[i] /= s;
            auto [gu, ge] = check_cl_plain(D, w);
            if (gu < -1e-9) { univ_fail++; if (gu < min_univ) { min_univ = gu; worst_D = D; worst_w = w; } }
            else min_univ = min(min_univ, gu);
            if (ge < -1e-9) { exist_fail++; if (ge < min_exist) { min_exist = ge; worst_ex_D = D; worst_ex_w = w; } }
            else min_exist = min(min_exist, ge);
        }
        cout << "n=" << n << " trials=" << trials
             << " univ_fail=" << univ_fail << " (min=" << min_univ << ")"
             << " exist_fail=" << exist_fail << " (min=" << min_exist << ")" << endl;
        if (exist_fail > 0 && n <= 6) {
            cout << "  EXIST FAIL witness n=" << n << ": w=[";
            for (int i = 0; i < n; ++i) cout << (i?",":"") << worst_ex_w[i];
            cout << "] arcs:";
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (worst_ex_D.has_arc(i,j)) cout << " " << i << "->" << j;
            cout << endl;
        }
        if (univ_fail > 0 && n <= 5) {
            cout << "  UNIV FAIL witness n=" << n << ": w=[";
            for (int i = 0; i < n; ++i) cout << (i?",":"") << worst_w[i];
            cout << "] arcs:";
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (worst_D.has_arc(i,j)) cout << " " << i << "->" << j;
            cout << endl;
        }
    }

    cout << "\n=== Part 1B: Plain WLQK Best-Pivot CL Safe Lift (alpha<=2 Digraphs) ===" << endl;
    for (int n = 5; n <= 9; ++n) {
        int univ_fail = 0, exist_fail = 0, trials = (n <= 7 ? 2000 : 800);
        double min_univ = 1e9, min_exist = 1e9;
        Digraph worst_D; vector<double> worst_w;
        for (int t = 0; t < trials; ++t) {
            bool dig = (t % 2 == 1);
            Digraph D = rand_alpha2(n, 0.4, dig, rng);
            vector<double> w(n);
            double s = 0;
            for (int i = 0; i < n; ++i) { w[i] = (U(rng) < 0.2 ? 0.0 : U(rng)); s += w[i]; }
            if (s < 1e-9) { w[0] = 1.0; s = 1.0; }
            for (int i = 0; i < n; ++i) w[i] /= s;
            auto [gu, ge] = check_cl_plain(D, w);
            if (gu < -1e-9) { univ_fail++; if (gu < min_univ) { min_univ = gu; worst_D = D; worst_w = w; } }
            else min_univ = min(min_univ, gu);
            if (ge < -1e-9) exist_fail++;
            min_exist = min(min_exist, ge);
        }
        cout << "alpha<=2 n=" << n << " trials=" << trials
             << " univ_fail=" << univ_fail << " (min=" << min_univ << ")"
             << " exist_fail=" << exist_fail << " (min=" << min_exist << ")" << endl;
    }

    cout << "\n=== Part 1C: (w,c)-Dual Algebraic CL Inequalities ===" << endl;
    for (int n = 3; n <= 7; ++n) {
        int fail_ori = 0, fail_dig = 0, trials = 5000;
        double min_ori = 1e9, min_dig = 1e9;
        Digraph worst_D; vector<double> worst_w, worst_c;
        for (int t = 0; t < trials; ++t) {
            bool dig = (t % 2 == 1);
            Digraph D = rand_digraph(n, dig ? 0.4 : 0.6, dig, rng);
            vector<double> w(n), c(n);
            double s = 0;
            for (int i = 0; i < n; ++i) {
                w[i] = (U(rng) < 0.3 ? 0.0 : U(rng));
                c[i] = (U(rng) < 0.3 ? 0.0 : U(rng));
                s += w[i] + c[i];
            }
            if (s < 1e-9) { w[0] = 1.0; s = 1.0; }
            for (int i = 0; i < n; ++i) { w[i] /= s; c[i] /= s; }
            double g = check_wc_alg(D, w, c);
            if (!dig) {
                if (g < -1e-9) { fail_ori++; if (g < min_ori) { min_ori = g; worst_D = D; worst_w = w; worst_c = c; } }
                else min_ori = min(min_ori, g);
            } else {
                if (g < -1e-9) fail_dig++;
                min_dig = min(min_dig, g);
            }
        }
        cout << "n=" << n << " ori_fail=" << fail_ori << " (min=" << min_ori << ")"
             << " dig_fail=" << fail_dig << " (min=" << min_dig << ")" << endl;
        if (fail_ori > 0 && n <= 5) {
            cout << "  WC-ALG ORI FAIL n=" << n << " w=[";
            for (int i = 0; i < n; ++i) cout << (i?",":"") << worst_w[i];
            cout << "] c=[";
            for (int i = 0; i < n; ++i) cout << (i?",":"") << worst_c[i];
            cout << "] arcs:";
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (worst_D.has_arc(i,j)) cout << " " << i << "->" << j;
            cout << endl;
        }
    }
    return 0;
}
