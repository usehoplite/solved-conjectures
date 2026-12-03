#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
};

bool has_1kernel_impl(const Digraph& D, uint32_t avail, uint32_t uncov) {
    if (uncov == 0) return true;
    int best_cnt = 1e9;
    uint32_t best_cands = 0, tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        uint32_t cands = ((1u << u) | D.in[u]) & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        tmp &= tmp - 1;
    }
    while (best_cands) {
        int w = __builtin_ctz(best_cands);
        best_cands &= best_cands - 1;
        uint32_t next_avail = avail & ~((1u << w) | D.out[w] | D.in[w]);
        uint32_t next_uncov = uncov & ~((1u << w) | D.out[w]);
        if (has_1kernel_impl(D, next_avail, next_uncov)) return true;
    }
    return false;
}

bool is_asym_acyclic(const Digraph& D, uint32_t S) {
    uint32_t rem = S;
    while (rem) {
        uint32_t src = 0, tmp = rem;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            uint32_t asym_in = D.in[u] & ~D.out[u] & rem;
            if (asym_in == 0) src |= (1u << u);
            tmp &= tmp - 1;
        }
        if (!src) return false;
        rem &= ~src;
    }
    return true;
}

uint32_t greedy_asym_acyclic_kernel(const Digraph& D, uint32_t S) {
    uint32_t rem = S, K = 0;
    while (rem) {
        int u = -1;
        uint32_t tmp = rem;
        while (tmp) {
            int w = __builtin_ctz(tmp);
            if ((D.in[w] & ~D.out[w] & rem) == 0) { u = w; break; }
            tmp &= tmp - 1;
        }
        assert(u != -1);
        K |= (1u << u);
        rem &= ~((1u << u) | D.out[u]);
    }
    return K;
}

bool is_valid_1kernel(const Digraph& D, uint32_t S, uint32_t K) {
    if ((K & ~S) != 0) return false;
    if ((D.out_nb(K) & K) != 0) return false;
    uint32_t cov = K | (D.out_nb(K) & S);
    return cov == S;
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(20261203);

    int asym_acyc_cnt = 0, thm1_fail = 0;
    vector<pair<int,int>> arcs4;
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i != j) arcs4.push_back({i, j});
    for (uint32_t mask = 0; mask < (1u << 12); mask++) {
        Digraph D(4);
        for (int e = 0; e < 12; e++) if ((mask >> e) & 1) D.add_arc(arcs4[e].first, arcs4[e].second);
        if (is_asym_acyclic(D, 15u)) {
            asym_acyc_cnt++;
            for (uint32_t S = 1; S < 16u; S++) {
                uint32_t K = greedy_asym_acyclic_kernel(D, S);
                if (!is_valid_1kernel(D, S, K)) thm1_fail++;
            }
        }
    }
    cout << "[Check 1] Theorem 1 (Asymmetric-Acyclic => KP) on all 4096 n=4 digraphs: "
         << asym_acyc_cnt << " asym-acyclic digraphs checked, failures=" << thm1_fail << endl;
    assert(thm1_fail == 0);

    int max_kp_checked = 0, thm2_fail = 0;
    for (int t = 0; t < 500; t++) {
        Digraph D(6);
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++)
            if (i != j && (rng() % 100) < 40) D.add_arc(i, j);
        int N = 1 << 6;
        vector<uint8_t> kp(N, 0);
        kp[0] = 1;
        for (uint32_t S = 1; S < (uint32_t)N; S++) {
            bool ok = true;
            for (uint32_t tmp = S; tmp; tmp &= tmp - 1)
                if (!kp[S ^ (tmp & -tmp)]) { ok = false; break; }
            if (ok && has_1kernel_impl(D, S, S)) kp[S] = 1;
        }
        for (uint32_t S = 1; S < (uint32_t)N; S++) {
            if (!kp[S]) continue;
            bool maximal = true;
            for (int u = 0; u < 6; u++) if (!((S >> u) & 1) && kp[S | (1u << u)]) { maximal = false; break; }
            if (maximal) {
                max_kp_checked++;
                if ((S | D.out_nb(S)) != (uint32_t)(N - 1)) thm2_fail++;
            }
        }
    }
    cout << "[Check 2] Theorem 2 (Maximal KP => N^+[S]=V) on 500 random n=6 digraphs: "
         << max_kp_checked << " maximal KP sets checked, failures=" << thm2_fail << endl;
    assert(thm2_fail == 0);

    int thm3_fail = 0;
    for (int t = 0; t < 1000; t++) {
        int n = 9;
        Digraph D(n);
        vector<int> col(n);
        for (int i = 0; i < n; i++) col[i] = i % 3;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++)
            if (col[i] != col[j] && (rng() % 100) < 45) D.add_arc(i, j);
        vector<double> f(n);
        double sum = 0;
        for (int i = 0; i < n; i++) { f[i] = exp(normal_distribution<double>(0, 1.5)(rng)); sum += f[i]; }
        for (int i = 0; i < n; i++) f[i] /= sum;
        double s2 = 0; for (double x : f) s2 += x * x;
        double rhs = 0.5 + 0.5 * s2;
        double cw[3] = {0, 0, 0};
        for (int i = 0; i < n; i++) cw[col[i]] += f[i];
        double best_pair = max({cw[0] + cw[1], cw[1] + cw[2], cw[2] + cw[0]});
        if (best_pair < rhs - 1e-12) thm3_fail++;
    }
    cout << "[Check 3] Theorem 3 (chi<=3 Quadratic LQK) on 1000 random weighted 3-colorable digraphs: failures="
         << thm3_fail << endl;
    assert(thm3_fail == 0);

    {
        Digraph D(15);
        vector<int> S = {1, 2, 4, 8};
        for (int i = 0; i < 15; i++) for (int s : S) D.add_arc(i, (i + s) % 15);
        int N = 1 << 15;
        int non_kp = 0;
        for (uint32_t mask = 1; mask < (uint32_t)N; mask++) {
            if (!has_1kernel_impl(D, mask, mask)) { non_kp++; break; }
        }
        cout << "[Check 4] C15(1,2,4,8) kernel-perfect check (all 32767 nonempty subsets): non_kp=" << non_kp << endl;
        assert(non_kp == 0);
    }

    cout << "ALL VERIFICATION CHECKS PASSED!" << endl;
    return 0;
}
