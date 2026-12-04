#include <bits/stdc++.h>
using namespace std;

// Fast minimax LP via Projected Subgradient / Hedge (Multiplicative Weights)
// to compute min_{w in Delta(V)} max_{Q in F} w(N^+[Q])
// Returns upper bound on the minimax value (from best w found), plus exact check if < 0.5
struct Digraph {
    int n;
    uint32_t out[24], in[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void enum_qks(vector<uint32_t>& qks, int cap = 50000) const {
        qks.clear();
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if ((int)qks.size() >= cap) return;
            if (idx == n) {
                uint32_t n1 = cur, m = cur;
                while (m) { int v = __builtin_ctz(m); n1 |= out[v]; m &= m - 1; }
                uint32_t n2 = n1; m = n1 & ~cur;
                while (m) { int v = __builtin_ctz(m); n2 |= out[v]; m &= m - 1; }
                if (n2 == full) qks.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1u)) {
                self(self, idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
            }
        };
        dfs(dfs, 0, 0, 0);
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
};

// Enumerate all out-kernels of D[mask]
void enum_out_kernels(const Digraph& D, uint32_t mask, vector<uint32_t>& out_ks, int cap = 2000) {
    out_ks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
        if ((int)out_ks.size() >= cap) return;
        if (idx == k) {
            if ((D.closed_out(cur) & mask) == mask) out_ks.push_back(cur);
            return;
        }
        int v = verts[idx];
        self(self, idx + 1, cur, forbid);
        if (!((forbid >> v) & 1u)) {
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
        }
    };
    dfs(dfs, 0, 0, 0);
}

// Enumerate all QKs of D[mask]
void enum_sub_qks(const Digraph& D, uint32_t mask, vector<uint32_t>& qks, int cap = 5000) {
    qks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
        if ((int)qks.size() >= cap) return;
        if (idx == k) {
            uint32_t n1 = D.closed_out(cur) & mask;
            uint32_t n2 = D.closed_out(n1) & mask;
            if (n2 == mask) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        self(self, idx + 1, cur, forbid);
        if (!((forbid >> v) & 1u)) {
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
        }
    };
    dfs(dfs, 0, 0, 0);
}

// Compute min_{w in Delta(V)} max_{S in covs} w(S) using Fictitious Play / MWU
// Returns (best_val, best_w)
pair<double, vector<double>> minimax_cover(int n, const vector<uint32_t>& covs, int iters = 800) {
    // Deduplicate covs
    vector<uint32_t> uniq = covs;
    sort(uniq.begin(), uniq.end());
    uniq.erase(unique(uniq.begin(), uniq.end()), uniq.end());
    int m = (int)uniq.size();
    vector<double> w(n, 1.0 / n);
    vector<double> best_w = w;
    double best_val = 1.0;

    // Multiplicative weights on w (minimizing max_j w(S_j))
    vector<double> cum_loss(n, 0.0);
    for (int t = 1; t <= iters; t++) {
        // Find max_j w(S_j)
        double mx = -1.0;
        int best_j = 0;
        for (int j = 0; j < m; j++) {
            double s = 0.0;
            uint32_t mask = uniq[j];
            while (mask) {
                int v = __builtin_ctz(mask);
                s += w[v];
                mask &= mask - 1;
            }
            if (s > mx) { mx = s; best_j = j; }
        }
        if (mx < best_val) {
            best_val = mx;
            best_w = w;
        }
        // Penalize vertices in uniq[best_j]
        double eta = 2.0 / sqrt((double)t);
        uint32_t mask = uniq[best_j];
        double sum_w = 0.0;
        for (int i = 0; i < n; i++) {
            if ((mask >> i) & 1u) w[i] *= exp(-eta);
            sum_w += w[i];
        }
        for (int i = 0; i < n; i++) w[i] /= sum_w;
    }
    return {best_val, best_w};
}

int main() {
    mt19937 rng(12345);

    // Build 3-OKP Theorem 2.3 family for partition A[0], A[1], A[2]
    auto build_3okp_thm23 = [&](const Digraph& D, uint32_t A[3], vector<uint32_t>& covs) {
        covs.clear();
        for (int i = 0; i < 3; i++) {
            uint32_t W = D.full & ~D.closed_out(A[i]);
            vector<uint32_t> qws;
            enum_sub_qks(D, W, qws, 2000);
            for (uint32_t qw : qws) {
                uint32_t remA = A[i] & ~D.closed_out(qw);
                vector<uint32_t> ks;
                enum_out_kernels(D, remA, ks, 500);
                for (uint32_t k : ks) {
                    uint32_t Q = qw | k;
                    covs.push_back(D.closed_out(Q));
                }
            }
        }
    };

    // Test 1: Random 3-acyclic digraphs (with & without digons, with & without sources)
    cout << "=== Test 1: 3-Acyclic Plain WLQK & 3-OKP Thm 2.3 Family ===\n";
    for (int allow_digons : {0, 1}) {
        for (int n : {6, 9, 12, 15}) {
            double min_all_qk = 1.0, min_thm23 = 1.0;
            int fails_all = 0, fails_thm23 = 0;
            int trials = (n <= 12 ? 300 : 80);
            for (int t = 0; t < trials; t++) {
                Digraph D(n);
                uint32_t A[3] = {0, 0, 0};
                int cls[24];
                for (int i = 0; i < n; i++) {
                    cls[i] = i % 3;
                    A[cls[i]] |= (1u << i);
                }
                double p_in = 0.3 + 0.5 * ((double)(rng() % 100) / 100.0);
                double p_cross = 0.2 + 0.6 * ((double)(rng() % 100) / 100.0);
                for (int u = 0; u < n; u++) {
                    for (int v = u + 1; v < n; v++) {
                        if (cls[u] == cls[v]) {
                            // Acyclic inside class: only u -> v
                            if ((double)(rng() % 1000) / 1000.0 < p_in) D.add_arc(u, v);
                        } else {
                            double r = (double)(rng() % 1000) / 1000.0;
                            if (r < p_cross) {
                                int dir = rng() % (allow_digons ? 3 : 2);
                                if (dir == 0) D.add_arc(u, v);
                                else if (dir == 1) D.add_arc(v, u);
                                else { D.add_arc(u, v); D.add_arc(v, u); }
                            }
                        }
                    }
                }
                vector<uint32_t> cov23;
                build_3okp_thm23(D, A, cov23);
                auto [v23, w23] = minimax_cover(n, cov23, 500);
                if (v23 < min_thm23) min_thm23 = v23;
                if (v23 < 0.499) {
                    fails_thm23++;
                    // Check ALL QKs!
                    vector<uint32_t> qks;
                    D.enum_qks(qks, 50000);
                    vector<uint32_t> cov_all;
                    for (uint32_t q : qks) cov_all.push_back(D.closed_out(q));
                    auto [vall, wall] = minimax_cover(n, cov_all, 800);
                    if (vall < min_all_qk) min_all_qk = vall;
                    if (vall < 0.499) {
                        fails_all++;
                        cout << "  !!! ALL-QK WLQK FAIL !!! n=" << n << " digons=" << allow_digons
                             << " vall=" << vall << " v23=" << v23 << "\n";
                    } else if (fails_thm23 <= 2) {
                        cout << "  [Thm23-family fail, ALL-QK passes] n=" << n << " digons=" << allow_digons
                             << " v23=" << v23 << " vall=" << vall << "\n";
                    }
                }
            }
            cout << "3-acyclic n=" << n << " digons=" << allow_digons
                 << " trials=" << trials << " min_thm23=" << fixed << setprecision(4) << min_thm23
                 << " fails_thm23=" << fails_thm23 << " fails_all=" << fails_all << "\n" << flush;
        }
    }

    // Test 2: SA specifically attacking 3-acyclic & 6-colorable Plain WLQK (and Thm23 family!)
    cout << "\n=== Test 2: SA attacking 3-Acyclic & 6-Colorable Plain WLQK ===\n";
    for (int mode : {0, 1}) { // 0 = 3-acyclic oriented, 1 = 6-colorable oriented
        for (int n : {9, 12}) {
            double best_all = 1.0;
            for (int trial = 0; trial < 20; trial++) {
                Digraph D(n);
                int cls[24];
                for (int i = 0; i < n; i++) cls[i] = i % (mode == 0 ? 3 : 6);
                for (int u = 0; u < n; u++) {
                    for (int v = u + 1; v < n; v++) {
                        if (mode == 0 && cls[u] == cls[v]) {
                            if (rng() % 2) D.add_arc(u, v);
                        } else if (cls[u] != cls[v]) {
                            int r = rng() % 3;
                            if (r == 0) D.add_arc(u, v);
                            else if (r == 1) D.add_arc(v, u);
                        }
                    }
                }
                auto eval = [&](const Digraph& G) -> double {
                    vector<uint32_t> qks;
                    G.enum_qks(qks, 5000);
                    if (qks.empty() || (int)qks.size() >= 5000) return 1.0;
                    vector<uint32_t> covs;
                    covs.reserve(qks.size());
                    for (uint32_t q : qks) covs.push_back(G.closed_out(q));
                    return minimax_cover(n, covs, 250).first;
                };
                double cur = eval(D);
                for (int s = 0; s < 300; s++) {
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (u > v) swap(u, v);
                    if (mode == 0 && cls[u] == cls[v]) {
                        // Toggle u->v only
                        if ((cand.out[u] >> v) & 1u) { cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u); }
                        else cand.add_arc(u, v);
                    } else if (cls[u] != cls[v]) {
                        int op = rng() % 3;
                        cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                        cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                        if (op == 0) cand.add_arc(u, v);
                        else if (op == 1) cand.add_arc(v, u);
                    } else continue;
                    double nv = eval(cand);
                    double temp = 0.05 * (1.0 - (double)s / 300.0) + 0.002;
                    if (nv <= cur || exp((cur - nv) / temp) > (double)rng() / rng.max()) {
                        D = cand;
                        cur = nv;
                        if (cur < best_all) {
                            best_all = cur;
                            if (best_all < 0.499) {
                                cout << "!!! SA FOUND WLQK < 1/2 !!! mode=" << mode << " n=" << n
                                     << " val=" << best_all << "\n";
                                for (int i = 0; i < n; i++)
                                    for (int j = 0; j < n; j++)
                                        if ((D.out[i] >> j) & 1u) cout << "(" << i << "," << j << ") ";
                                cout << "\n" << flush;
                            }
                        }
                    }
                }
            }
            cout << (mode == 0 ? "3-acyclic" : "6-col") << " SA n=" << n
                 << " min_WLQK=" << fixed << setprecision(4) << best_all << "\n" << flush;
        }
    }
    return 0;
}
