#include <bits/stdc++.h>
using namespace std;

// Fast bitset-based digraph utilities for n <= 32
struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32]; // adj = out | in (undirected neighbors)
    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; i++) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_alpha2() const {
        // Check no independent set of size 3
        for (int i = 0; i < n; i++) {
            uint32_t non_i = ((1u << n) - 1) & ~adj[i] & ~(1u << i);
            uint32_t m = non_i & ~((1u << (i + 1)) - 1);
            while (m) {
                int j = __builtin_ctz(m);
                m &= m - 1;
                uint32_t non_ij = non_i & ~adj[j] & ~((1u << (j + 1)) - 1);
                if (non_ij) return false;
            }
        }
        return true;
    }
    uint32_t Nplus_closed(int u) const { return out[u] | (1u << u); }
    uint32_t Npp_closed(int u) const {
        uint32_t r = out[u] | (1u << u);
        uint32_t o = out[u];
        while (o) {
            int v = __builtin_ctz(o);
            o &= o - 1;
            r |= out[v];
        }
        return r;
    }
    uint32_t M(int u) const {
        return ((1u << n) - 1) & ~adj[u] & ~(1u << u);
    }
    bool is_is(uint32_t S) const {
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (adj[u] & S) return false;
        }
        return true;
    }
    bool is_qk(uint32_t S) const {
        if (!S || !is_is(S)) return false;
        uint32_t cov = 0, m = S;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            cov |= Npp_closed(u);
        }
        return cov == ((1u << n) - 1);
    }
};

// Evaluate Canonical S_u, Flexible M(u)-completion, and true Plain WLQK for alpha<=2
struct EvalRes {
    double best_canonical_qk;
    double best_canonical_phi_qk; // only u with Phi(u) >= 0.5
    double best_flex_qk;
    double best_true_qk;
    double max_phi;
    int canonical_valid_count;
    int phi_ge_half_count;
    int phi_ge_half_canonical_valid;
};

EvalRes eval_alpha2(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t npp[32], npl[32], Mset[32];
    for (int u = 0; u < n; u++) {
        npp[u] = D.Npp_closed(u);
        npl[u] = D.Nplus_closed(u);
        Mset[u] = D.M(u);
    }
    auto weight = [&](uint32_t mask) {
        double s = 0;
        while (mask) {
            int u = __builtin_ctz(mask);
            mask &= mask - 1;
            s += w[u];
        }
        return s;
    };

    EvalRes r{0, 0, 0, 0, 0, 0, 0, 0};

    // All QKs of size 1 or 2 (for alpha<=2, ALL QKs have size 1 or 2!)
    for (int u = 0; u < n; u++) {
        if (npp[u] == all) {
            double c = weight(npl[u]);
            r.best_true_qk = max(r.best_true_qk, c);
            r.best_flex_qk = max(r.best_flex_qk, c);
        }
        uint32_t mu = Mset[u];
        double phi = weight(npl[u]) + 0.5 * weight(mu);
        r.max_phi = max(r.max_phi, phi);
        if (phi >= 0.5 - 1e-12) r.phi_ge_half_count++;

        if (mu == 0) {
            if (npp[u] == all) {
                double c = weight(npl[u]);
                r.canonical_valid_count++;
                r.best_canonical_qk = max(r.best_canonical_qk, c);
                if (phi >= 0.5 - 1e-12) {
                    r.phi_ge_half_canonical_valid++;
                    r.best_canonical_phi_qk = max(r.best_canonical_phi_qk, c);
                }
            }
        } else {
            // Canonical x_u = argmax_{x in M(u)} (w(N^+[x] cap M(u)), |N^+[x] cap M(u)|)
            int best_x = -1;
            double best_wx = -1;
            int best_cnt = -1;
            uint32_t m = mu;
            while (m) {
                int x = __builtin_ctz(m);
                m &= m - 1;
                uint32_t cov = npl[x] & mu;
                double wx = weight(cov);
                int cnt = __builtin_popcount(cov);
                if (wx > best_wx + 1e-12 || (fabs(wx - best_wx) <= 1e-12 && cnt > best_cnt)) {
                    best_wx = wx;
                    best_cnt = cnt;
                    best_x = x;
                }
                // Check flexible M(u)-completion
                if ((npp[u] | npp[x]) == all) {
                    double c = weight(npl[u] | npl[x]);
                    r.best_true_qk = max(r.best_true_qk, c);
                    r.best_flex_qk = max(r.best_flex_qk, c);
                }
            }
            if ((npp[u] | npp[best_x]) == all) {
                double c = weight(npl[u] | npl[best_x]);
                r.canonical_valid_count++;
                r.best_canonical_qk = max(r.best_canonical_qk, c);
                if (phi >= 0.5 - 1e-12) {
                    r.phi_ge_half_canonical_valid++;
                    r.best_canonical_phi_qk = max(r.best_canonical_phi_qk, c);
                }
            }
        }
    }
    return r;
}

int main() {
    mt19937_64 rng(42);
    // Test 1: Random + SA attack on Canonical S_u (both all u and Phi(u)>=1/2) on alpha<=2 digraphs
    // Try to minimize best_canonical_qk (and separately best_canonical_phi_qk)
    int fails_canon = 0, fails_canon_phi = 0, fails_true = 0;
    double global_min_canon = 1.0, global_min_canon_phi = 1.0, global_min_true = 1.0;

    for (int trial = 0; trial < 200; trial++) {
        int n = 5 + (trial % 10); // n = 5..14
        bool allow_digons = (trial % 2 == 1);
        // Generate random alpha<=2 digraph by starting from a tournament and deleting some edges while keeping alpha<=2
        Digraph D;
        D.init(n);
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                int r = rng() % (allow_digons ? 3 : 2);
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
                else { D.add_arc(i, j); D.add_arc(j, i); }
            }
        }
        // Randomly delete pairs to create non-edges while keeping alpha<=2
        for (int k = 0; k < n * 2; k++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            Digraph D2 = D;
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (D2.is_alpha2()) D = D2;
        }
        vector<double> w(n);
        double sw = 0;
        for (int i = 0; i < n; i++) { w[i] = (rng() % 100) + 1; sw += w[i]; }
        for (int i = 0; i < n; i++) w[i] /= sw;

        auto cur = eval_alpha2(D, w);
        double cur_obj = cur.best_canonical_phi_qk;

        // SA to minimize best_canonical_phi_qk (and best_canonical_qk)
        for (int step = 0; step < 3000; step++) {
            double temp = 0.05 * pow(0.001, (double)step / 3000.0);
            Digraph D2 = D;
            vector<double> w2 = w;
            int mv = rng() % 3;
            if (mv == 0) {
                // Perturb weight
                int u = rng() % n;
                double delta = ((double)(rng() % 2001) / 1000.0 - 1.0) * 0.15;
                w2[u] = max(0.0, w2[u] + delta);
                double s = 0; for (double x : w2) s += x;
                if (s < 1e-9) continue;
                for (double& x : w2) x /= s;
            } else {
                // Flip/change edge between u, v
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int state = rng() % (allow_digons ? 4 : 3);
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                if (state == 1) D2.add_arc(u, v);
                else if (state == 2) D2.add_arc(v, u);
                else if (state == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
                if (!D2.is_alpha2()) continue;
            }
            auto nxt = eval_alpha2(D2, w2);
            double nxt_obj = nxt.best_canonical_phi_qk;
            if (nxt_obj < cur_obj || ((double)rng() / rng.max()) < exp((cur_obj - nxt_obj) / temp)) {
                D = D2; w = w2; cur = nxt; cur_obj = nxt_obj;
            }
            if (cur.best_canonical_phi_qk < global_min_canon_phi) {
                global_min_canon_phi = cur.best_canonical_phi_qk;
                if (global_min_canon_phi < 0.5 - 1e-9) {
                    cout << "FOUND CANON_PHI FAIL! n=" << n << " digons=" << allow_digons
                         << " canon_phi=" << cur.best_canonical_phi_qk
                         << " canon_all=" << cur.best_canonical_qk
                         << " true=" << cur.best_true_qk
                         << " phi_cnt=" << cur.phi_ge_half_count
                         << " phi_valid=" << cur.phi_ge_half_canonical_valid << "\n";
                    // Print graph & weights
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " (w=" << fixed << setprecision(6) << w[i] << "):";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                    break;
                }
            }
            if (cur.best_canonical_qk < global_min_canon) global_min_canon = cur.best_canonical_qk;
            if (cur.best_true_qk < global_min_true) global_min_true = cur.best_true_qk;
        }
        if (cur.best_canonical_phi_qk < 0.5 - 1e-9) fails_canon_phi++;
        if (cur.best_canonical_qk < 0.5 - 1e-9) fails_canon++;
        if (cur.best_true_qk < 0.5 - 1e-9) fails_true++;
        if (fails_canon_phi >= 3) break;
    }
    cout << "Summary: fails_canon_phi=" << fails_canon_phi
         << " fails_canon=" << fails_canon
         << " fails_true=" << fails_true
         << " min_canon_phi=" << global_min_canon_phi
         << " min_canon=" << global_min_canon
         << " min_true=" << global_min_true << "\n";
    return 0;
}
