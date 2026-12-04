#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t mask_all() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }
    uint32_t Nplus_closed(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    uint32_t Npp(uint32_t S) const { return Nplus_closed(Nplus_closed(S)); }
    uint32_t M(int u) const { return mask_all() & ~(out[u] | in[u] | (1u << u)); }
    uint32_t B(uint32_t S) const { return mask_all() & ~Npp(S); }
};

Digraph gen_alpha2(int n, mt19937& rng, bool allow_digons) {
    vector<uint32_t> non_adj(n, 0);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    double p_non = uniform_real_distribution<double>(0.2, 0.9)(rng);
    for (auto [u, v] : pairs) {
        if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p_non) {
            if ((non_adj[u] & non_adj[v]) == 0) {
                non_adj[u] |= (1u << v);
                non_adj[v] |= (1u << u);
            }
        }
    }
    Digraph D(n);
    double p_digon = allow_digons ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((non_adj[i] >> j) & 1u) continue;
            double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
            if (r < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
            else if (uniform_int_distribution<int>(0, 1)(rng)) D.add_arc(i, j);
            else D.add_arc(j, i);
        }
    }
    return D;
}

// For alpha(D) <= 2:
// Test: pick ANY non-QK IS I with w(N^+[I]) >= 1/2 (e.g. from all ISs with w >= 1/2).
// Check if there ALWAYS exists b in B(I) such that EITHER:
//   (1) w(N^+[b]) >= 1/2, OR
//   (2) exists x in M(b) with w(N^+[{b, x}]) >= 1/2!
// Wait: even stronger! Check if Phi_w(b) >= 1/2 for some b in B(I) (or for a king b of D[B(I)])!
int main() {
    mt19937 rng(31415);
    int tested = 0;
    int non_qk_good_is = 0;
    int fail_king_phi_ge_half = 0;
    int fail_any_b_phi_ge_half = 0;
    int fail_any_b_is_ge_half = 0;
    int fail_king_is_ge_half = 0;
    int fail_2qk_in_B = 0;
    int king_in_B_count = 0;

    for (int n = 5; n <= 12; n++) {
        int trials = (n <= 9) ? 1500 : 500;
        for (int t = 0; t < trials; t++) {
            bool dig = (t % 2 == 1);
            Digraph D = gen_alpha2(n, rng, dig);
            vector<uint32_t> iss;
            for (int u = 0; u < n; u++) {
                iss.push_back(1u << u);
                uint32_t Mu = D.M(u);
                for (int v = u + 1; v < n; v++)
                    if ((Mu >> v) & 1u) iss.push_back((1u << u) | (1u << v));
            }
            for (int wtr = 0; wtr < 5; wtr++) {
                tested++;
                vector<double> w(n);
                double sw = 0;
                for (int i = 0; i < n; i++) {
                    w[i] = pow(uniform_real_distribution<double>(0.0, 1.0)(rng), 3.0);
                    sw += w[i];
                }
                for (int i = 0; i < n; i++) w[i] /= sw;

                auto cov_w = [&](uint32_t S) {
                    uint32_t c = D.Nplus_closed(S);
                    double s = 0;
                    for (int i = 0; i < n; i++) if ((c >> i) & 1u) s += w[i];
                    return s;
                };
                auto Phi = [&](int u) {
                    double s = 0;
                    for (int v = 0; v < n; v++) {
                        if (v == u || D.has_arc(u, v)) s += w[v];
                        else if (!D.has_arc(v, u)) s += 0.5 * w[v];
                    }
                    return s;
                };

                for (uint32_t I : iss) {
                    if (cov_w(I) < 0.5 - 1e-9) continue;
                    uint32_t B = D.B(I);
                    if (B == 0) continue;
                    non_qk_good_is++;
                    // Find kings of D[B]
                    vector<int> kings;
                    for (int b = 0; b < n; b++) {
                        if (!((B >> b) & 1u)) continue;
                        uint32_t n1 = (D.out[b] & B) | (1u << b);
                        uint32_t n2 = n1;
                        uint32_t tmp = n1;
                        while (tmp) {
                            int x = __builtin_ctz(tmp); tmp &= tmp - 1;
                            n2 |= (D.out[x] & B);
                        }
                        if (n2 == B) kings.push_back(b);
                    }
                    bool any_b_phi = false, any_b_is = false;
                    for (int b = 0; b < n; b++) {
                        if (!((B >> b) & 1u)) continue;
                        if (Phi(b) >= 0.5 - 1e-9) any_b_phi = true;
                        if (cov_w(1u << b) >= 0.5 - 1e-9) any_b_is = true;
                        uint32_t Mb = D.M(b);
                        for (int x = 0; x < n; x++)
                            if (((Mb >> x) & 1u) && cov_w((1u << b) | (1u << x)) >= 0.5 - 1e-9)
                                any_b_is = true;
                    }
                    if (!any_b_phi) fail_any_b_phi_ge_half++;
                    if (!any_b_is) fail_any_b_is_ge_half++;

                    if (!kings.empty()) {
                        king_in_B_count++;
                        bool k_phi = false, k_is = false;
                        for (int b : kings) {
                            if (Phi(b) >= 0.5 - 1e-9) k_phi = true;
                            if (cov_w(1u << b) >= 0.5 - 1e-9) k_is = true;
                            uint32_t Mb = D.M(b);
                            for (int x = 0; x < n; x++)
                                if (((Mb >> x) & 1u) && cov_w((1u << b) | (1u << x)) >= 0.5 - 1e-9)
                                    k_is = true;
                        }
                        if (!k_phi) fail_king_phi_ge_half++;
                        if (!k_is) fail_king_is_ge_half++;
                    }
                }
            }
        }
    }
    cout << "=== Target 1 Blocker Descent Check ===\n";
    cout << "tested=" << tested << " non_qk_good_is=" << non_qk_good_is << "\n";
    cout << "fail_any_b_phi_ge_half=" << fail_any_b_phi_ge_half << "\n";
    cout << "fail_any_b_is_ge_half=" << fail_any_b_is_ge_half << "\n";
    cout << "king_in_B_count=" << king_in_B_count << "\n";
    cout << "fail_king_phi_ge_half=" << fail_king_phi_ge_half << "\n";
    cout << "fail_king_is_ge_half=" << fail_king_is_ge_half << "\n";
    return 0;
}
