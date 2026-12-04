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
    vector<uint32_t> all_is() const {
        vector<uint32_t> iss;
        uint32_t all = mask_all();
        auto dfs = [&](auto&& self, uint32_t cur, uint32_t allowed) -> void {
            if (!allowed) {
                if (cur) iss.push_back(cur);
                return;
            }
            int u = __builtin_ctz(allowed);
            uint32_t rest = allowed & ~(1u << u);
            self(self, cur, rest);
            self(self, cur | (1u << u), rest & ~(out[u] | in[u]));
        };
        dfs(dfs, 0, all);
        return iss;
    }
};

pair<Digraph, int> gen_cograph_join(int n, mt19937& rng, bool allow_digons) {
    vector<vector<bool>> adj(n, vector<bool>(n, false));
    auto build = [&](auto&& self, int l, int r) -> void {
        int len = r - l;
        if (len <= 1) return;
        int mid = l + uniform_int_distribution<int>(1, len - 1)(rng);
        int op = uniform_int_distribution<int>(0, 1)(rng);
        self(self, l, mid);
        self(self, mid, r);
        if (op == 1) {
            for (int i = l; i < mid; i++)
                for (int j = mid; j < r; j++)
                    adj[i][j] = adj[j][i] = true;
        }
    };
    int n1 = uniform_int_distribution<int>(1, n - 1)(rng);
    build(build, 0, n1);
    build(build, n1, n);
    for (int i = 0; i < n1; i++)
        for (int j = n1; j < n; j++)
            adj[i][j] = adj[j][i] = true;
    Digraph H(n);
    double p_digon = allow_digons ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (!adj[i][j]) continue;
            double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
            if (r < p_digon) { H.add_arc(i, j); H.add_arc(j, i); }
            else if (uniform_int_distribution<int>(0, 1)(rng)) H.add_arc(i, j);
            else H.add_arc(j, i);
        }
    }
    return {H, n1};
}

// Check: in a cograph join H = D1 bowtie D2, for ANY weight w:
// Let I* = argmax_{I IS of H} w(N^+[I]).
// If I* is NOT a QK of H, let B = V \ N^{++}(I*).
// Question 1: Is EVERY QK of H[B] a QK of H? (No, because B can intersect I*'s own part!)
// Question 2: Suppose I* is a MAXIMAL w(N^+[I]) IS. Does there ALWAYS exist a QK Q of H with N^+[I*] <= N^+[Q]?
// Question 3: Does there ALWAYS exist a QK Q of H inside H[B] or using I* that has w(N^+[Q]) >= w(N^+[I*])?
int main() {
    mt19937 rng(2026);
    int tested = 0;
    int istar_not_qk = 0;
    int no_qk_dominates_cov_of_istar = 0;
    int no_qk_in_B_or_superset = 0;
    int B_in_other_part_only = 0;
    int B_in_same_part_too = 0;

    for (int n = 4; n <= 10; n++) {
        int trials = (n <= 8) ? 1000 : 400;
        for (int t = 0; t < trials; t++) {
            bool dig = (t % 2 == 1);
            auto [H, n1] = gen_cograph_join(n, rng, dig);
            uint32_t mask1 = (1u << n1) - 1u;
            uint32_t mask2 = H.mask_all() & ~mask1;
            auto iss = H.all_is();
            vector<uint32_t> qks;
            uint32_t all = H.mask_all();
            for (uint32_t I : iss) if (H.Npp(I) == all) qks.push_back(I);

            // Random weights w (and skewed weights)
            for (int wtr = 0; wtr < 5; wtr++) {
                tested++;
                vector<double> w(n);
                double sw = 0;
                for (int i = 0; i < n; i++) {
                    w[i] = (wtr == 0) ? 1.0 : pow(uniform_real_distribution<double>(0.0, 1.0)(rng), 2.0);
                    sw += w[i];
                }
                for (int i = 0; i < n; i++) w[i] /= sw;

                uint32_t best_I = 0; double best_val = -1;
                for (uint32_t I : iss) {
                    uint32_t cov = H.Nplus_closed(I);
                    double val = 0;
                    for (int i = 0; i < n; i++) if ((cov >> i) & 1u) val += w[i];
                    if (val > best_val) { best_val = val; best_I = I; }
                }
                if (H.Npp(best_I) == all) continue;
                istar_not_qk++;
                uint32_t B = all & ~H.Npp(best_I);
                uint32_t part = (best_I & mask1) ? mask1 : mask2;
                if ((B & part) == 0) B_in_other_part_only++;
                else B_in_same_part_too++;

                uint32_t best_cov = H.Nplus_closed(best_I);
                bool found_dom = false;
                for (uint32_t Q : qks) {
                    if ((best_cov & ~H.Nplus_closed(Q)) == 0) { found_dom = true; break; }
                }
                if (!found_dom) no_qk_dominates_cov_of_istar++;
            }
        }
    }
    cout << "=== Target 2 IS-to-QK Diagnostics (Cograph Joins) ===\n";
    cout << "tested=" << tested << " istar_not_qk=" << istar_not_qk << "\n";
    cout << "  B_in_other_part_only=" << B_in_other_part_only << " B_in_same_part_too=" << B_in_same_part_too << "\n";
    cout << "  no_qk_dominates_cov_of_istar=" << no_qk_dominates_cov_of_istar << "\n";
    return 0;
}
