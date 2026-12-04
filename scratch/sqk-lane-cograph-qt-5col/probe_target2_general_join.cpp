#include <bits/stdc++.h>
using namespace std;

// Test arbitrary D = D1 v E_m (source-free, no QK in V1):
// Does it ALWAYS have a disjoint QK pair in V2?
struct Digraph {
    int n, n1, n2;
    uint32_t out[20], in[20];
    Digraph(int n1=0, int n2=0) : n(n1+n2), n1(n1), n2(n2) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    uint32_t out_closed(uint32_t S) const {
        uint32_t res = S, m = S;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool has_v1_qk() const {
        uint32_t full = (1u << n) - 1u;
        uint32_t m1 = (1u << n1) - 1u;
        uint32_t reach2[20];
        for (int u = 0; u < n1; u++) reach2[u] = (1u << u) | out[u] | out_closed(out[u]);
        bool found = false;
        function<void(uint32_t, uint32_t)> dfs = [&](uint32_t cand, uint32_t n2m) {
            if (found) return;
            if (n2m == full) { found = true; return; }
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                dfs(c & ~(out[u] | in[u]), n2m | reach2[u]);
                if (found) return;
            }
        };
        dfs(m1, 0);
        return found;
    }
    vector<uint32_t> v2_qks() const {
        // V2 = E_{n2}, so every subset of V2 is independent!
        vector<uint32_t> res;
        uint32_t full = (1u << n) - 1u;
        for (uint32_t mask = 1; mask < (1u << n2); mask++) {
            uint32_t S = mask << n1;
            uint32_t n1m = out_closed(S);
            uint32_t n2m = out_closed(n1m);
            if (n2m == full) res.push_back(mask);
        }
        return res;
    }
};

int main() {
    mt19937 rng(777);
    int tested = 0, no_disj = 0;
    for (int trial = 0; trial < 200000; trial++) {
        int n1 = 3 + rng() % 5; // 3..7
        int n2 = 2 + rng() % 5; // 2..6
        Digraph D(n1, n2);
        // Arbitrary D1 (not even cograph!)
        double p1 = 0.2 + 0.7 * (rng() % 10) / 9.0;
        for (int i = 0; i < n1; i++) {
            for (int j = i + 1; j < n1; j++) {
                if (uniform_real_distribution<>(0,1)(rng) < p1) {
                    int r = rng() % 5;
                    if (r < 2) D.add_arc(i, j);
                    else if (r < 4) D.add_arc(j, i);
                    else { D.add_arc(i, j); D.add_arc(j, i); }
                }
            }
        }
        // Complete join V1 -- V2
        double p_v1_to_v2 = 0.15 + 0.35 * (rng() % 5) / 4.0;
        for (int i = 0; i < n1; i++) {
            for (int j = n1; j < n1 + n2; j++) {
                double r = uniform_real_distribution<>(0,1)(rng);
                if (r < p_v1_to_v2) D.add_arc(i, j);
                else if (r < 0.92) D.add_arc(j, i);
                else { D.add_arc(i, j); D.add_arc(j, i); }
            }
        }
        if (!D.is_sf()) continue;
        if (D.has_v1_qk()) continue;
        tested++;
        auto qks = D.v2_qks();
        bool disj = false;
        for (size_t i = 0; i < qks.size() && !disj; i++)
            for (size_t j = i + 1; j < qks.size(); j++)
                if ((qks[i] & qks[j]) == 0) { disj = true; break; }
        if (!disj) {
            no_disj++;
            if (no_disj <= 5) {
                cout << "NO DISJOINT PAIR in D1 v E_" << n2 << " (n1=" << n1 << ", #qks=" << qks.size() << "): ";
                for (auto q : qks) cout << bitset<6>(q).to_string().substr(6-n2) << " ";
                cout << "\n";
            }
        }
    }
    cout << "Tested " << tested << " general source-free D1 v E_m with NO V1-QK: " << no_disj << " had NO disjoint QK pair!\n";
    return 0;
}
