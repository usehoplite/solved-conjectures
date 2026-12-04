#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, adj;
    Digraph(int n=0) : n(n), out(n,0), in(n,0), adj(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> res;
        uint32_t full = (1u << n) - 1u;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mask, uint32_t avail) {
            uint32_t dom1 = mask;
            for (int i = 0; i < n; i++) if (mask & (1u << i)) dom1 |= out[i];
            uint32_t dom2 = dom1;
            for (int i = 0; i < n; i++) if (dom1 & (1u << i)) dom2 |= out[i];
            if (dom2 == full) res.push_back(mask);
            for (int i = idx; i < n; i++) {
                if (avail & (1u << i))
                    dfs(i + 1, mask | (1u << i), avail & ~adj[i] & ~(1u << i));
            }
        };
        dfs(0, 0, full);
        return res;
    }
    vector<uint32_t> all_is() const {
        vector<uint32_t> res;
        uint32_t full = (1u << n) - 1u;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mask, uint32_t avail) {
            if (mask) res.push_back(mask);
            for (int i = idx; i < n; i++) {
                if (avail & (1u << i))
                    dfs(i + 1, mask | (1u << i), avail & ~adj[i] & ~(1u << i));
            }
        };
        dfs(0, 0, full);
        return res;
    }
};

// MWU / Perceptron approximation for max_{w in Delta(S)} min_{Q in F} w(Q)
// If we find w with min_{Q in F} w(Q) > 0.5, it's a genuine CE candidate!
double max_min_weight(const vector<uint32_t>& F, uint32_t S, int n, vector<double>& best_w) {
    vector<int> verts;
    for (int i = 0; i < n; i++) if (S & (1u << i)) verts.push_back(i);
    int k = verts.size();
    if (k == 0) return 0.0;
    if (F.empty()) return 1.0;
    vector<double> w(k, 1.0 / k);
    // Check if any Q has Q & S == 0
    for (uint32_t q : F) if ((q & S) == 0) return 0.0;

    // Projected subgradient / MWU on dual: maximize min_{q in F} sum_{i in q cap S} w_i
    double best_val = 0.0;
    best_w = w;
    for (int it = 0; it < 200; it++) {
        double min_v = 1e9;
        uint32_t argmin = 0;
        for (uint32_t q : F) {
            double s = 0.0;
            for (int j = 0; j < k; j++) if (q & (1u << verts[j])) s += w[j];
            if (s < min_v) { min_v = s; argmin = q; }
        }
        if (min_v > best_val) { best_val = min_v; best_w = w; }
        double eta = 0.5 / sqrt(it + 1.0);
        double sum = 0.0;
        for (int j = 0; j < k; j++) {
            if (argmin & (1u << verts[j])) w[j] *= exp(eta);
            sum += w[j];
        }
        for (int j = 0; j < k; j++) w[j] /= sum;
    }
    return best_val;
}

int main() {
    mt19937 rng(12345);

    // TEST 1: Prescribed-1-Cover IS-FSQK on source-free 4-colorable (2-KP) digraphs
    cout << "=== TEST 1: Prescribed-1-Cover IS-FSQK on sf 4-colorable digraphs ===\n";
    int tested = 0, ce_count = 0;
    double max_val_seen = 0.0;
    for (int n = 4; n <= 11; n++) {
        for (int trial = 0; trial < 800; trial++) {
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = rng() % 4;
            Digraph D(n);
            double p = (rng() % 3 == 0) ? 0.25 : ((rng() % 2 == 0) ? 0.45 : 0.7);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (col[i] != col[j] && (rng() % 1000) < p * 1000) D.add_arc(i, j);
            if (!D.is_source_free()) continue;
            tested++;
            auto qks = D.all_qks();
            auto iss = D.all_is();
            for (int u = 0; u < n; u++) {
                vector<uint32_t> Fu;
                for (uint32_t q : qks)
                    if ((q & (1u << u)) || (q & D.in[u])) Fu.push_back(q);
                for (uint32_t S : iss) {
                    // Quick filter: if any q in Fu avoids S, skip
                    bool has_zero = false;
                    for (uint32_t q : Fu) if ((q & S) == 0) { has_zero = true; break; }
                    if (has_zero) continue;
                    vector<double> bw;
                    double val = max_min_weight(Fu, S, n, bw);
                    if (val > max_val_seen) max_val_seen = val;
                    if (val > 0.501) {
                        ce_count++;
                        if (ce_count <= 3) {
                            cout << "CE FOUND! n=" << n << " u=" << u << " val=" << val
                                 << " |S|=" << __builtin_popcount(S) << " |Fu|=" << Fu.size() << "\n";
                            cout << "  S=";
                            for (int i = 0; i < n; i++) if (S & (1u << i)) cout << i << " ";
                            cout << "\n  Arcs:";
                            for (int i = 0; i < n; i++)
                                for (int j = 0; j < n; j++)
                                    if (D.out[i] & (1u << j)) cout << " " << i << "->" << j;
                            cout << "\n";
                        }
                        goto next_trial;
                    }
                }
            }
            next_trial:;
        }
    }
    cout << "Tested=" << tested << " CEs=" << ce_count << " max_val=" << max_val_seen << "\n";

    // TEST 2: Cut-vertex QK types on source-free digraphs H of order m
    // Check: does EVERY source-free digraph H of order m and vertex v have EITHER:
    //   (a) a QK of size <= m/2 of Type 1 (1-dominates v), OR
    //   (b) a QK of size <= m/2 of Type 0 (contains v) AND a QK of size <= m/2 of Type 2 (dist 2)?
    // Specifically, check if H can have ONLY Type 0 small QKs, or ONLY Type 2 small QKs with Q cap N^+(v) != empty!
    cout << "\n=== TEST 2: Cut-vertex QK type classification on sf digraphs ===\n";
    int total_pairs = 0, only_type0 = 0, only_type2_hit_out = 0, only_type2 = 0;
    for (int m = 3; m <= 11; m++) {
        for (int trial = 0; trial < 2500; trial++) {
            Digraph H(m);
            double p = 0.2 + 0.5 * (rng() % 100) / 100.0;
            for (int i = 0; i < m; i++)
                for (int j = 0; j < m; j++)
                    if (i != j && (rng() % 1000) < p * 1000) H.add_arc(i, j);
            if (!H.is_source_free()) continue;
            auto qks = H.all_qks();
            int lim = m / 2;
            for (int v = 0; v < m; v++) {
                if (H.out[v] == 0) continue; // only non-sinks (we already know A+, B+ != empty)
                total_pairs++;
                bool has0 = false, has1 = false, has2_clean = false, has2_hit = false;
                for (uint32_t q : qks) {
                    if (__builtin_popcount(q) > lim) continue;
                    if (q & (1u << v)) has0 = true;
                    else if (q & H.in[v]) has1 = true;
                    else {
                        if (q & H.out[v]) has2_hit = true;
                        else has2_clean = true;
                    }
                }
                if (has0 && !has1 && !has2_clean && !has2_hit) only_type0++;
                if (!has0 && !has1 && (has2_clean || has2_hit)) {
                    only_type2++;
                    if (!has2_clean && has2_hit) {
                        only_type2_hit_out++;
                        if (only_type2_hit_out <= 3) {
                            cout << "ONLY Type2-hit-out: m=" << m << " v=" << v << "\n";
                        }
                    }
                }
            }
        }
    }
    cout << "Pairs=" << total_pairs << " only_type0=" << only_type0
         << " only_type2=" << only_type2 << " only_type2_hit_out=" << only_type2_hit_out << "\n";
    return 0;
}
