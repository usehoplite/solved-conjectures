#include <bits/stdc++.h>
using namespace std;

// Fast bitmask digraph for n <= 24
struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    uint32_t full;

    Digraph(int n_ = 0) : n(n_), full((n_ == 32 ? ~0u : ((1u << n_) - 1u))) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }

    inline void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }

    inline bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }

    // Enumerate all QKs up to cap
    void enum_qks(vector<uint32_t>& qks, int cap = 100000) const {
        qks.clear();
        // Backtracking over independent sets; prune if remaining vertices can't reach uncovered
        // Actually fast recursive IS + 2-dom check
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if ((int)qks.size() >= cap) return;
            if (idx == n) {
                // Check if cur is QK
                uint32_t n1 = cur;
                uint32_t m = cur;
                while (m) {
                    int v = __builtin_ctz(m);
                    n1 |= out[v];
                    m &= m - 1;
                }
                uint32_t n2 = n1;
                m = n1 & ~cur;
                while (m) {
                    int v = __builtin_ctz(m);
                    n2 |= out[v];
                    m &= m - 1;
                }
                if (n2 == full) qks.push_back(cur);
                return;
            }
            // Option 1: skip idx
            self(self, idx + 1, cur, forbid);
            // Option 2: include idx if not forbidden
            if (!((forbid >> idx) & 1u)) {
                self(self, idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
            }
        };
        dfs(dfs, 0, 0, 0);
    }

    // Check if there exist two disjoint QKs (exact)
    // Also returns min |Q1 & Q2| over all pairs of QKs, and number of forced vertices
    struct DisjResult {
        int num_qks;
        int min_overlap;
        uint32_t forced_mask; // intersection of all QKs
        bool capped;
    };

    DisjResult check_disjoint(int cap = 50000) const {
        vector<uint32_t> qks;
        enum_qks(qks, cap);
        DisjResult res;
        res.num_qks = (int)qks.size();
        res.capped = ((int)qks.size() >= cap);
        if (qks.empty()) {
            res.min_overlap = 99;
            res.forced_mask = 0;
            return res;
        }
        uint32_t forced = full;
        for (uint32_t q : qks) forced &= q;
        res.forced_mask = forced;
        int best = 99;
        // Quick check for disjoint pair
        int m = (int)qks.size();
        for (int i = 0; i < m && best > 0; i++) {
            uint32_t qi = qks[i];
            for (int j = i + 1; j < m; j++) {
                int ov = __builtin_popcount(qi & qks[j]);
                if (ov < best) {
                    best = ov;
                    if (best == 0) break;
                }
            }
        }
        res.min_overlap = best;
        return res;
    }
};

// Fast check if a given subset mask Q is a QK of D
inline bool is_qk(const Digraph& D, uint32_t Q) {
    uint32_t m = Q;
    while (m) {
        int v = __builtin_ctz(m);
        if (D.out[v] & Q) return false;
        m &= m - 1;
    }
    uint32_t n1 = Q;
    m = Q;
    while (m) {
        int v = __builtin_ctz(m);
        n1 |= D.out[v];
        m &= m - 1;
    }
    uint32_t n2 = n1;
    m = n1 & ~Q;
    while (m) {
        int v = __builtin_ctz(m);
        n2 |= D.out[v];
        m &= m - 1;
    }
    return n2 == D.full;
}

// Check if D has a QK disjoint from a given mask B (backtracking!)
bool has_qk_disjoint_from(const Digraph& D, uint32_t B, uint32_t& out_Q) {
    uint32_t avail = D.full & ~B;
    bool found = false;
    auto dfs = [&](auto&& self, uint32_t rem, uint32_t cur, uint32_t n1) -> void {
        if (found) return;
        // Prune: even if we added all of rem to cur, could we reach full?
        uint32_t max_n1 = n1 | rem;
        uint32_t m = rem;
        while (m) {
            int v = __builtin_ctz(m);
            max_n1 |= D.out[v];
            m &= m - 1;
        }
        uint32_t max_n2 = max_n1;
        m = max_n1;
        while (m) {
            int v = __builtin_ctz(m);
            max_n2 |= D.out[v];
            m &= m - 1;
        }
        if (max_n2 != D.full) return;

        if (rem == 0) {
            uint32_t n2 = n1;
            uint32_t mm = n1;
            while (mm) {
                int v = __builtin_ctz(mm);
                n2 |= D.out[v];
                mm &= mm - 1;
            }
            if (n2 == D.full) {
                out_Q = cur;
                found = true;
            }
            return;
        }
        int v = __builtin_ctz(rem);
        uint32_t next_rem = rem & ~(1u << v);
        // Try including v first (greedy)
        uint32_t new_rem = next_rem & ~(D.out[v] | D.in[v]);
        self(self, new_rem, cur | (1u << v), n1 | (1u << v) | D.out[v]);
        if (found) return;
        self(self, next_rem, cur, n1);
    };
    dfs(dfs, avail, 0, 0);
    return found;
}

// Score for SA: try to minimize number of disjoint QK pairs (or maximize min overlap)
// Faster objective: count how many vertices v have NO QK avoiding v (forced vertices),
// plus if min_overlap == 0, minimize # of disjoint pairs / # of QKs!
int main() {
    mt19937 rng(42);

    auto run_sa = [&](int k_colors, int n, bool allow_digons, int trials, int steps) {
        int found_ce = 0;
        int min_disj_pairs_seen = 1e9;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.col[i] = i % k_colors;
            // Random initial k-colorable sf digraph
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (D.col[u] == D.col[v]) continue;
                    int r = rng() % (allow_digons ? 4 : 3);
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                    else if (allow_digons && r == 2) { D.add_arc(u, v); D.add_arc(v, u); }
                }
            }
            // Fix sources
            for (int v = 0; v < n; v++) {
                if (D.in[v] == 0) {
                    int u = rng() % n;
                    while (D.col[u] == D.col[v]) u = rng() % n;
                    D.add_arc(u, v);
                }
            }

            auto eval = [&](const Digraph& G) -> double {
                if (!G.source_free()) return 1e9;
                vector<uint32_t> qks;
                G.enum_qks(qks, 5000);
                if (qks.empty()) return 1e9;
                int m = (int)qks.size();
                int disj = 0;
                int min_ov = 99;
                for (int i = 0; i < m; i++) {
                    for (int j = i + 1; j < m; j++) {
                        int ov = __builtin_popcount(qks[i] & qks[j]);
                        if (ov < min_ov) min_ov = ov;
                        if (ov == 0) disj++;
                    }
                }
                if (min_ov > 0) return -1000.0 * min_ov;
                // Minimize disj pairs, tie-break by total QKs
                return (double)disj + 0.01 * m;
            };

            double cur_score = eval(D);
            for (int s = 0; s < steps; s++) {
                if (cur_score < 0) {
                    found_ce++;
                    cout << "!!! COUNTEREXAMPLE FOUND !!! k=" << k_colors << " n=" << n
                         << " digons=" << allow_digons << " score=" << cur_score << "\n";
                    cout << "Colors:";
                    for (int i = 0; i < n; i++) cout << " " << D.col[i];
                    cout << "\nArcs:";
                    for (int u = 0; u < n; u++)
                        for (int v = 0; v < n; v++)
                            if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                    cout << "\n" << flush;
                    return true;
                }
                Digraph cand = D;
                // Mutate 1 or 2 pairs
                int muts = (rng() % 3 == 0) ? 2 : 1;
                for (int mm = 0; mm < muts; mm++) {
                    int u = rng() % n, v = rng() % n;
                    while (cand.col[u] == cand.col[v]) { u = rng() % n; v = rng() % n; }
                    // Toggle arc u->v or flip
                    int mode = rng() % 3;
                    if (mode == 0) {
                        if ((cand.out[u] >> v) & 1u) {
                            cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                        } else {
                            cand.add_arc(u, v);
                            if (!allow_digons) { cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v); }
                        }
                    } else if (mode == 1) {
                        // Set u->v only
                        cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                        cand.add_arc(u, v);
                    } else {
                        // Remove both
                        cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                        cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                    }
                }
                double ns = eval(cand);
                if (ns < 1e8) {
                    double temp = 2.0 * (1.0 - (double)s / steps) + 0.05;
                    if (ns <= cur_score || exp((cur_score - ns) / temp) > (double)rng() / rng.max()) {
                        D = cand;
                        cur_score = ns;
                    }
                }
            }
            if ((int)cur_score < min_disj_pairs_seen) min_disj_pairs_seen = (int)cur_score;
        }
        cout << "k=" << k_colors << " n=" << n << " digons=" << allow_digons
             << " trials=" << trials << " ce=" << found_ce
             << " min_disj_pairs=" << min_disj_pairs_seen << "\n" << flush;
        return false;
    };

    cout << "=== Testing 4-colorable & 5-colorable Two Disjoint QKs ===\n";
    for (int n : {6, 8, 10, 12, 14}) {
        run_sa(4, n, false, 30, 800);
        run_sa(4, n, true, 20, 800);
    }
    for (int n : {7, 9, 10, 11, 12, 14, 16}) {
        if (run_sa(5, n, false, 50, 1200)) break;
        if (run_sa(5, n, true, 40, 1200)) break;
    }
    return 0;
}
