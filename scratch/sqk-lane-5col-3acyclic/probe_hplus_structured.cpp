#include <bits/stdc++.h>
using namespace std;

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
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
    void enum_qks(vector<uint32_t>& qks, int cap = 30000) const {
        qks.clear();
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if ((int)qks.size() >= cap) return;
            if (idx == n) {
                uint32_t n1 = closed_out(cur);
                uint32_t n2 = closed_out(n1);
                if (n2 == full) qks.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1u))
                self(self, idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
        };
        dfs(dfs, 0, 0, 0);
    }
};

// Check H^+ Two Disjoint QKs: exists Q1, Q2 in Q(H) with Q1 & Q2 == 0 and N^+[Q1] | N^+[Q2] == full
pair<int, int> check_hplus(const Digraph& H, int cap = 15000) {
    vector<uint32_t> qks;
    H.enum_qks(qks, cap);
    if (qks.empty() || (int)qks.size() >= cap) return {999999, 0};
    int m = (int)qks.size();
    vector<uint32_t> cov(m);
    for (int i = 0; i < m; i++) cov[i] = H.closed_out(qks[i]);
    int good = 0, min_uncov = 99;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if ((qks[i] & qks[j]) == 0) {
                uint32_t uncov = H.full & ~(cov[i] | cov[j]);
                int cnt = __builtin_popcount(uncov);
                if (cnt < min_uncov) min_uncov = cnt;
                if (cnt == 0) good++;
            }
        }
    }
    return {good, min_uncov};
}

int main() {
    mt19937 rng(424242);

    // 1. Sanity check: Paley tournament P_7 (n=7, chi=7)
    {
        Digraph P7(7);
        for (int i = 0; i < 7; i++) {
            P7.col[i] = i;
            for (int d : {1, 2, 4}) P7.add_arc(i, (i + d) % 7);
        }
        auto [good, min_u] = check_hplus(P7);
        cout << "Sanity check P_7^+ (chi=7, n=14): good_pairs=" << good << " min_uncov=" << min_u << "\n";
    }

    // 2. Test 50 random orientations of KG(7, 2) (n=21, chi=5) for H and H^+!
    {
        vector<pair<int,int>> pairs;
        for (int i = 0; i < 7; i++)
            for (int j = i + 1; j < 7; j++)
                pairs.push_back({i, j});
        int kg_h_fail = 0, kg_hplus_fail = 0;
        int min_good_hplus = 1e9;
        for (int t = 0; t < 40; t++) {
            Digraph KG(21);
            for (int u = 0; u < 21; u++) {
                // 5-coloring of KG(7,2): min(i,j) if <=3 else 4
                int c = min(pairs[u].first, pairs[u].second);
                KG.col[u] = (c <= 3 ? c : 4);
            }
            for (int u = 0; u < 21; u++) {
                for (int v = u + 1; v < 21; v++) {
                    auto [a, b] = pairs[u];
                    auto [c, d] = pairs[v];
                    if (a != c && a != d && b != c && b != d) {
                        if (rng() % 2) KG.add_arc(u, v);
                        else KG.add_arc(v, u);
                    }
                }
            }
            if (!KG.source_free()) continue;
            // Sample QKs (KG(7,2) has few QKs? Let's check!)
            vector<uint32_t> qks;
            KG.enum_qks(qks, 5000);
            int m = (int)qks.size();
            vector<uint32_t> cov(m);
            for (int i = 0; i < m; i++) cov[i] = KG.closed_out(qks[i]);
            bool has_disj = false;
            int good_hp = 0;
            for (int i = 0; i < m; i++) {
                for (int j = i + 1; j < m; j++) {
                    if ((qks[i] & qks[j]) == 0) {
                        has_disj = true;
                        if ((cov[i] | cov[j]) == KG.full) good_hp++;
                    }
                }
            }
            if (!has_disj) kg_h_fail++;
            if (good_hp == 0) kg_hplus_fail++;
            if (good_hp < min_good_hplus) min_good_hplus = good_hp;
        }
        cout << "KG(7,2) (n=21, chi=5, 40 random orientations): H_disj_fail=" << kg_h_fail
             << " H^+_disj_fail=" << kg_hplus_fail << " min_good_hplus=" << min_good_hplus << "\n" << flush;
    }

    // 3. Can a 5-colorable (or 6-colorable) H have H^+ fail?
    // Wait: why did P_7 work? Because P_7 is a tournament where EVERY pair of vertices has a common in-neighbor!
    // What if we take a 6-colorable or 5-colorable graph where EVERY pair of QKs misses a vertex in N^+[Q1] U N^+[Q2]?
    // Let's run SA on H^+ with chi<=5,6 for n=13, 14, 15 AND also with DIGONS allowed!
    for (int digons : {0, 1}) {
        for (int k : {5, 6}) {
            for (int n : {9, 11, 13, 14}) {
                bool found = false;
                int min_good = 1e9;
                for (int trial = 0; trial < 30 && !found; trial++) {
                    Digraph H(n);
                    for (int i = 0; i < n; i++) H.col[i] = (i < k ? i : rng() % k);
                    for (int u = 0; u < n; u++)
                        for (int v = u + 1; v < n; v++) {
                            if (H.col[u] == H.col[v]) continue;
                            int r = rng() % (digons ? 4 : 3);
                            if (r == 0) H.add_arc(u, v);
                            else if (r == 1) H.add_arc(v, u);
                            else if (digons && r == 2) { H.add_arc(u, v); H.add_arc(v, u); }
                        }
                    for (int v = 0; v < n; v++) if (H.in[v] == 0) {
                        int u = rng() % n; while (H.col[u] == H.col[v]) u = rng() % n;
                        H.add_arc(u, v);
                    }
                    auto eval = [&](const Digraph& G) -> double {
                        if (!G.source_free()) return 1e9;
                        auto [good, min_u] = check_hplus(G, 6000);
                        if (good == 999999) return 1e8;
                        if (good == 0) return -1000.0 * max(1, min_u);
                        return (double)good;
                    };
                    double cur = eval(H);
                    for (int s = 0; s < 800; s++) {
                        if (cur < 0) {
                            found = true;
                            cout << "!!! H^+ CE !!! k=" << k << " digons=" << digons
                                 << " |V(H)|=" << n << " |V(H^+)|=" << 2*n << "\n";
                            cout << "Cols:";
                            for (int i = 0; i < n; i++) cout << " " << H.col[i];
                            cout << "\nArcs:";
                            for (int u = 0; u < n; u++)
                                for (int v = 0; v < n; v++)
                                    if ((H.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                            cout << "\n" << flush;
                            break;
                        }
                        Digraph cand = H;
                        int u = rng() % n, v = rng() % n;
                        if (u == v || cand.col[u] == cand.col[v]) continue;
                        cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                        cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                        int op = rng() % (digons ? 4 : 3);
                        if (op == 0) cand.add_arc(u, v);
                        else if (op == 1) cand.add_arc(v, u);
                        else if (digons && op == 2) { cand.add_arc(u, v); cand.add_arc(v, u); }
                        double ns = eval(cand);
                        if (ns < 1e7) {
                            double temp = 1.5 * (1.0 - (double)s / 800.0) + 0.04;
                            if (ns <= cur || exp((cur - ns) / temp) > (double)rng() / rng.max()) {
                                H = cand; cur = ns;
                            }
                        }
                    }
                    if (cur >= 0 && (int)cur < min_good) min_good = (int)cur;
                }
                if (!found) cout << "H^+ k=" << k << " digons=" << digons << " n=" << n
                                 << " no CE (min_good=" << min_good << ")\n" << flush;
                else break;
            }
        }
    }
    return 0;
}
