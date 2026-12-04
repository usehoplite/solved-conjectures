#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n,0), in(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool is_sc() const {
        for (int s = 0; s < n; s++) {
            uint32_t vis = (1u << s), q = (1u << s);
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != ((1u << n) - 1)) return false;
        }
        return true;
    }
    bool is_dag_mask(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t srcs = 0;
            for (uint32_t m = rem; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if ((in[u] & rem) == 0) srcs |= (1u << u);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    vector<uint32_t> all_qks(int limit = 2000) const {
        uint32_t allm = (1u << n) - 1;
        vector<uint32_t> undir(n, 0), reach2(n, 0);
        for (int u = 0; u < n; u++) {
            undir[u] = out[u] | in[u];
            uint32_t r = (1u << u) | out[u];
            for (uint32_t o = out[u]; o; o &= o - 1) r |= out[__builtin_ctz(o)];
            reach2[u] = r;
        }
        vector<uint32_t> res;
        function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
            if ((int)res.size() >= limit) return;
            if (cov == allm) { res.push_back(cur); return; }
            uint32_t rem_cov = cov;
            for (int v = idx; v < n; v++)
                if (!((forb >> v) & 1)) rem_cov |= reach2[v];
            if (rem_cov != allm) return;
            for (int v = idx; v < n; v++) {
                if ((forb >> v) & 1) continue;
                dfs(v + 1, cur | (1u << v), forb | (1u << v) | undir[v], cov | reach2[v]);
            }
        };
        dfs(0, 0, 0, 0);
        return res;
    }
};

// Construct oriented SC 3-acyclic P7^{ori} (n=15) with 0 disjoint QKs!
// In P7^+ (n=14, digons i <-> i+7):
//   0..6 = P7, 7..13 = private twins with i <-> i+7.
// To orient it (0 digons) while keeping SC and 0 disjoint QKs:
//   0..6 = P7, i -> i+7 (for i=0..6), and add vertex 14:
//   (7..13) -> 14? Wait: earlier 14 -> (0..6) made {14} a QK!
//   Instead: 14 -> (0..6) is NOT used; use (7..13) -> 14 AND 14 -> 0 (only ONE vertex 0 of P7?!)!
//   Wait: if 14 -> 0 only, then {14} only 1-reaches 0 and 2-reaches {1,2,4,7}, NOT a QK!
//   And (7..13) -> 14 makes it SC!
//   Let's check if that has 0 disjoint QKs and is 3-acyclic!
Digraph build_P7_ori_exact() {
    Digraph D(15);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) {
        for (int d : qr) D.add_arc(i, (i + d) % 7);
        D.add_arc(i, i + 7);
        D.add_arc(i + 7, 14);
    }
    D.add_arc(14, 0);
    return D;
}

void analyze_graph(const string& name, const Digraph& D) {
    auto qks = D.all_qks(5000);
    int m = qks.size();
    int disj = 0, min_sz = D.n;
    vector<uint32_t> nplus(m, 0);
    for (int i = 0; i < m; i++) {
        min_sz = min(min_sz, __builtin_popcount(qks[i]));
        uint32_t np = qks[i];
        for (uint32_t x = qks[i]; x; x &= x - 1) np |= D.out[__builtin_ctz(x)];
        nplus[i] = np;
        for (int j = i + 1; j < m; j++)
            if ((qks[i] & qks[j]) == 0) disj++;
    }
    // Check 4-QK uniform StrongSim cover: sum 1[v in Q_i] <= 2 and sum 1[v in N^+[Q_i]] >= 2
    bool has_4qk = false;
    for (int i = 0; i < m && !has_4qk; i++)
      for (int j = i; j < m && !has_4qk; j++)
        for (int k = j; k < m && !has_4qk; k++) {
            // quick prune: no vertex in all 3
            if (qks[i] & qks[j] & qks[k]) continue;
            for (int l = k; l < m && !has_4qk; l++) {
                bool ok = true;
                for (int v = 0; v < D.n; v++) {
                    int inq = ((qks[i]>>v)&1) + ((qks[j]>>v)&1) + ((qks[k]>>v)&1) + ((qks[l]>>v)&1);
                    int cov = ((nplus[i]>>v)&1) + ((nplus[j]>>v)&1) + ((nplus[k]>>v)&1) + ((nplus[l]>>v)&1);
                    if (inq > 2 || cov < 2) { ok = false; break; }
                }
                if (ok) has_4qk = true;
            }
        }
    cout << name << " (n=" << D.n << "): SC=" << D.is_sc() << ", #QKs=" << m
         << ", disj_pairs=" << disj << ", min_QK_sz=" << min_sz
         << ", has_4QK_StrongSim=" << has_4qk << "\n";
}

int main() {
    // 1. P7^+ (n=14, digons)
    Digraph P7p(14);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) {
        for (int d : qr) P7p.add_arc(i, (i + d) % 7);
        P7p.add_arc(i, i + 7);
        P7p.add_arc(i + 7, i);
    }
    analyze_graph("P7^+", P7p);

    // 2. P7^{ori} (n=15, oriented)
    Digraph P7o = build_P7_ori_exact();
    analyze_graph("P7^ori", P7o);
    uint32_t A1 = (1u<<0)|(1u<<1)|(1u<<2)|(1u<<10)|(1u<<11)|(1u<<12)|(1u<<13);
    uint32_t A2 = (1u<<3)|(1u<<4)|(1u<<5)|(1u<<7)|(1u<<8)|(1u<<9);
    uint32_t A3 = (1u<<6)|(1u<<14);
    cout << "  P7^ori 3-acyclic check: A1=" << P7o.is_dag_mask(A1)
         << " A2=" << P7o.is_dag_mask(A2) << " A3=" << P7o.is_dag_mask(A3) << "\n";

    // 3. Test 20,000 random oriented SC 3-acyclic digraphs (n=7..12) for:
    //    (a) Full Integral SQK (min|Q| <= floor(n/2))
    //    (b) 2-Disjoint-QK N^+-Cover OR 4-QK StrongSim Cover
    mt19937 rng(2026);
    int total_tested = 0, sqk_fail = 0, cover2_pass = 0, cover4_pass = 0, cover4_fail = 0;
    for (int n = 7; n <= 12; n++) {
        int cnt = 0, c2 = 0, c4 = 0, c4f = 0;
        for (int trial = 0; trial < 25000 && cnt < 3500; trial++) {
            vector<int> part(n);
            for (int i = 0; i < n; i++) part[i] = i % 3;
            shuffle(part.begin(), part.end(), rng);
            double p = 0.25 + 0.55 * (rng() % 100) / 100.0;
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if ((rng() % 1000) / 1000.0 > p) continue;
                    if (part[i] == part[j]) D.add_arc(i, j);
                    else if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            if (!D.is_sc()) continue;
            cnt++; total_tested++;
            auto qks = D.all_qks(300);
            int min_sz = n;
            for (auto q : qks) min_sz = min(min_sz, __builtin_popcount(q));
            if (min_sz > n / 2) sqk_fail++;
            int m = qks.size();
            vector<uint32_t> nplus(m, 0);
            for (int i = 0; i < m; i++) {
                uint32_t np = qks[i];
                for (uint32_t x = qks[i]; x; x &= x - 1) np |= D.out[__builtin_ctz(x)];
                nplus[i] = np;
            }
            uint32_t allm = (1u << n) - 1;
            bool ok2 = false;
            for (int i = 0; i < m && !ok2; i++)
                for (int j = i + 1; j < m && !ok2; j++)
                    if ((qks[i] & qks[j]) == 0 && (nplus[i] | nplus[j]) == allm) ok2 = true;
            if (ok2) { c2++; cover2_pass++; c4++; cover4_pass++; continue; }
            // Try 4-QK StrongSim cover
            bool ok4 = false;
            int lim = min(m, 60);
            for (int i = 0; i < lim && !ok4; i++)
              for (int j = i; j < lim && !ok4; j++)
                for (int k = j; k < lim && !ok4; k++) {
                    if (qks[i] & qks[j] & qks[k]) continue;
                    for (int l = k; l < lim && !ok4; l++) {
                        bool ok = true;
                        for (int v = 0; v < n; v++) {
                            int inq = ((qks[i]>>v)&1) + ((qks[j]>>v)&1) + ((qks[k]>>v)&1) + ((qks[l]>>v)&1);
                            int cov = ((nplus[i]>>v)&1) + ((nplus[j]>>v)&1) + ((nplus[k]>>v)&1) + ((nplus[l]>>v)&1);
                            if (inq > 2 || cov < 2) { ok = false; break; }
                        }
                        if (ok) ok4 = true;
                    }
                }
            if (ok4) { c4++; cover4_pass++; }
            else { c4f++; cover4_fail++; }
        }
        cout << "n=" << n << ": tested=" << cnt << ", 2-cover=" << c2
             << ", 4-QK_StrongSim=" << c4 << ", 4-QK_fail=" << c4f << "\n";
    }
    cout << "TOTAL 3-acyclic SC tested=" << total_tested << ", sqk_fail=" << sqk_fail
         << ", 2-cover=" << cover2_pass << ", 4-QK_pass=" << cover4_pass
         << ", 4-QK_fail=" << cover4_fail << "\n";
    return 0;
}
