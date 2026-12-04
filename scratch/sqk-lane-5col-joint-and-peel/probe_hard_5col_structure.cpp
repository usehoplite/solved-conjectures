#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    u32 Np(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Np_closed(u32 S) const { return S | Np(S); }
    u32 Npp_closed(u32 S) const { return Np_closed(Np_closed(S)); }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

// Count how many of the 15 (I, {A1,A2}) choices are Case-2 after Theorem A absorption
int count_thmA_case2(const Digraph& D) {
    u32 C[5]{};
    for (int i = 0; i < D.n; ++i) C[D.col[i]] |= (1u << i);
    u32 all = (1u << D.n) - 1u;
    const int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    int cnt = 0;
    for (int c = 0; c < 5; ++c) {
        int o[4], idx = 0;
        for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
        u32 I = C[c];
        for (int p = 0; p < 3; ++p) {
            u32 A1 = C[o[pairs[p][0]]] | C[o[pairs[p][1]]];
            u32 A2 = C[o[pairs[p][2]]] | C[o[pairs[p][3]]];
            u32 I_rem = 0, x = I;
            while (x) {
                int r = __builtin_ctz(x); x &= x - 1;
                if ((D.in[r] & A1) && (D.out[r] & A1) && (D.in[r] & A2) && (D.out[r] & A2))
                    I_rem |= (1u << r);
            }
            u32 H = all & ~I_rem;
            bool has_src = false;
            u32 y = H;
            while (y) {
                int v = __builtin_ctz(y); y &= y - 1;
                if ((D.in[v] & H) == 0) { has_src = true; break; }
            }
            if (has_src) cnt++;
        }
    }
    return cnt;
}

void enum_qks(const Digraph& D, vector<u32>& qks) {
    qks.clear();
    u32 all = (1u << D.n) - 1u;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (D.Npp_closed(cur) == all) qks.push_back(cur);
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, all);
}

int main() {
    mt19937_64 rng(2026);
    cout << "=== SA search for Theorem-A-irreducible (15/15 Case-2) 5-col digraphs ===\n";
    for (int n : {10, 11, 12, 13, 14, 15}) {
        int best_c2 = -1;
        Digraph bestD;
        for (int r = 0; r < 60 && best_c2 < 15; ++r) {
            Digraph D;
            while (true) {
                D.clear(n);
                for (int i = 0; i < n; ++i) D.col[i] = i % 5;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (D.col[u] == D.col[v]) continue;
                        if (uniform_real_distribution<double>(0,1)(rng) < 0.4) {
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                        }
                    }
                if (D.source_free()) break;
            }
            int cur = count_thmA_case2(D);
            if (cur > best_c2) { best_c2 = cur; bestD = D; }
            for (int s = 0; s < 2000 && best_c2 < 15; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                Digraph N = D;
                int m = rng() % 3;
                if (m == 0) {
                    if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
                    else if (N.has_arc(v, u)) { N.del_arc(v, u); N.add_arc(u, v); }
                    else N.add_arc(u, v);
                } else if (m == 1) {
                    if (N.has_arc(u, v)) N.del_arc(u, v);
                    else if (!N.has_arc(v, u)) N.add_arc(u, v);
                } else {
                    N.del_arc(u, v); N.del_arc(v, u);
                }
                if (!N.source_free()) continue;
                int nv = count_thmA_case2(N);
                double T = max(0.05, 2.0 * (1.0 - (double)s / 2000.0));
                if (nv >= cur || uniform_real_distribution<double>(0,1)(rng) < exp((nv - cur) / T)) {
                    D = N; cur = nv;
                    if (cur > best_c2) { best_c2 = cur; bestD = D; }
                }
            }
        }
        cout << "n=" << n << " best ThmA-Case2 score=" << best_c2 << "/15";
        if (best_c2 == 15) {
            vector<u32> qks;
            enum_qks(bestD, qks);
            u32 all = (1u << n) - 1u;
            vector<u32> np(qks.size());
            for (size_t i = 0; i < qks.size(); ++i) np[i] = bestD.Np_closed(qks[i]);
            int cov = 0, cov_avoid_one_col = 0, cov_one_avoids_col = 0;
            u32 C[5]{};
            for (int i = 0; i < n; ++i) C[bestD.col[i]] |= (1u << i);
            for (size_t i = 0; i < qks.size(); ++i)
                for (size_t j = i + 1; j < qks.size(); ++j)
                    if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == all) {
                        cov++;
                        bool both_avoid = false, one_avoids = false;
                        for (int c = 0; c < 5; ++c) {
                            if (((qks[i] | qks[j]) & C[c]) == 0) both_avoid = true;
                            if ((qks[i] & C[c]) == 0 || (qks[j] & C[c]) == 0) one_avoids = true;
                        }
                        if (both_avoid) cov_avoid_one_col++;
                        if (one_avoids) cov_one_avoids_col++;
                    }
            cout << " |QKs|=" << qks.size() << " np_cov=" << cov
                 << " (both_avoid_C=" << cov_avoid_one_col << ", one_avoids_C=" << cov_one_avoids_col << ")";
        }
        cout << "\n";
    }
    return 0;
}
