#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_is(uint64_t mask) const {
        uint64_t m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    uint64_t nplus_closed(uint64_t mask) const {
        uint64_t res = mask, m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    uint64_t out_of_set(uint64_t S) const {
        uint64_t res = 0, m = S;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_qk(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (1ULL << n) - 1;
        return nplus_closed(nplus_closed(mask)) == full;
    }
    uint64_t find_ok_subset(uint64_t S) const {
        vector<int> vs;
        for (int i = 0; i < n; i++) if (S & (1ULL << i)) vs.push_back(i);
        int m = (int)vs.size();
        uint64_t ans = ~0ULL;
        function<bool(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t ban) {
            if (idx == m) {
                if ((nplus_closed(cur) & S) == S) { ans = cur; return true; }
                return false;
            }
            int v = vs[idx];
            if (!(ban & (1ULL << v))) {
                if (dfs(idx + 1, cur | (1ULL << v), ban | out[v] | in[v] | (1ULL << v))) return true;
            }
            return dfs(idx + 1, cur, ban);
        };
        dfs(0, 0, 0);
        return ans;
    }
    // Chvatal-Lovasz constructive QK of D[S]
    uint64_t find_qk_subset(uint64_t S) const {
        if (S == 0) return 0;
        int v = __builtin_ctzll(S);
        uint64_t rem = S & ~(out[v] | (1ULL << v));
        uint64_t q = find_qk_subset(rem);
        if ((out_of_set(q) & (1ULL << v)) == 0) q |= (1ULL << v);
        return q;
    }
};

// Constructive 2-OKP + IS Disjoint Pair-Covering Theorem!
// Returns {true, {Q1, Q2}} if D[W'] has an out-kernel, and ASSERTS Q1, Q2 are valid Disjoint PC!
pair<bool, pair<uint64_t, uint64_t>> try_2okp_is_theorem(const Digraph& D, uint64_t A1, uint64_t A2, uint64_t R) {
    uint64_t nplusA1 = D.out_of_set(A1);
    uint64_t tA1 = A1 | (A2 & ~nplusA1);
    uint64_t tA2 = A2 & nplusA1;
    uint64_t nplus_tA1 = D.out_of_set(tA1);
    uint64_t R0 = R & ~nplus_tA1;
    uint64_t R1 = R & nplus_tA1;
    uint64_t tA1p = tA1 | R0; // OKP!
    uint64_t W = tA2 | R1;    // W <= N^+(tA1p)!
    uint64_t U = tA1p & ~D.out_of_set(W);
    uint64_t KU = D.find_ok_subset(U);
    if (KU == ~0ULL) { cerr << "BUG: U not OKP!\n"; exit(1); }
    uint64_t B1 = tA1p & ~KU;
    uint64_t Wp = W & ~D.out_of_set(KU);
    uint64_t KWp = D.find_ok_subset(Wp);
    if (KWp == ~0ULL) return {false, {0, 0}};
    uint64_t Q1 = KU | KWp;
    uint64_t Y = W & ~D.out_of_set(B1);
    uint64_t QY = D.find_qk_subset(Y);
    uint64_t B1p = B1 & ~D.out_of_set(QY);
    uint64_t KB1p = D.find_ok_subset(B1p);
    if (KB1p == ~0ULL) { cerr << "BUG: B1p not OKP!\n"; exit(1); }
    uint64_t Q2 = QY | KB1p;
    // Verify Disjoint Pair-Covering!
    uint64_t full = (1ULL << D.n) - 1;
    if (!D.is_qk(Q1) || !D.is_qk(Q2) || (Q1 & Q2) != 0 || ((D.nplus_closed(Q1) | D.nplus_closed(Q2)) != full)) {
        cerr << "BUG: Constructed (Q1, Q2) failed Disjoint PC!\n";
        exit(1);
    }
    return {true, {Q1, Q2}};
}

int main() {
    mt19937 rng(20261204);

    cout << "=== 1. Benchmark 30-way 2-OKP + IS Theorem on 5-Colorable Digraphs (oriented & digons) ===\n";
    // Build all 30 ordered splits (C_i U C_j, C_k U C_l, C_m)
    vector<array<int, 5>> splits30;
    for (int m = 0; m < 5; m++) {
        vector<int> rem;
        for (int i = 0; i < 5; i++) if (i != m) rem.push_back(i);
        int ps[6][4] = {{0,1,2,3},{2,3,0,1},{0,2,1,3},{1,3,0,2},{0,3,1,2},{1,2,0,3}};
        for (int s = 0; s < 6; s++) {
            splits30.push_back({rem[ps[s][0]], rem[ps[s][1]], rem[ps[s][2]], rem[ps[s][3]], m});
        }
    }

    for (int digons : {0, 1}) {
        cout << (digons ? "--- DIGONS ---\n" : "--- ORIENTED ---\n");
        for (auto [n, p] : vector<pair<int,int>>{{10, 65}, {10, 80}, {12, 65}, {12, 80}, {15, 65}, {15, 80}}) {
            int sf = 0, closed = 0, lane71_irred = 0, lane71_irred_closed = 0;
            int trials = (n == 15) ? 500 : 1000;
            for (int t = 0; t < trials; t++) {
                Digraph D(n);
                vector<int> col(n);
                uint64_t C[5] = {};
                for (int i = 0; i < n; i++) { col[i] = i % 5; C[col[i]] |= (1ULL << i); }
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (col[i] == col[j]) continue;
                        if (digons) {
                            if ((int)(rng() % 100) < p/2) D.add_arc(i, j);
                            if ((int)(rng() % 100) < p/2) D.add_arc(j, i);
                        } else {
                            if ((int)(rng() % 100) < p) {
                                if (rng() & 1) D.add_arc(i, j);
                                else D.add_arc(j, i);
                            }
                        }
                    }
                }
                if (!D.source_free()) continue;
                sf++;
                // Check Lane 71 15-split-irreducibility (simplified: check if all 15 splits have some x in C_m with in & out in both pairs and adj to all 4)
                bool l71_ok = false;
                for (int s = 0; s < 30; s += 2) {
                    auto sp = splits30[s];
                    uint64_t A1 = C[sp[0]] | C[sp[1]], A2 = C[sp[2]] | C[sp[3]], R = C[sp[4]];
                    bool all_shift = true;
                    uint64_t m = R;
                    while (m) {
                        int x = __builtin_ctzll(m); m &= m - 1;
                        uint64_t nb = D.out[x] | D.in[x];
                        bool s1 = ((nb & C[sp[0]]) == 0) || ((nb & C[sp[1]]) == 0) || ((D.in[x] & A1) == 0) || ((D.out[x] & A1) == 0);
                        bool s2 = ((nb & C[sp[2]]) == 0) || ((nb & C[sp[3]]) == 0) || ((D.in[x] & A2) == 0) || ((D.out[x] & A2) == 0);
                        if (!s1 && !s2) { all_shift = false; break; }
                    }
                    if (all_shift) { l71_ok = true; break; }
                }
                if (!l71_ok) lane71_irred++;

                bool ok = false;
                for (auto& sp : splits30) {
                    auto [yes, pr] = try_2okp_is_theorem(D, C[sp[0]] | C[sp[1]], C[sp[2]] | C[sp[3]], C[sp[4]]);
                    if (yes) { ok = true; break; }
                }
                if (ok) {
                    closed++;
                    if (!l71_ok) lane71_irred_closed++;
                }
            }
            cout << "n=" << n << " p=" << p << "%: closed=" << closed << "/" << sf
                 << " (" << fixed << setprecision(1) << (100.0 * closed / max(1, sf)) << "%)"
                 << " | on Lane71-irred: " << lane71_irred_closed << "/" << lane71_irred << "\n";
        }
    }

    cout << "\n=== 2. Benchmark 2-way 2-OKP + IS Theorem on Bipartite + Acyclic + IS (oriented & digons) ===\n";
    for (int digons : {0, 1}) {
        int sf = 0, closed = 0;
        for (int n : {9, 12, 15}) {
            int b = n / 3, a = n / 3, r = n - b - a;
            uint64_t B = (1ULL << b) - 1;
            uint64_t A = ((1ULL << a) - 1) << b;
            uint64_t R = ((1ULL << r) - 1) << (b + a);
            for (int t = 0; t < 500; t++) {
                Digraph D(n);
                int p = 65;
                // B bipartite: b/2 vs b - b/2
                int b1 = b / 2;
                for (int i = 0; i < b1; i++) for (int j = b1; j < b; j++) {
                    if (digons) { if ((int)(rng()%100)<35) D.add_arc(i,j); if ((int)(rng()%100)<35) D.add_arc(j,i); }
                    else if ((int)(rng()%100)<p) { if (rng()&1) D.add_arc(i,j); else D.add_arc(j,i); }
                }
                // A acyclic
                for (int i = b; i < b + a; i++) for (int j = i + 1; j < b + a; j++)
                    if ((int)(rng()%100)<p) D.add_arc(i, j);
                // Between B, A, R (R independent)
                for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                    int gi = (i < b) ? 0 : (i < b + a ? 1 : 2);
                    int gj = (j < b) ? 0 : (j < b + a ? 1 : 2);
                    if (gi == gj) continue;
                    if (digons) { if ((int)(rng()%100)<35) D.add_arc(i,j); if ((int)(rng()%100)<35) D.add_arc(j,i); }
                    else if ((int)(rng()%100)<p) { if (rng()&1) D.add_arc(i,j); else D.add_arc(j,i); }
                }
                if (!D.source_free()) continue;
                sf++;
                if (try_2okp_is_theorem(D, B, A, R).first || try_2okp_is_theorem(D, A, B, R).first) closed++;
            }
        }
        cout << (digons ? "Digons" : "Oriented") << " Bip+Acyc+IS: closed=" << closed << "/" << sf
             << " (" << fixed << setprecision(1) << (100.0 * closed / max(1, sf)) << "%)\n";
    }
    return 0;
}
