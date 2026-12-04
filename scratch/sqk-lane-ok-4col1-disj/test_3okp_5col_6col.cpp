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
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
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
    uint64_t find_qk_subset(uint64_t S) const {
        if (S == 0) return 0;
        int v = __builtin_ctzll(S);
        uint64_t rem = S & ~(out[v] | (1ULL << v));
        uint64_t q = find_qk_subset(rem);
        if ((out_of_set(q) & (1ULL << v)) == 0) q |= (1ULL << v);
        return q;
    }
};

bool try_3okp(const Digraph& D, uint64_t A1, uint64_t A2, uint64_t A3, bool verify = false) {
    uint64_t tA1 = A1 | (A2 & ~D.out_of_set(A1));
    uint64_t tA2 = A2 & D.out_of_set(A1);
    uint64_t npt1 = D.out_of_set(tA1);
    uint64_t tA1p = tA1 | (A3 & ~npt1);
    uint64_t A3p = A3 & npt1;
    uint64_t W = tA2 | A3p;
    uint64_t U = tA1p & ~D.out_of_set(W);
    uint64_t KU = D.find_ok_subset(U);
    uint64_t Wp = W & ~D.out_of_set(KU);
    uint64_t KWp = D.find_ok_subset(Wp);
    if (KWp == ~0ULL) return false;
    if (verify) {
        uint64_t Q1 = KU | KWp;
        uint64_t B1 = tA1p & ~KU;
        uint64_t Y = W & ~D.out_of_set(B1);
        uint64_t QY = D.find_qk_subset(Y);
        uint64_t B1p = B1 & ~D.out_of_set(QY);
        uint64_t KB1p = D.find_ok_subset(B1p);
        uint64_t Q2 = QY | KB1p;
        uint64_t full = (1ULL << D.n) - 1;
        if (!D.is_qk(Q1) || !D.is_qk(Q2) || (Q1 & Q2) != 0 || ((D.nplus_closed(Q1) | D.nplus_closed(Q2)) != full)) {
            cerr << "VERIFICATION BUG!\n";
            exit(1);
        }
    }
    return true;
}

int main() {
    mt19937 rng(314159);

    // 1. 90-way 6-colorable benchmark
    cout << "=== 1. Benchmark 90-way Asymmetric 3-OKP Theorem on 6-Colorable Digraphs ===\n";
    vector<array<int, 6>> splits90;
    for (int a = 0; a < 6; a++)
        for (int b = a + 1; b < 6; b++) {
            vector<int> rem;
            for (int i = 0; i < 6; i++) if (i != a && i != b) rem.push_back(i);
            int ps[6][4] = {{0,1,2,3},{2,3,0,1},{0,2,1,3},{1,3,0,2},{0,3,1,2},{1,2,0,3}};
            for (int s = 0; s < 6; s++)
                splits90.push_back({a, b, rem[ps[s][0]], rem[ps[s][1]], rem[ps[s][2]], rem[ps[s][3]]});
        }
    // Note: 15 * 6 = 90 ordered splits (A1, A2, A3)
    for (auto [n, p] : vector<pair<int,int>>{{12, 65}, {12, 80}, {15, 65}, {15, 80}}) {
        int sf = 0, closed = 0;
        for (int t = 0; t < 400; t++) {
            Digraph D(n);
            vector<int> col(n);
            uint64_t C[6] = {};
            for (int i = 0; i < n; i++) { col[i] = i % 6; C[col[i]] |= (1ULL << i); }
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (col[i] == col[j]) continue;
                if ((int)(rng() % 100) < p) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
            }
            if (!D.source_free()) continue;
            sf++;
            bool ok = false;
            for (auto& sp : splits90) {
                if (try_3okp(D, C[sp[0]]|C[sp[1]], C[sp[2]]|C[sp[3]], C[sp[4]]|C[sp[5]], true)) {
                    ok = true; break;
                }
            }
            if (ok) closed++;
        }
        cout << "6-col n=" << n << " p=" << p << "%: closed=" << closed << "/" << sf
             << " (" << fixed << setprecision(1) << (100.0 * closed / max(1, sf)) << "%)\n";
    }

    // 2. Adversarial SA on 30-way 5-colorable (n=8..12)
    cout << "\n=== 2. Adversarial SA on 30-way 5-Colorable Asymmetric 3-OKP ===\n";
    vector<array<int, 5>> splits30;
    for (int m = 0; m < 5; m++) {
        vector<int> rem;
        for (int i = 0; i < 5; i++) if (i != m) rem.push_back(i);
        int ps[6][4] = {{0,1,2,3},{2,3,0,1},{0,2,1,3},{1,3,0,2},{0,3,1,2},{1,2,0,3}};
        for (int s = 0; s < 6; s++)
            splits30.push_back({rem[ps[s][0]], rem[ps[s][1]], rem[ps[s][2]], rem[ps[s][3]], m});
    }
    for (int n : {8, 9, 10, 11, 12}) {
        vector<int> col(n);
        uint64_t C[5] = {};
        for (int i = 0; i < n; i++) { col[i] = i % 5; C[col[i]] |= (1ULL << i); }
        auto count_good = [&](const Digraph& D) {
            int g = 0;
            for (auto& sp : splits30)
                if (try_3okp(D, C[sp[0]]|C[sp[1]], C[sp[2]]|C[sp[3]], C[sp[4]], false)) g++;
            return g;
        };
        int best = 31;
        for (int rep = 0; rep < 20; rep++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (col[i] == col[j]) continue;
                if ((rng() % 100) < 75) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
            }
            if (!D.source_free()) continue;
            int cur = count_good(D);
            if (cur < best) best = cur;
            double temp = 3.0;
            for (int st = 0; st < 400; st++) {
                temp *= 0.994;
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                Digraph D2 = D;
                int state = D2.has_arc(u, v) ? 1 : (D2.has_arc(v, u) ? 2 : 0);
                int nstate = (state + 1 + (rng() % 2)) % 3;
                D2.del_arc(u, v); D2.del_arc(v, u);
                if (nstate == 1) D2.add_arc(u, v);
                else if (nstate == 2) D2.add_arc(v, u);
                if (!D2.source_free()) continue;
                int nxt = count_good(D2);
                if (nxt <= cur || exp(-(nxt - cur) / max(0.05, temp)) > (double)(rng() % 10000) / 10000.0) {
                    D = D2; cur = nxt;
                    if (cur < best) { best = cur; if (best == 0) break; }
                }
            }
            if (best == 0) break;
        }
        cout << "5-col n=" << n << ": min_good_splits = " << best << "/30\n";
    }
    return 0;
}
