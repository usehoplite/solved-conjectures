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
    uint32_t srcs_mask(uint32_t mask) const {
        uint32_t res = 0, m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((in[u] & mask) == 0) res |= (1u << u);
        }
        return res;
    }
    uint32_t nplus_mask(uint32_t mask) const {
        uint32_t res = 0, m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    pair<bool, int> check_case1_and_min_src() const {
        int N = 1 << n;
        vector<uint8_t> is_dag(N, 0);
        is_dag[0] = 1;
        for (int m = 1; m < N; m++) {
            uint32_t x = m;
            while (x) {
                int u = __builtin_ctz(x); x &= x - 1;
                if ((in[u] & m) == 0) {
                    if (is_dag[m ^ (1 << u)]) { is_dag[m] = 1; break; }
                }
            }
        }
        int allm = N - 1;
        bool has_case1 = false;
        int min_src = n;
        for (int A3 = 0; A3 < N; A3++) {
            if (!is_dag[A3]) continue;
            int H = allm ^ A3;
            if (H == 0) continue;
            int sc = __builtin_popcount(srcs_mask(H));
            bool a3_cov = ((A3 & ~nplus_mask(H)) == 0);
            if (sc >= min_src && (!a3_cov || sc > 0 || has_case1)) continue;
            bool h_2acyc = false;
            for (int A1 = H; ; A1 = (A1 - 1) & H) {
                if (is_dag[A1] && is_dag[H ^ A1]) { h_2acyc = true; break; }
                if (A1 == 0) break;
            }
            if (!h_2acyc) continue;
            if (sc < min_src) min_src = sc;
            if (sc == 0 && a3_cov) { has_case1 = true; break; }
        }
        return {has_case1, min_src};
    }
    vector<uint32_t> all_qks() const {
        uint32_t allm = (1u << n) - 1;
        vector<uint32_t> undir(n, 0), reach2(n, 0);
        for (int u = 0; u < n; u++) {
            undir[u] = out[u] | in[u];
            uint32_t r = (1u << u) | out[u];
            uint32_t o = out[u];
            while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
            reach2[u] = r;
        }
        vector<uint32_t> res;
        function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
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

int main() {
    Digraph P7(7);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) P7.add_arc(i, (i + d) % 7);
    auto [c1, ms] = P7.check_case1_and_min_src();
    cout << "P7 (n=7): has_case1=" << c1 << ", min_src(H)=" << ms << "\n";

    mt19937 rng(42);
    for (int n = 7; n <= 10; n++) {
        int tested = 0, no_case1 = 0, no_sfH = 0, no_disj = 0;
        for (int trial = 0; trial < 5000 && tested < 400; trial++) {
            vector<int> part(n);
            for (int i = 0; i < n; i++) part[i] = i % 3;
            shuffle(part.begin(), part.end(), rng);
            double p = 0.25 + 0.55 * (rng() % 100) / 100.0;
            Digraph D(n);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if ((rng() % 1000) / 1000.0 > p) continue;
                    if (part[i] == part[j]) {
                        D.add_arc(i, j);
                    } else {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
                }
            }
            if (!D.is_sc()) continue;
            tested++;
            auto [hc1, msrc] = D.check_case1_and_min_src();
            if (!hc1) {
                no_case1++;
                if (msrc > 0) no_sfH++;
                auto qks = D.all_qks();
                bool has_disj = false;
                for (auto a : qks) for (auto b : qks) if ((a & b) == 0) { has_disj = true; break; }
                if (!has_disj) no_disj++;
            }
        }
        cout << "n=" << n << ": tested_3acyc_SC=" << tested
             << ", no_case1=" << no_case1 << ", no_sfH=" << no_sfH
             << ", no_disj=" << no_disj << "\n";
    }
    return 0;
}
