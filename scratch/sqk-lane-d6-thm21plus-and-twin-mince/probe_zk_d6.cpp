#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out0, out1, in0, in1;
    vector<int> dout, din;

    Digraph(int n_ = 0) : n(n_), out0(n_, 0), out1(n_, 0), in0(n_, 0), in1(n_, 0), dout(n_, 0), din(n_, 0) {}

    inline bool has_arc(int u, int v) const {
        return (v < 64) ? ((out0[u] >> v) & 1ULL) : ((out1[u] >> (v - 64)) & 1ULL);
    }
    inline void add_arc(int u, int v) {
        if (u == v || has_arc(u, v)) return;
        if (v < 64) out0[u] |= (1ULL << v); else out1[u] |= (1ULL << (v - 64));
        if (u < 64) in0[v] |= (1ULL << u); else in1[v] |= (1ULL << (u - 64));
        dout[u]++; din[v]++;
    }
    bool is_oriented() const {
        for (int u = 0; u < n; u++)
            if ((out0[u] & in0[u]) || (out1[u] & in1[u])) return false;
        return true;
    }
    bool is_sf_and_srcf() const {
        for (int u = 0; u < n; u++) if (dout[u] == 0 || din[u] == 0) return false;
        return true;
    }
    int max_dout() const { return *max_element(dout.begin(), dout.end()); }
    int max_din() const { return *max_element(din.begin(), din.end()); }

    int eval_M(int v) const {
        if (dout[v] == 0) return 999;
        uint64_t rem0 = (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        uint64_t rem1 = (n > 64) ? ((n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL)) : 0ULL;
        uint64_t del0 = out0[v], del1 = out1[v];
        if (v < 64) del0 |= (1ULL << v); else del1 |= (1ULL << (v - 64));
        rem0 &= ~del0; rem1 &= ~del1;

        uint64_t sv0 = 0, sv1 = 0;
        uint64_t x = rem0;
        while (x) {
            int u = __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv0 |= (1ULL << u);
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv1 |= (1ULL << (u - 64));
        }

        int q0_cnt = 0, p0_cnt = 0;
        while (true) {
            int pick = -1;
            x = rem0;
            while (x) {
                int u = __builtin_ctzll(x); x &= x - 1;
                if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                    if ((out0[u] & rem0) != 0 || (out1[u] & rem1) != 0) { pick = u; break; }
                }
            }
            if (pick == -1) {
                x = rem1;
                while (x) {
                    int u = 64 + __builtin_ctzll(x); x &= x - 1;
                    if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                        if ((out0[u] & rem0) != 0 || (out1[u] & rem1) != 0) { pick = u; break; }
                    }
                }
            }
            if (pick == -1) break;
            q0_cnt++;
            uint64_t o0 = out0[pick] & rem0;
            uint64_t o1 = out1[pick] & rem1;
            p0_cnt += __builtin_popcountll(o0) + __builtin_popcountll(o1);
            rem0 &= ~o0; rem1 &= ~o1;
            if (pick < 64) rem0 &= ~(1ULL << pick); else rem1 &= ~(1ULL << (pick - 64));
        }

        int s_iso = 0, i_cov = 0;
        x = rem0;
        while (x) {
            int u = __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                if ((sv0 >> u) & 1ULL) s_iso++; else i_cov++;
            }
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                if ((sv1 >> (u - 64)) & 1ULL) s_iso++; else i_cov++;
            }
        }
        return s_iso - dout[v] - (p0_cnt - q0_cnt) - i_cov;
    }

    int min_M_all() const {
        int mn = 999;
        for (int v = 0; v < n; v++) mn = min(mn, eval_M(v));
        return mn;
    }
    int min_M_reps(const vector<int>& reps) const {
        int mn = 999;
        for (int v : reps) mn = min(mn, eval_M(v));
        return mn;
    }
};

int main() {
    mt19937_64 rng(20261204);

    int tested = 0, best_M = -999;
    for (int k : {3, 4, 5}) {
        for (int m = 2; m <= 5; m++) {
            for (int L = 1; L <= 5; L++) {
                int per = m + m * L;
                int n = k * per;
                if (n > 120) continue;
                auto hub = [&](int c, int j) { return ((c % k + k) % k) * per + ((j % m + m) % m); };
                auto leaf = [&](int c, int j, int t) { return ((c % k + k) % k) * per + m + ((j % m + m) % m) * L + t; };
                vector<int> reps = {hub(0, 0), leaf(0, 0, 0)};
                if (L >= 2) reps.push_back(leaf(0, 0, 1));

                for (int trial = 0; trial < 2000; trial++) {
                    Digraph D(n);
                    int hh_deg = 1 + rng() % min(6, m + 1);
                    vector<pair<int,int>> hh_rules;
                    for (int i = 0; i < hh_deg; i++) {
                        int dc = rng() % k, dj = rng() % m;
                        if (dc == 0 && dj == 0) continue;
                        hh_rules.push_back({dc, dj});
                    }
                    int hl_dc = rng() % k;
                    int lh_deg = 1 + rng() % min(6, m + 1);
                    vector<pair<int,int>> lh_rules;
                    for (int i = 0; i < lh_deg; i++) {
                        lh_rules.push_back({(int)(rng() % k), (int)(rng() % m)});
                    }
                    bool use_t_rule = (rng() % 3 == 0);
                    int t_dc = rng() % k;

                    for (int c = 0; c < k; c++) {
                        for (int j = 0; j < m; j++) {
                            int h = hub(c, j);
                            for (auto [dc, dj] : hh_rules) D.add_arc(h, hub(c + dc, j + dj));
                            for (int t = 0; t < L; t++) D.add_arc(h, leaf(c + hl_dc, j, t));
                            for (int t = 0; t < L; t++) {
                                int lf = leaf(c, j, t);
                                for (auto [dc, dj] : lh_rules) D.add_arc(lf, hub(c + dc, j + dj));
                                if (use_t_rule) D.add_arc(lf, hub(c + t_dc, j + 1 + (t % max(1, m - 1))));
                            }
                        }
                    }
                    if (!D.is_sf_and_srcf() || !D.is_oriented()) continue;
                    if (D.max_dout() > 6) continue;
                    tested++;
                    int mm = D.min_M_reps(reps);
                    if (mm >= best_M) {
                        int mm_full = D.min_M_all();
                        if (mm_full > best_M) {
                            best_M = mm_full;
                            cout << "[NEW BEST Z_k x Z_m D+<=6] n=" << n << " k=" << k << " m=" << m << " L=" << L
                                 << " D+=" << D.max_dout() << " D-=" << D.max_din() << " minM=" << mm_full << "\n";
                        }
                    }
                }
            }
        }
    }
    cout << "Z_k x Z_m search done: tested=" << tested << " valid ori SF D+<=6 graphs, best minM=" << best_M << "\n";

    int cay_tested = 0, cay_best = -999;
    for (int n = 7; n <= 65; n++) {
        for (int trial = 0; trial < 300; trial++) {
            int deg = 1 + rng() % 6;
            vector<int> S;
            for (int i = 0; i < deg; i++) {
                int s = 1 + rng() % (n - 1);
                bool ok = true;
                for (int x : S) if (x == s || (x + s) % n == 0) ok = false;
                if (ok) S.push_back(s);
            }
            if (S.empty()) continue;
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int s : S) D.add_arc(u, (u + s) % n);
            cay_tested++;
            int m0 = D.eval_M(0);
            if (m0 > cay_best) {
                cay_best = m0;
                cout << "[NEW BEST Cayley D+<=6] n=" << n << " deg=" << S.size() << " M=" << m0 << "\n";
            }
        }
    }
    cout << "Cayley search done: tested=" << cay_tested << " best M=" << cay_best << "\n";
    return 0;
}
