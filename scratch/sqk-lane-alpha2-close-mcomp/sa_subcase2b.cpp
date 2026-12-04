#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24], adj[24];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(adj, 0, sizeof(adj)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
};

uint32_t nplus_closed(const Digraph &D, uint32_t S) {
    uint32_t res = S;
    for (uint32_t x = S; x; x &= x - 1) res |= D.out[__builtin_ctz(x)];
    return res;
}
uint32_t npp_closed(const Digraph &D, uint32_t S) {
    uint32_t n1 = nplus_closed(D, S);
    uint32_t n2 = n1;
    for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
    return n2;
}
bool is_qk_in(const Digraph &D, uint32_t mask, uint32_t S) {
    if (S == 0 || (S & ~mask)) return false;
    for (uint32_t x = S; x; x &= x - 1) if (D.adj[__builtin_ctz(x)] & S) return false;
    uint32_t n1 = S;
    for (uint32_t x = S; x; x &= x - 1) n1 |= (D.out[__builtin_ctz(x)] & mask);
    uint32_t n2 = n1;
    for (uint32_t x = n1; x; x &= x - 1) n2 |= (D.out[__builtin_ctz(x)] & mask);
    return n2 == mask;
}
double weight_of(const vector<double> &w, uint32_t mask) {
    double s = 0;
    for (uint32_t x = mask; x; x &= x - 1) s += w[__builtin_ctz(x)];
    return s;
}

Digraph gen_alpha2(int n, mt19937 &rng, double nonedge_p, bool allow_digon) {
    Digraph D(n);
    uint32_t nonadj[24] = {0};
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    uniform_real_distribution<double> U(0, 1);
    for (auto [i, j] : pairs) {
        if (U(rng) < nonedge_p && (nonadj[i] & nonadj[j]) == 0) {
            nonadj[i] |= (1u << j);
            nonadj[j] |= (1u << i);
        } else {
            if (allow_digon) {
                int r = rng() % 3;
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
                else { D.add_arc(i, j); D.add_arc(j, i); }
            } else {
                if (rng() & 1) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    }
    return D;
}

int main() {
    mt19937 rng(99999);
    int sub2b_cnt = 0;
    int fail_any_A0 = 0, fail_any_Mz = 0;
    int fail_any_A0_allS = 0; // even over ANY S with w(A)>=1/2!
    double min_best_A0 = 1.0, min_best_Mz = 1.0;

    for (int trial = 0; trial < 200000; trial++) {
        int n = 5 + (trial % 10);
        double np = 0.15 + 0.65 * ((trial / 10) % 5) / 4.0;
        bool dig = (trial % 2 == 1);
        Digraph D = gen_alpha2(n, rng, np, dig);
        uint32_t full = (1u << n) - 1;

        vector<double> w(n);
        double sw = 0;
        int wmode = trial % 4;
        for (int i = 0; i < n; i++) {
            if (wmode == 0) w[i] = (rng() % 100) + 1;
            else if (wmode == 1) w[i] = (rng() % 2 == 0) ? 0.0 : ((rng() % 10) + 1);
            else if (wmode == 2) w[i] = pow(3.0, (int)(rng() % 6));
            else w[i] = 1.0;
            sw += w[i];
        }
        if (sw == 0) { w[0] = 1; sw = 1; }
        for (int i = 0; i < n; i++) w[i] /= sw;

        // Pick S maximizing (w(N^+[S]), |N^{++}[S]|)
        uint32_t best_S = 0; double best_w = -1; int best_Z = n + 1;
        auto consider = [&](uint32_t S) {
            double wA = weight_of(w, nplus_closed(D, S));
            int szZ = __builtin_popcount(full & ~npp_closed(D, S));
            if (wA > best_w + 1e-12 || (fabs(wA - best_w) <= 1e-12 && szZ < best_Z)) {
                best_w = wA; best_S = S; best_Z = szZ;
            }
        };
        for (int i = 0; i < n; i++) {
            consider(1u << i);
            for (int j = i + 1; j < n; j++)
                if (!((D.adj[i] >> j) & 1)) consider((1u << i) | (1u << j));
        }
        if (best_Z == 0) continue;

        uint32_t S = best_S;
        uint32_t A = nplus_closed(D, S);
        uint32_t Z = full & ~npp_closed(D, S);
        vector<int> kings_Z;
        bool case2a = false;
        for (uint32_t x = Z; x; x &= x - 1) {
            int i = __builtin_ctz(x);
            if (is_qk_in(D, Z, 1u << i)) {
                kings_Z.push_back(i);
                uint32_t Mz = full & ~((1u << i) | D.adj[i]);
                if ((A & Mz) == 0) case2a = true;
            }
            for (uint32_t y = x & (x - 1); y; y &= y - 1) {
                int j = __builtin_ctz(y);
                if (!((D.adj[i] >> j) & 1) && is_qk_in(D, Z, (1u << i) | (1u << j))) case2a = true;
            }
        }
        if (case2a) continue;
        sub2b_cnt++;

        double best_A0_w = -1, best_Mz_w = -1;
        for (int z : kings_Z) {
            uint32_t Mz = full & ~((1u << z) | D.adj[z]);
            uint32_t A0 = A & Mz;
            for (uint32_t x = A0; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                uint32_t Q = (1u << z) | (1u << a);
                if (is_qk_in(D, full, Q)) best_A0_w = max(best_A0_w, weight_of(w, nplus_closed(D, Q)));
            }
            for (uint32_t x = Mz; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                uint32_t Q = (1u << z) | (1u << a);
                if (is_qk_in(D, full, Q)) best_Mz_w = max(best_Mz_w, weight_of(w, nplus_closed(D, Q)));
            }
        }
        if (best_A0_w < 0.5 - 1e-12) {
            fail_any_A0++;
            if (fail_any_A0 <= 3) {
                cout << "FAIL any_A0! n=" << n << " dig=" << dig << " best_A0_w=" << best_A0_w
                     << " best_Mz_w=" << best_Mz_w << " w(A)=" << best_w << endl;
            }
        }
        if (best_Mz_w < 0.5 - 1e-12) {
            fail_any_Mz++;
            if (fail_any_Mz <= 3) {
                cout << "FAIL any_Mz! n=" << n << " dig=" << dig << " best_Mz_w=" << best_Mz_w
                     << " w(A)=" << best_w << endl;
            }
        }
        if (best_A0_w >= 0) min_best_A0 = min(min_best_A0, best_A0_w);
        if (best_Mz_w >= 0) min_best_Mz = min(min_best_Mz, best_Mz_w);
    }
    cout << "200k random alpha<=2: sub2b=" << sub2b_cnt
         << " fail_any_A0=" << fail_any_A0 << " (min=" << min_best_A0 << ")"
         << " fail_any_Mz=" << fail_any_Mz << " (min=" << min_best_Mz << ")" << endl;
    return 0;
}
