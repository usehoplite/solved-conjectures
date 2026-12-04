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
    for (uint32_t x = S; x; x &= x - 1) {
        int u = __builtin_ctz(x);
        if (D.adj[u] & S) return false;
    }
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
    mt19937 rng(12345);
    int fail_not_qk = 0, fail_low_w = 0, fail_both = 0;
    int fail_zxz_not_qk = 0, fail_zxz_low_w = 0;
    int fail_any_a_in_A0 = 0;
    int fail_any_x_in_Mz = 0;
    int total_sub2b = 0;
    int shown = 0;

    for (int trial = 0; trial < 50000; trial++) {
        int n = 5 + (trial % 10);
        double np = 0.15 + 0.65 * ((trial / 10) % 5) / 4.0;
        bool dig = (trial % 2 == 1);
        Digraph D = gen_alpha2(n, rng, np, dig);
        uint32_t full = (1u << n) - 1;

        vector<double> w(n);
        double sw = 0;
        int wmode = trial % 3;
        for (int i = 0; i < n; i++) {
            if (wmode == 0) w[i] = (rng() % 100) + 1;
            else if (wmode == 1) w[i] = (rng() % 3 == 0) ? 0.0 : ((rng() % 20) + 1);
            else w[i] = pow(2.0, (int)(rng() % 8));
            sw += w[i];
        }
        if (sw == 0) { w[0] = 1; sw = 1; }
        for (int i = 0; i < n; i++) w[i] /= sw;

        uint32_t best_maxW_S = 0;
        double best_maxW = -1.0;
        int best_maxW_Z = n + 1;

        auto consider = [&](uint32_t S) {
            uint32_t A = nplus_closed(D, S);
            double wA = weight_of(w, A);
            uint32_t Z = full & ~npp_closed(D, S);
            int szZ = __builtin_popcount(Z);
            if (wA > best_maxW + 1e-12 || (fabs(wA - best_maxW) <= 1e-12 && szZ < best_maxW_Z)) {
                best_maxW = wA; best_maxW_S = S; best_maxW_Z = szZ;
            }
        };
        for (int i = 0; i < n; i++) {
            consider(1u << i);
            for (int j = i + 1; j < n; j++)
                if (!((D.adj[i] >> j) & 1)) consider((1u << i) | (1u << j));
        }
        if (best_maxW_Z == 0) continue;

        uint32_t S = best_maxW_S;
        uint32_t A = nplus_closed(D, S);
        uint32_t Z = full & ~npp_closed(D, S);
        uint32_t B = full & ~(A | Z);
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
        total_sub2b++;

        bool ok_zastar = false, ok_zxz = false, ok_any_A0 = false, ok_any_Mz = false;
        bool any_zastar_qk = false, any_zastar_w = false;
        bool any_zxz_qk = false, any_zxz_w = false;

        for (int z : kings_Z) {
            uint32_t Mz = full & ~((1u << z) | D.adj[z]);
            uint32_t A0 = A & Mz;
            // weighted king of A0
            int best_a = -1; double best_wa = -1; int best_da = -1;
            for (uint32_t x = A0; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                uint32_t na = ((1u << a) | D.out[a]) & A0;
                double wa = weight_of(w, na); int da = __builtin_popcount(na);
                if (wa > best_wa + 1e-12 || (fabs(wa - best_wa) <= 1e-12 && da > best_da)) {
                    best_wa = wa; best_da = da; best_a = a;
                }
            }
            uint32_t Q1 = (1u << z) | (1u << best_a);
            bool qk1 = is_qk_in(D, full, Q1);
            bool w1 = weight_of(w, nplus_closed(D, Q1)) >= 0.5 - 1e-12;
            if (qk1) any_zastar_qk = true;
            if (w1) any_zastar_w = true;
            if (qk1 && w1) ok_zastar = true;

            // weighted king of Mz
            int best_x = -1; double best_wx = -1; int best_dx = -1;
            for (uint32_t x = Mz; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                uint32_t na = ((1u << a) | D.out[a]) & Mz;
                double wa = weight_of(w, na); int da = __builtin_popcount(na);
                if (wa > best_wx + 1e-12 || (fabs(wa - best_wx) <= 1e-12 && da > best_dx)) {
                    best_wx = wa; best_dx = da; best_x = a;
                }
            }
            uint32_t Q2 = (1u << z) | (1u << best_x);
            bool qk2 = is_qk_in(D, full, Q2);
            bool w2 = weight_of(w, nplus_closed(D, Q2)) >= 0.5 - 1e-12;
            if (qk2) any_zxz_qk = true;
            if (w2) any_zxz_w = true;
            if (qk2 && w2) ok_zxz = true;

            for (uint32_t x = A0; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                uint32_t Q = (1u << z) | (1u << a);
                if (is_qk_in(D, full, Q) && weight_of(w, nplus_closed(D, Q)) >= 0.5 - 1e-12) ok_any_A0 = true;
            }
            for (uint32_t x = Mz; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                uint32_t Q = (1u << z) | (1u << a);
                if (is_qk_in(D, full, Q) && weight_of(w, nplus_closed(D, Q)) >= 0.5 - 1e-12) ok_any_Mz = true;
            }
        }
        if (!ok_zastar) {
            if (!any_zastar_qk && !any_zastar_w) fail_both++;
            else if (!any_zastar_qk) fail_not_qk++;
            else fail_low_w++;
            if (shown < 3) {
                shown++;
                cout << "--- Fail #" << shown << " (n=" << n << ", dig=" << dig << ") ---" << endl;
                cout << "  |S|=" << __builtin_popcount(S) << " w(A)=" << weight_of(w, A)
                     << " w(B)=" << weight_of(w, B) << " w(Z)=" << weight_of(w, Z)
                     << " |A|=" << __builtin_popcount(A) << " |B|=" << __builtin_popcount(B) << " |Z|=" << __builtin_popcount(Z) << endl;
                cout << "  ok_zxz=" << ok_zxz << " ok_any_A0=" << ok_any_A0 << " ok_any_Mz=" << ok_any_Mz
                     << " zastar_qk=" << any_zastar_qk << " zastar_w=" << any_zastar_w << endl;
            }
        }
        if (!ok_zxz) {
            if (!any_zxz_qk) fail_zxz_not_qk++;
            if (!any_zxz_w) fail_zxz_low_w++;
        }
        if (!ok_any_A0) fail_any_a_in_A0++;
        if (!ok_any_Mz) fail_any_x_in_Mz++;
    }
    cout << "Total Subcase 2B: " << total_sub2b << endl;
    cout << "  z+wking(A0) fails: not_qk=" << fail_not_qk << " low_w=" << fail_low_w << " both=" << fail_both << endl;
    cout << "  z+wking(Mz) fails: not_qk=" << fail_zxz_not_qk << " low_w=" << fail_zxz_low_w << endl;
    cout << "  any {z, a in A0} fails: " << fail_any_a_in_A0 << endl;
    cout << "  any {z, x in Mz} fails: " << fail_any_x_in_Mz << endl;
    return 0;
}
