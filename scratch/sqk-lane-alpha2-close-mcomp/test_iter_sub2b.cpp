#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(adj, 0, sizeof(adj)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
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
bool is_alpha2(const Digraph &D) {
    uint32_t full = (1u << D.n) - 1;
    for (int i = 0; i < D.n; i++) {
        uint32_t m = full & ~((1u << i) | D.adj[i]);
        for (uint32_t x = m; x; x &= x - 1) {
            int j = __builtin_ctz(x);
            if ((m & ~(1u << j) & ~D.adj[j]) != 0) return false;
        }
    }
    return true;
}

// Evaluate min weight of {z, a*} (a* = wking(A0)) in Subcase 2B for S = argmax(w(A), -|Z|)
double eval_zastar_w(const Digraph &D, const vector<double> &w, bool &is_sub2b, bool &iter_ok) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t best_S = 0; double best_w = -1; int best_Z = D.n + 1;
    auto consider = [&](uint32_t S) {
        double wA = weight_of(w, nplus_closed(D, S));
        int szZ = __builtin_popcount(full & ~npp_closed(D, S));
        if (wA > best_w + 1e-12 || (fabs(wA - best_w) <= 1e-12 && szZ < best_Z)) {
            best_w = wA; best_S = S; best_Z = szZ;
        }
    };
    for (int i = 0; i < D.n; i++) {
        consider(1u << i);
        for (int j = i + 1; j < D.n; j++)
            if (!((D.adj[i] >> j) & 1)) consider((1u << i) | (1u << j));
    }
    is_sub2b = false; iter_ok = true;
    if (best_Z == 0) return 1.0;

    uint32_t S = best_S;
    uint32_t A = nplus_closed(D, S);
    uint32_t Z = full & ~npp_closed(D, S);
    // Check if Subcase 2B
    int best_z = -1; double best_wz = -1; int best_dz = -1;
    for (uint32_t x = Z; x; x &= x - 1) {
        int i = __builtin_ctz(x);
        if (is_qk_in(D, Z, 1u << i)) {
            uint32_t Mz = full & ~((1u << i) | D.adj[i]);
            if ((A & Mz) == 0) return 1.0;
            uint32_t nz = ((1u << i) | D.out[i]) & Z;
            double wz = weight_of(w, nz); int dz = __builtin_popcount(nz);
            if (wz > best_wz + 1e-12 || (fabs(wz - best_wz) <= 1e-12 && dz > best_dz)) {
                best_wz = wz; best_dz = dz; best_z = i;
            }
        }
        for (uint32_t y = x & (x - 1); y; y &= y - 1) {
            int j = __builtin_ctz(y);
            if (!((D.adj[i] >> j) & 1) && is_qk_in(D, Z, (1u << i) | (1u << j))) return 1.0;
        }
    }
    if (best_z == -1) return 1.0;
    is_sub2b = true;
    uint32_t Mz = full & ~((1u << best_z) | D.adj[best_z]);
    uint32_t A0 = A & Mz;
    int best_a = -1; double best_wa = -1; int best_da = -1;
    for (uint32_t x = A0; x; x &= x - 1) {
        int a = __builtin_ctz(x);
        uint32_t na = ((1u << a) | D.out[a]) & A0;
        double wa = weight_of(w, na); int da = __builtin_popcount(na);
        if (wa > best_wa + 1e-12 || (fabs(wa - best_wa) <= 1e-12 && da > best_da)) {
            best_wa = wa; best_da = da; best_a = a;
        }
    }
    uint32_t S1 = (1u << best_z) | (1u << best_a);
    double w1 = weight_of(w, nplus_closed(D, S1));

    // Also test iterating S -> S1 up to 10 steps
    uint32_t curS = S1;
    iter_ok = false;
    for (int it = 0; it < 10; it++) {
        double wc = weight_of(w, nplus_closed(D, curS));
        if (wc < 0.5 - 1e-12) break;
        uint32_t Zc = full & ~npp_closed(D, curS);
        if (Zc == 0) { iter_ok = true; break; }
        uint32_t Ac = nplus_closed(D, curS);
        bool done = false;
        int bz = -1; double bwz = -1; int bdz = -1;
        for (uint32_t x = Zc; x; x &= x - 1) {
            int i = __builtin_ctz(x);
            if (is_qk_in(D, Zc, 1u << i)) {
                uint32_t Mzi = full & ~((1u << i) | D.adj[i]);
                if ((Ac & Mzi) == 0) { iter_ok = true; done = true; break; }
                uint32_t nz = ((1u << i) | D.out[i]) & Zc;
                double wz = weight_of(w, nz); int dz = __builtin_popcount(nz);
                if (wz > bwz + 1e-12 || (fabs(wz - bwz) <= 1e-12 && dz > bdz)) {
                    bwz = wz; bdz = dz; bz = i;
                }
            }
            for (uint32_t y = x & (x - 1); y; y &= y - 1) {
                int j = __builtin_ctz(y);
                if (!((D.adj[i] >> j) & 1) && is_qk_in(D, Zc, (1u << i) | (1u << j))) {
                    iter_ok = true; done = true; break;
                }
            }
            if (done) break;
        }
        if (done) break;
        uint32_t Mzb = full & ~((1u << bz) | D.adj[bz]);
        uint32_t A0c = Ac & Mzb;
        int ba = -1; double bwa = -1; int bda = -1;
        for (uint32_t x = A0c; x; x &= x - 1) {
            int a = __builtin_ctz(x);
            uint32_t na = ((1u << a) | D.out[a]) & A0c;
            double wa = weight_of(w, na); int da = __builtin_popcount(na);
            if (wa > bwa + 1e-12 || (fabs(wa - bwa) <= 1e-12 && da > bda)) {
                bwa = wa; bda = da; ba = a;
            }
        }
        curS = (1u << bz) | (1u << ba);
    }
    return w1;
}

int main() {
    mt19937 rng(20261204);
    uniform_real_distribution<double> U(0, 1);
    double min_w1 = 1.0;
    int sub2b_hits = 0, w1_lt_half = 0, iter_fails = 0;

    for (int n : {6, 7, 8, 9, 10, 12}) {
        for (int restart = 0; restart < 150; restart++) {
            Digraph D(n);
            bool dig = (restart % 2 == 1);
            uint32_t nonadj[20] = {0};
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            double np = 0.2 + 0.55 * (restart % 5) / 4.0;
            for (auto [i, j] : pairs) {
                if (U(rng) < np && (nonadj[i] & nonadj[j]) == 0) {
                    nonadj[i] |= (1u << j); nonadj[j] |= (1u << i);
                } else {
                    if (dig && rng() % 3 == 0) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
            }
            vector<double> w(n, 1.0 / n);
            bool s2b, iok;
            double cur = eval_zastar_w(D, w, s2b, iok);
            for (int step = 0; step < 600; step++) {
                Digraph D2 = D;
                vector<double> w2 = w;
                if (rng() % 2 == 0) {
                    int i = rng() % n;
                    w2[i] = max(0.0, w2[i] + (U(rng) - 0.5) * 0.3);
                    double s = accumulate(w2.begin(), w2.end(), 0.0);
                    if (s < 1e-9) continue;
                    for (double &x : w2) x /= s;
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int nst = rng() % (dig ? 4 : 3);
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                    if (nst == 1) D2.add_arc(u, v);
                    else if (nst == 2) D2.add_arc(v, u);
                    else if (nst == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
                    if (nst == 0 && !is_alpha2(D2)) continue;
                }
                bool s2b2, iok2;
                double val2 = eval_zastar_w(D2, w2, s2b2, iok2);
                if (s2b2) {
                    sub2b_hits++;
                    min_w1 = min(min_w1, val2);
                    if (val2 < 0.5 - 1e-9) w1_lt_half++;
                    if (!iok2) iter_fails++;
                }
                double T = max(0.005, 0.15 * (1.0 - step / 600.0));
                if (val2 <= cur || U(rng) < exp((cur - val2) / T)) { D = D2; w = w2; cur = val2; }
            }
        }
    }
    cout << "Iterated Subcase 2B SA: sub2b_hits=" << sub2b_hits
         << " min_w({z,a*})=" << min_w1 << " w1<1/2=" << w1_lt_half
         << " iter_fails=" << iter_fails << endl;
    return 0;
}
