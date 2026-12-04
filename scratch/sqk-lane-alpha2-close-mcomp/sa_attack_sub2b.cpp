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

// Evaluate min over ALL Subcase 2B IS S (with w(A)>=1/2) of max valid {z, a in A0} weight
// Wait: we want to know if for S = argmax(w(A), -|Z|), {z, a in A0} can EVER fail!
double eval_argmax_sub2b(const Digraph &D, const vector<double> &w, bool &is_sub2b, double &best_Mz) {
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
    is_sub2b = false;
    best_Mz = 1.0;
    if (best_Z == 0) return 1.0;

    uint32_t A = nplus_closed(D, best_S);
    uint32_t Z = full & ~npp_closed(D, best_S);
    vector<int> kings_Z;
    for (uint32_t x = Z; x; x &= x - 1) {
        int i = __builtin_ctz(x);
        if (is_qk_in(D, Z, 1u << i)) {
            kings_Z.push_back(i);
            uint32_t Mz = full & ~((1u << i) | D.adj[i]);
            if ((A & Mz) == 0) return 1.0;
        }
        for (uint32_t y = x & (x - 1); y; y &= y - 1) {
            int j = __builtin_ctz(y);
            if (!((D.adj[i] >> j) & 1) && is_qk_in(D, Z, (1u << i) | (1u << j))) return 1.0;
        }
    }
    is_sub2b = true;
    double best_A0 = 0.0;
    best_Mz = 0.0;
    for (int z : kings_Z) {
        uint32_t Mz = full & ~((1u << z) | D.adj[z]);
        uint32_t A0 = A & Mz;
        for (uint32_t x = A0; x; x &= x - 1) {
            int a = __builtin_ctz(x);
            uint32_t Q = (1u << z) | (1u << a);
            if (is_qk_in(D, full, Q)) best_A0 = max(best_A0, weight_of(w, nplus_closed(D, Q)));
        }
        for (uint32_t x = Mz; x; x &= x - 1) {
            int a = __builtin_ctz(x);
            uint32_t Q = (1u << z) | (1u << a);
            if (is_qk_in(D, full, Q)) best_Mz = max(best_Mz, weight_of(w, nplus_closed(D, Q)));
        }
    }
    return best_A0;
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

int main() {
    mt19937 rng(777);
    uniform_real_distribution<double> U(0, 1);
    double global_min_A0 = 1.0, global_min_Mz = 1.0;
    int sub2b_hits = 0, fail_A0 = 0, fail_Mz = 0;

    for (int n : {6, 7, 8, 9, 10, 12}) {
        for (int restart = 0; restart < 150; restart++) {
            Digraph D(n);
            bool dig = (restart % 2 == 1);
            uint32_t nonadj[20] = {0};
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            double np = 0.25 + 0.5 * (restart % 5) / 4.0;
            for (auto [i, j] : pairs) {
                if (U(rng) < np && (nonadj[i] & nonadj[j]) == 0) {
                    nonadj[i] |= (1u << j); nonadj[j] |= (1u << i);
                } else {
                    if (dig && rng() % 3 == 0) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
            vector<double> w(n, 1.0 / n);
            bool s2b; double bMz;
            double cur = eval_argmax_sub2b(D, w, s2b, bMz);
            for (int step = 0; step < 800; step++) {
                Digraph D2 = D;
                vector<double> w2 = w;
                if (rng() % 2 == 0) {
                    // Perturb weights
                    int i = rng() % n;
                    w2[i] = max(0.0, w2[i] + (U(rng) - 0.5) * 0.25);
                    double s = accumulate(w2.begin(), w2.end(), 0.0);
                    if (s < 1e-9) continue;
                    for (double &x : w2) x /= s;
                } else {
                    // Mutate one pair preserving alpha <= 2
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int st = ((D2.out[u] >> v) & 1) + 2 * ((D2.out[v] >> u) & 1);
                    int nst = rng() % (dig ? 4 : 3);
                    if (nst == st) continue;
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                    if (nst == 1) D2.add_arc(u, v);
                    else if (nst == 2) D2.add_arc(v, u);
                    else if (nst == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
                    if (nst == 0 && !is_alpha2(D2)) continue;
                }
                bool s2b2; double bMz2;
                double val2 = eval_argmax_sub2b(D2, w2, s2b2, bMz2);
                if (s2b2) {
                    sub2b_hits++;
                    if (val2 < global_min_A0) global_min_A0 = val2;
                    if (bMz2 < global_min_Mz) global_min_Mz = bMz2;
                    if (val2 < 0.5 - 1e-9) {
                        fail_A0++;
                        if (fail_A0 <= 3) {
                            cout << "SA FOUND fail_A0! n=" << n << " dig=" << dig << " val_A0=" << val2 << " val_Mz=" << bMz2 << endl;
                        }
                    }
                    if (bMz2 < 0.5 - 1e-9) {
                        fail_Mz++;
                        if (fail_Mz <= 3) {
                            cout << "SA FOUND fail_Mz! n=" << n << " dig=" << dig << " val_A0=" << val2 << " val_Mz=" << bMz2 << endl;
                        }
                    }
                }
                double T = max(0.005, 0.15 * (1.0 - step / 800.0));
                if (val2 <= cur || U(rng) < exp((cur - val2) / T)) {
                    D = D2; w = w2; cur = val2;
                }
            }
        }
    }
    cout << "SA finished: sub2b_hits=" << sub2b_hits
         << " fail_A0=" << fail_A0 << " (min_A0=" << global_min_A0 << ")"
         << " fail_Mz=" << fail_Mz << " (min_Mz=" << global_min_Mz << ")" << endl;
    return 0;
}
