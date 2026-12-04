#include <bits/stdc++.h>
using namespace std;

// 1. Check min w(U(T)) / W(T) over weighted tournaments T of size m = 4..9
// where U(T) = union_{g in K_{1/2}(T)} N^+_T[g].
void probe_min_U() {
    mt19937_64 rng(42);
    double gmin = 1.0;
    for (int m : {4, 5, 6, 7, 8, 9}) {
        double mmin = 1.0;
        for (int trial = 0; trial < 50000; trial++) {
            vector<uint32_t> out(m, 0);
            for (int i = 0; i < m; i++)
                for (int j = i + 1; j < m; j++)
                    if (rng() & 1) out[i] |= (1u << j);
                    else out[j] |= (1u << i);
            vector<int> w(m);
            int W = 0;
            for (int i = 0; i < m; i++) { w[i] = (rng() % 4 == 0) ? 0 : (1 + rng() % 10); W += w[i]; }
            if (W == 0) continue;
            uint32_t all = (1u << m) - 1;
            uint32_t U = 0;
            for (int g = 0; g < m; g++) {
                uint32_t r2 = (1u << g) | out[g];
                uint32_t tmp = out[g];
                while (tmp) { int z = __builtin_ctz(tmp); tmp &= tmp - 1; r2 |= out[z]; }
                if (r2 != all) continue;
                int c = w[g];
                tmp = out[g];
                while (tmp) { int z = __builtin_ctz(tmp); tmp &= tmp - 1; c += w[z]; }
                if (2 * c >= W) U |= (1u << g) | out[g];
            }
            int wU = 0;
            for (int i = 0; i < m; i++) if ((U >> i) & 1) wU += w[i];
            double ratio = (double)wU / W;
            if (ratio < mmin) mmin = ratio;
            if (ratio < gmin) gmin = ratio;
        }
        cout << "[min w(U(T))/W(T) for m=" << m << "] " << mmin << "\n";
    }
}

// 2. Targeted SA for Exist-CL on Tournaments (n = 8..22), allowing zero weights and starting from T(P_7)-like cores!
double eval_exist_cl_tourn(int n, const vector<uint64_t>& out, const vector<int>& w) {
    int W = 0;
    for (int x : w) W += x;
    if (W == 0) return 1.0;
    vector<double> covD(n);
    for (int u = 0; u < n; u++) {
        int c = w[u];
        uint64_t o = out[u];
        while (o) { int z = __builtin_ctzll(o); o &= o - 1; c += w[z]; }
        covD[u] = (double)c / W;
    }
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    double best = 0.0;
    for (int v = 0; v < n; v++) {
        uint64_t H = all & ~(out[v] | (1ULL << v));
        if (H == 0) return 1.0;
        int WH = 0;
        uint64_t t = H;
        while (t) { int z = __builtin_ctzll(t); t &= t - 1; WH += w[z]; }
        double bl = 0.0;
        t = H;
        while (t) {
            int q = __builtin_ctzll(t); t &= t - 1;
            uint64_t oq = out[q] & H;
            uint64_t r2 = (1ULL << q) | oq;
            uint64_t t2 = oq;
            while (t2) { int z = __builtin_ctzll(t2); t2 &= t2 - 1; r2 |= (out[z] & H); }
            if (r2 == H) {
                int cH = w[q];
                t2 = oq;
                while (t2) { int z = __builtin_ctzll(t2); t2 &= t2 - 1; cH += w[z]; }
                if (2 * cH >= WH) {
                    if (covD[q] > bl) bl = covD[q];
                }
            }
        }
        if (bl > best) best = bl;
    }
    return best;
}

void sa_exist_cl_tourn() {
    mt19937_64 rng(20261204);
    double gmin = 2.0;
    int evals = 0;
    // Focus on core C of size p (5, 7, 9) with w=1 + B of size m (5..15) with w=0!
    // Objective: minimize sum_{v} max(0, best_lift(v) - 0.499) (count/margin of succeeding pivots!)
    for (auto [p, m] : vector<pair<int,int>>{{5, 6}, {5, 10}, {7, 8}, {7, 14}, {9, 12}}) {
        int n = p + m;
        for (int restart = 0; restart < 30; restart++) {
            vector<uint64_t> out(n, 0);
            vector<int> w(n, 0);
            for (int i = 0; i < p; i++) w[i] = 1;
            // Make C a regular tournament
            for (int i = 0; i < p; i++)
                for (int s = 1; s <= (p - 1) / 2; s++)
                    out[i] |= (1ULL << ((i + s) % p));
            // Each b in B beats (p-1)/2 random vertices of C
            for (int b = p; b < n; b++) {
                vector<int> perm(p);
                iota(perm.begin(), perm.end(), 0);
                shuffle(perm.begin(), perm.end(), rng);
                for (int k = 0; k < (p - 1) / 2; k++) out[b] |= (1ULL << perm[k]);
                for (int k = (p - 1) / 2; k < p; k++) out[perm[k]] |= (1ULL << b);
            }
            for (int i = p; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (rng() & 1) out[i] |= (1ULL << j);
                    else out[j] |= (1ULL << i);

            // Compute number of succeeding pivots as smooth surrogate
            auto score_fn = [&](const vector<uint64_t>& g) -> pair<double, double> {
                uint64_t all = (1ULL << n) - 1;
                vector<double> covD(n);
                for (int u = 0; u < n; u++) {
                    int c = __builtin_popcountll((g[u] | (1ULL << u)) & ((1ULL << p) - 1));
                    covD[u] = (double)c / p;
                }
                double mx = 0.0, sum_excess = 0.0;
                for (int v = 0; v < n; v++) {
                    uint64_t H = all & ~(g[v] | (1ULL << v));
                    if (H == 0) return {1.0, 100.0};
                    int WH = __builtin_popcountll(H & ((1ULL << p) - 1));
                    double bl = 0.0;
                    uint64_t t = H;
                    while (t) {
                        int q = __builtin_ctzll(t); t &= t - 1;
                        uint64_t oq = g[q] & H;
                        uint64_t r2 = (1ULL << q) | oq;
                        uint64_t t2 = oq;
                        while (t2) { int z = __builtin_ctzll(t2); t2 &= t2 - 1; r2 |= (g[z] & H); }
                        if (r2 == H) {
                            int cH = __builtin_popcountll(((1ULL << q) | oq) & ((1ULL << p) - 1));
                            if (2 * cH >= WH && covD[q] > bl) bl = covD[q];
                        }
                    }
                    if (bl > mx) mx = bl;
                    if (bl >= 0.5 - 1e-12) sum_excess += 1.0 + (bl - 0.5);
                }
                return {mx, sum_excess};
            };

            auto [cur_mx, cur_sc] = score_fn(out);
            evals++;
            if (cur_mx < gmin) gmin = cur_mx;
            for (int step = 0; step < 600; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                auto old_out = out;
                if ((out[u] >> v) & 1) { out[u] &= ~(1ULL << v); out[v] |= (1ULL << u); }
                else { out[v] &= ~(1ULL << u); out[u] |= (1ULL << v); }
                auto [nmx, nsc] = score_fn(out);
                evals++;
                if (nmx < gmin) {
                    gmin = nmx;
                    if (gmin < 0.5 - 1e-9) {
                        cout << "!!! EXIST-CL BROKEN on Tournament p=" << p << " m=" << m << " val=" << gmin << "\n";
                        return;
                    }
                }
                double Temp = 0.5 * pow(0.01, step / 600.0);
                if (nsc <= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - nsc) / Temp)) {
                    cur_sc = nsc; cur_mx = nmx;
                } else {
                    out = old_out;
                }
            }
        }
    }
    cout << "[Targeted Exist-CL Tournament SA] evals=" << evals << " min_ExistCL=" << gmin << "\n";
}

int main() {
    probe_min_U();
    sa_exist_cl_tourn();
    return 0;
}
