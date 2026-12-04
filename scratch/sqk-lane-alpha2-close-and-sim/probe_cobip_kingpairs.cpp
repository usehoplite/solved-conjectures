#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

double solve_game_val(int m, int k, const vector<vector<uint8_t>>& A) {
    if (k == 0) return 0.0;
    int R = k, C = m;
    vector<double> T((R + 1) * (C + 1), 0.0);
    for (int j = 0; j < R; ++j) {
        for (int i = 0; i < C; ++i) T[j * (C + 1) + i] = A[i][j];
        T[j * (C + 1) + C] = 1.0;
    }
    for (int i = 0; i < C; ++i) T[R * (C + 1) + i] = -1.0;
    vector<int> B(R), N(C);
    iota(N.begin(), N.end(), 0);
    iota(B.begin(), B.end(), C);
    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r * (C + 1) + c];
        for (int i = 0; i <= R; ++i) {
            if (i == r) continue;
            double f = T[i * (C + 1) + c] * inv;
            if (fabs(f) < 1e-14) continue;
            for (int j = 0; j <= C; ++j) if (j != c) T[i * (C + 1) + j] -= f * T[r * (C + 1) + j];
            T[i * (C + 1) + c] = -f;
        }
        for (int j = 0; j <= C; ++j) if (j != c) T[r * (C + 1) + j] *= inv;
        T[r * (C + 1) + c] = inv;
        swap(B[r], N[c]);
    };
    const double EPS = 1e-10;
    for (int iter = 0; iter < 5000; ++iter) {
        int c = -1; double best = -EPS;
        for (int j = 0; j < C; ++j) if (T[R * (C + 1) + j] < best) { best = T[R * (C + 1) + j]; c = j; }
        if (c == -1) break;
        int r = -1; double br = 1e100;
        for (int i = 0; i < R; ++i) {
            double a = T[i * (C + 1) + c];
            if (a > EPS) {
                double ratio = T[i * (C + 1) + C] / a;
                if (ratio < br - 1e-12 || (fabs(ratio - br) <= 1e-12 && (r == -1 || B[i] < B[r]))) { br = ratio; r = i; }
            }
        }
        if (r == -1) return 0.0;
        pivot(r, c);
    }
    double opt = T[R * (C + 1) + C];
    return (opt > 1e-12) ? (1.0 / opt) : 1.0;
}

int main() {
    mt19937_64 rng(20261204444ULL);
    double min_kp = 1.0;
    int fails_kp = 0, tested = 0;
    for (int n : {6, 8, 10, 12}) {
        int a = n / 2;
        uint32_t m1 = (1u << a) - 1u;
        uint32_t m2 = ((1u << n) - 1u) ^ m1;
        uint32_t all = (1u << n) - 1u;
        for (int trial = 0; trial < 3000; ++trial) {
            bool digons = (trial % 2 == 1);
            uint32_t out[16] = {}, in[16] = {};
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    bool same = (i < a && j < a) || (i >= a && j >= a);
                    int r = rng() % (same ? (digons ? 3 : 2) : (digons ? 5 : 4));
                    if (r == 0) { out[i] |= 1u << j; in[j] |= 1u << i; }
                    else if (r == 1) { out[j] |= 1u << i; in[i] |= 1u << j; }
                    else if (r == 2 && digons) {
                        out[i] |= 1u << j; in[j] |= 1u << i;
                        out[j] |= 1u << i; in[i] |= 1u << j;
                    }
                }
            }
            uint32_t npp[16], npp1[16], npp2[16];
            for (int i = 0; i < n; ++i) {
                uint32_t r = out[i] | (1u << i), o = out[i];
                while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
                npp[i] = r;
                if (i < a) {
                    uint32_t r1 = (out[i] & m1) | (1u << i), o1 = out[i] & m1;
                    while (o1) { int v = __builtin_ctz(o1); o1 &= o1 - 1; r1 |= (out[v] & m1); }
                    npp1[i] = r1;
                } else {
                    uint32_t r2 = (out[i] & m2) | (1u << i), o2 = out[i] & m2;
                    while (o2) { int v = __builtin_ctz(o2); o2 &= o2 - 1; r2 |= (out[v] & m2); }
                    npp2[i] = r2;
                }
            }
            vector<uint32_t> qks;
            for (int i = 0; i < n; ++i) if (npp[i] == all) qks.push_back(1u << i);
            for (int i = 0; i < a; ++i) if (npp1[i] == m1) {
                for (int j = a; j < n; ++j) if (npp2[j] == m2) {
                    if (!(((out[i] | in[i]) >> j) & 1u)) qks.push_back((1u << i) | (1u << j));
                }
            }
            vector<vector<uint8_t>> A(n, vector<uint8_t>(qks.size(), 0));
            for (size_t j = 0; j < qks.size(); ++j) {
                uint32_t cov = qks[j], q = qks[j];
                while (q) { int u = __builtin_ctz(q); q &= q - 1; cov |= out[u]; }
                for (int i = 0; i < n; ++i) A[i][j] = (cov >> i) & 1u;
            }
            double val = solve_game_val(n, (int)qks.size(), A);
            tested++;
            if (val < min_kp) min_kp = val;
            if (val < 0.5 - 1e-9) fails_kp++;
        }
    }
    cout << "Co-bipartite King-Pair sub-family: tested=" << tested
         << " fails(<1/2)=" << fails_kp << " min=" << fixed << setprecision(6) << min_kp << "\n";
    return 0;
}
