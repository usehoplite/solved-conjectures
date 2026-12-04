#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_mask;
    vector<uint64_t> undir_mask;
    vector<long long> w;
};

long long weight_of(const Digraph &H, uint64_t M) {
    long long s = 0;
    for (int i = 0; i < H.n; i++) if ((M >> i) & 1) s += H.w[i];
    return s;
}

uint64_t N1(const Digraph &H, uint64_t S) {
    uint64_t C = S;
    for (int i = 0; i < H.n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    return C;
}

uint64_t N2(const Digraph &H, uint64_t S) {
    uint64_t C = N1(H, S);
    uint64_t R = C;
    for (int i = 0; i < H.n; i++) if ((C >> i) & 1) R |= H.out_mask[i];
    return R;
}

// Q1: On co-bipartite V = K1 u K2, does there ALWAYS exist an IS S with
// m(N^+[S] cap K1) >= m(K1)/2 AND m(N^+[S] cap K2) >= m(K2)/2?
void test_cobip_half_half(mt19937_64 &rng) {
    cout << "=== Q1: Co-bipartite half-half IS test ===\n";
    int fails = 0, trials = 30000;
    for (int t = 0; t < trials; t++) {
        int n1 = 2 + rng() % 6;
        int n2 = 2 + rng() % 6;
        int n = n1 + n2;
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        for (int i = 0; i < n1; i++)
            for (int j = i + 1; j < n1; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }
        for (int i = n1; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }
        double p = uniform_real_distribution<double>(0.2, 1.0)(rng);
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++)
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n; i++) H.w[i] = 1 + rng() % 100;
        uint64_t K1 = (1ULL << n1) - 1;
        uint64_t K2 = ((1ULL << n) - 1) ^ K1;
        long long w1 = weight_of(H, K1), w2 = weight_of(H, K2);

        bool ok = false;
        for (int i = 0; i < n && !ok; i++) {
            uint64_t C = N1(H, 1ULL << i);
            if (2 * weight_of(H, C & K1) >= w1 && 2 * weight_of(H, C & K2) >= w2) ok = true;
            for (int j = i + 1; j < n && !ok; j++) if (!((H.undir_mask[i] >> j) & 1)) {
                uint64_t C2 = N1(H, (1ULL << i) | (1ULL << j));
                if (2 * weight_of(H, C2 & K1) >= w1 && 2 * weight_of(H, C2 & K2) >= w2) ok = true;
            }
        }
        if (!ok) fails++;
    }
    cout << "Trials: " << trials << ", half-half IS fails: " << fails << "\n";
}

// Q2: On cograph join H = D1 bowtie ... bowtie Dk, test if max_{Q in U_i QK(D_i)} m(N^+_H[Q]) >= m(V)/2 ALWAYS!
// And inspect cases where best_part_Q is NOT an H-QK!
void enum_QKs(const Digraph &H, uint64_t sub, vector<uint64_t> &out) {
    vector<int> verts;
    for (int i = 0; i < H.n; i++) if ((sub >> i) & 1) verts.push_back(i);
    int k = verts.size();
    function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t S, uint64_t forb) {
        if (idx == k) {
            uint64_t C = S;
            for (int i : verts) if ((S >> i) & 1) C |= (H.out_mask[i] & sub);
            uint64_t R = C;
            for (int i : verts) if ((C >> i) & 1) R |= (H.out_mask[i] & sub);
            if (R == sub) out.push_back(S);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, S, forb);
        if (!((forb >> v) & 1)) dfs(idx + 1, S | (1ULL << v), forb | H.undir_mask[v]);
    };
    dfs(0, 0, 0);
}

void test_cograph_best_part_Q(mt19937_64 &rng) {
    cout << "\n=== Q2: SA on max_{Q in U_i QK(D_i)} m(N^+_H[Q]) vs m(V)/2 ===\n";
    int part_qk_below_half = 0;
    int non_hqk_printed = 0;
    double min_ratio = 2.0;

    for (int r = 0; r < 500; r++) {
        // 2-way or 3-way join of disjoint unions
        int k = 2 + (r % 2);
        int n = 6 + (r % 5); // 6..10
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        vector<uint64_t> parts(k, 0);
        for (int i = 0; i < n; i++) parts[(i < k) ? i : (rng() % k)] |= (1ULL << i);
        // Within each part, split into 2 components (disjoint union of cliques)
        for (int p = 0; p < k; p++) {
            vector<int> v;
            for (int i = 0; i < n; i++) if ((parts[p] >> i) & 1) v.push_back(i);
            int split = v.size() / 2;
            for (size_t a = 0; a < v.size(); a++)
                for (size_t b = a + 1; b < v.size(); b++)
                    if ((int)a < split == (int)b < split) {
                        H.undir_mask[v[a]] |= (1ULL << v[b]); H.undir_mask[v[b]] |= (1ULL << v[a]);
                        if (rng() & 1) H.out_mask[v[a]] |= (1ULL << v[b]); else H.out_mask[v[b]] |= (1ULL << v[a]);
                    }
        }
        // Join between parts
        for (int p1 = 0; p1 < k; p1++)
            for (int p2 = p1 + 1; p2 < k; p2++)
                for (int u = 0; u < n; u++) if ((parts[p1] >> u) & 1)
                    for (int v = 0; v < n; v++) if ((parts[p2] >> v) & 1) {
                        H.undir_mask[u] |= (1ULL << v); H.undir_mask[v] |= (1ULL << u);
                        if (rng() & 1) H.out_mask[u] |= (1ULL << v); else H.out_mask[v] |= (1ULL << u);
                    }
        for (int i = 0; i < n; i++) H.w[i] = 1 + rng() % 100;

        auto eval = [&](const Digraph &D) -> tuple<double, uint64_t, bool> {
            long long wV = 0; for (auto x : D.w) wV += x;
            uint64_t bestQ = 0; long long bestC = -1; int bestS = -1;
            for (int p = 0; p < k; p++) {
                vector<uint64_t> qks;
                enum_QKs(D, parts[p], qks);
                for (uint64_t Q : qks) {
                    uint64_t C = N1(D, Q);
                    long long cw = weight_of(D, C);
                    int cs = __builtin_popcountll(C);
                    if (cw > bestC || (cw == bestC && cs > bestS)) { bestC = cw; bestS = cs; bestQ = Q; }
                }
            }
            bool is_hqk = (N2(D, bestQ) == ((1ULL << D.n) - 1));
            return {(double)bestC / (double)wV, bestQ, is_hqk};
        };

        auto [cur_rat, cur_q, cur_hqk] = eval(H);
        for (int step = 0; step < 150; step++) {
            if (cur_rat < min_ratio) min_ratio = cur_rat;
            if (cur_rat < 0.5 - 1e-12) {
                part_qk_below_half++;
                if (part_qk_below_half <= 3) {
                    cout << "  !!! FOUND part-QK max_cov < m(V)/2! ratio=" << cur_rat << " n=" << n << " k=" << k << "\n";
                }
                break;
            }
            if (!cur_hqk && non_hqk_printed < 3) {
                non_hqk_printed++;
                uint64_t Z = ((1ULL << n) - 1) & ~N2(H, cur_q);
                cout << "  Non-H-QK best_part_Q: n=" << n << " k=" << k << " ratio=" << cur_rat
                     << " |Z|=" << __builtin_popcountll(Z) << "\n";
            }
            Digraph H2 = H;
            if (rng() % 2 == 0) {
                int u = rng() % n, v = rng() % n;
                if (u != v && ((H2.undir_mask[u] >> v) & 1)) {
                    if ((H2.out_mask[u] >> v) & 1) { H2.out_mask[u] &= ~(1ULL << v); H2.out_mask[v] |= (1ULL << u); }
                    else { H2.out_mask[v] &= ~(1ULL << u); H2.out_mask[u] |= (1ULL << v); }
                }
            } else {
                int u = rng() % n;
                H2.w[u] = max(1LL, H2.w[u] + (long long)(rng() % 41) - 20);
            }
            auto [nr, nq, nh] = eval(H2);
            if (nr <= cur_rat) { H = H2; cur_rat = nr; cur_q = nq; cur_hqk = nh; }
        }
    }
    cout << "SA finished: min_ratio(best_part_Q)=" << min_ratio
         << ", part_qk_below_half=" << part_qk_below_half << "\n";
}

int main() {
    mt19937_64 rng(5555555ULL);
    test_cobip_half_half(rng);
    test_cograph_best_part_Q(rng);
    return 0;
}
