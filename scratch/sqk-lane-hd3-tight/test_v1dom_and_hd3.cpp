#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, inn;
};

bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (D.inn[i] == 0) return false;
    return true;
}

vector<uint32_t> get_qks(const Digraph &D, int limit = 25000) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> r2(n), adj(n);
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | D.out[i], o = D.out[i];
        while (o) {
            int j = __builtin_ctz(o);
            o &= o - 1;
            r |= D.out[j];
        }
        r2[i] = r;
        adj[i] = (1u << i) | D.out[i] | D.inn[i];
    }
    vector<uint32_t> qks;
    auto dfs = [&](auto &self, int v, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if ((int)qks.size() >= limit) return;
        if (cov == all) qks.push_back(cur);
        if (v >= n) return;
        uint32_t rem = avail & (~((1u << v) - 1));
        if (cov != all) {
            uint32_t mc = cov, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                mc |= r2[u];
            }
            if (mc != all) return;
        }
        if (!rem) return;
        int u = __builtin_ctz(rem);
        self(self, u + 1, cur | (1u << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1u << u));
    };
    dfs(dfs, 0, 0, 0, all);
    return qks;
}

int max_matching(int n, uint32_t left_mask, uint32_t right_mask, const vector<uint32_t> &adj) {
    int mr[32];
    memset(mr, -1, sizeof(mr));
    auto aug = [&](auto &self, int u, uint32_t &vis) -> bool {
        uint32_t cand = adj[u] & right_mask & ~vis;
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            vis |= (1u << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) {
                mr[v] = u;
                return true;
            }
        }
        return false;
    };
    int m = 0;
    uint32_t lm = left_mask;
    while (lm) {
        int u = __builtin_ctz(lm);
        lm &= lm - 1;
        uint32_t vis = 0;
        if (aug(aug, u, vis)) m++;
    }
    return m;
}

Digraph random_sf(int n, double p, bool oriented, mt19937 &rng) {
    Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
    uniform_real_distribution<double> U(0, 1);
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (oriented) {
                double r = U(rng);
                if (r < p / 2) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; }
                else if (r < p) { D.out[v] |= 1u << u; D.inn[u] |= 1u << v; }
            } else {
                if (U(rng) < p) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; }
                if (U(rng) < p) { D.out[v] |= 1u << u; D.inn[u] |= 1u << v; }
            }
        }
    }
    for (int v = 0; v < n; v++) {
        if (D.inn[v] == 0) {
            int u = rng() % n;
            while (u == v) u = rng() % n;
            if (oriented && ((D.out[v] >> u) & 1)) {
                D.out[v] &= ~(1u << u); D.inn[u] &= ~(1u << v);
            }
            D.out[u] |= 1u << v; D.inn[v] |= 1u << u;
        }
    }
    return D;
}

void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " out=[";
    for (int i = 0; i < D.n; i++) cout << D.out[i] << (i + 1 < D.n ? "," : "");
    cout << "]\n";
}

// Test 1: Vertex 1-Domination SQK:
// For a digraph D of order m, compute max_{v in V} min_{Q in QK(D), v in Q U N+(Q)} |Q|.
// Does it EVER exceed floor(m/2)?
int max_v1dom_size(const Digraph &D, int &worst_v) {
    auto qks = get_qks(D, 15000);
    if (qks.empty() || (int)qks.size() >= 15000) return -1;
    int m = D.n;
    vector<int> best(m, 999);
    for (uint32_t q : qks) {
        int sz = __builtin_popcount(q);
        uint32_t d1 = q, t = q;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            d1 |= D.out[u];
        }
        uint32_t c = d1;
        while (c) {
            int v = __builtin_ctz(c);
            c &= c - 1;
            if (sz < best[v]) best[v] = sz;
        }
    }
    int mx = 0; worst_v = 0;
    for (int v = 0; v < m; v++) {
        if (best[v] > mx) { mx = best[v]; worst_v = v; }
    }
    return mx;
}

// Test 2: Weighted Hd3 core test on H:
// Check if for a digraph H, there exists a subset of vertices S (possibly non-independent)
// where we attach k leaves to each v in S, such that EVERY QK of H+leaves fails Hd3!
// Equivalent to: for EVERY QK Q of H, letting U_S(Q) = S \ (Q U N+(Q)),
// there exists B subset U_S(Q) with |N_H(B) cap (S \ U_S(Q))| < |B|!
// Wait: we check if ANY S subset V(H) has this property!
bool check_any_S_breaks_Hd3(const Digraph &H, uint32_t &badS) {
    auto qks = get_qks(H, 10000);
    if (qks.empty() || (int)qks.size() >= 10000) return false;
    int n = H.n;
    vector<uint32_t> undir(n);
    for (int i = 0; i < n; i++) undir[i] = H.out[i] | H.inn[i];
    vector<uint32_t> dom1;
    dom1.reserve(qks.size());
    for (uint32_t q : qks) {
        uint32_t d1 = q, t = q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; d1 |= H.out[u]; }
        dom1.push_back(d1);
    }
    // Try S = V(H) first, and also subsets if n <= 10
    uint32_t all = (1u << n) - 1;
    int limit_S = (n <= 10 ? (1 << n) : 1);
    for (uint32_t S = (limit_S == 1 ? all : 1); S <= all; S++) {
        if (limit_S == 1 && S != all) continue;
        bool all_qks_fail = true;
        for (uint32_t d1 : dom1) {
            uint32_t U = S & ~d1;
            if (U == 0) { all_qks_fail = false; break; }
            int szU = __builtin_popcount(U);
            int mm = max_matching(n, U, S & d1, undir);
            if (mm == szU) { all_qks_fail = false; break; }
        }
        if (all_qks_fail) {
            badS = S;
            return true;
        }
    }
    return false;
}

int main() {
    mt19937 rng(98765);

    cout << "=== TEST 1: Vertex 1-Domination SQK (m=3..11) ===" << endl;
    for (int m = 3; m <= 11; m++) {
        int best_mx = 0;
        Digraph bestD; int best_v = -1;
        for (int restart = 0; restart < 40; restart++) {
            Digraph D = random_sf(m, 0.12 + 0.1 * (restart % 4), restart % 2 == 0, rng);
            int wv = 0;
            int cur = max_v1dom_size(D, wv);
            if (cur < 0) continue;
            for (int step = 0; step < 500; step++) {
                Digraph D2 = D;
                int u = rng() % m, v = rng() % m;
                if (u == v) continue;
                if ((D2.out[u] >> v) & 1) {
                    D2.out[u] &= ~(1u << v); D2.inn[v] &= ~(1u << u);
                } else {
                    D2.out[u] |= (1u << v); D2.inn[v] |= (1u << u);
                }
                if (!is_sf(D2)) continue;
                int wv2 = 0;
                int r2 = max_v1dom_size(D2, wv2);
                if (r2 < 0) continue;
                if (r2 > best_mx) { best_mx = r2; bestD = D2; best_v = wv2; }
                if (r2 >= cur || (rng() % 100 < 10)) { D = D2; cur = r2; }
            }
        }
        cout << "  m=" << m << " (floor(m/2)=" << (m/2) << "): max_v1dom=" << best_mx;
        if (best_mx > m / 2) {
            cout << "  <=== EXCEEDS floor(m/2)!! v=" << best_v << " ";
            print_digraph(bestD);
        } else {
            cout << endl;
        }
    }

    cout << "\n=== TEST 2: Subset-S Leaf-Attachment Hd3 Refutation Search (n=4..9) ===" << endl;
    bool found_S = false;
    for (int n = 4; n <= 9 && !found_S; n++) {
        int trials = (n <= 7 ? 30000 : 10000);
        for (int t = 0; t < trials && !found_S; t++) {
            Digraph H = random_sf(n, 0.15 + 0.35 * (t % 5) / 4.0, t % 2 == 0, rng);
            uint32_t badS = 0;
            if (check_any_S_breaks_Hd3(H, badS)) {
                cout << "  [!!!] FOUND (H, S) BREAKING Hd3 AT n=" << n << " S=" << badS << "!\n  ";
                print_digraph(H);
                found_S = true;
            }
        }
        if (!found_S) cout << "  n=" << n << ": 0 found in " << trials << " trials" << endl;
    }
    return 0;
}
