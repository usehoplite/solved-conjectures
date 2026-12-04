#include <bits/stdc++.h>
using namespace std;

// Search for source-free digraph H on n vertices and an independent set S (or dist>=d set S)
// such that NO QK Q of H 1-dominates S (i.e. for every QK Q, S is NOT a subset of Q U N^+(Q)).
// If found, attaching k = n+1 out-leaves to each s in S gives a source-free digraph
// where EVERY QK violates Hd3 (and if dist_undir(S) >= d, violates Hd(d+1))!

struct Digraph {
    int n;
    vector<uint32_t> out, inn;
};

bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (D.inn[i] == 0) return false;
    return true;
}

bool is_sc(const Digraph &D) {
    uint32_t all = (1u << D.n) - 1;
    for (int dir = 0; dir < 2; dir++) {
        const auto &adj = (dir == 0 ? D.out : D.inn);
        uint32_t vis = 1, q = 1;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = adj[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != all) return false;
    }
    return true;
}

vector<uint32_t> get_qks(const Digraph &D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> r1(n), r2(n), adj(n);
    for (int i = 0; i < n; i++) {
        r1[i] = (1u << i) | D.out[i];
        uint32_t r = r1[i], o = D.out[i];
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
        if (cov == all) {
            qks.push_back(cur);
        }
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

// Check if there exists a set S with pairwise undir dist >= min_d
// such that NO QK 1-dominates S.
uint32_t find_bad_S(const Digraph &D, const vector<uint32_t> &qks, int min_d) {
    int n = D.n;
    // Compute conflict mask for pairwise undir dist < min_d
    vector<uint32_t> undir(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    vector<uint32_t> conflict(n, 0);
    for (int i = 0; i < n; i++) {
        uint32_t vis = (1u << i), frontier = (1u << i);
        for (int step = 0; step < min_d - 1; step++) {
            uint32_t nf = 0, t = frontier;
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                nf |= undir[u];
            }
            nf &= ~vis;
            vis |= nf;
            frontier = nf;
        }
        conflict[i] = vis; // includes i
    }
    // Precompute dom1 for each QK
    vector<uint32_t> dom1;
    dom1.reserve(qks.size());
    for (uint32_t q : qks) {
        uint32_t d1 = q, t = q;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            d1 |= D.out[u];
        }
        dom1.push_back(d1);
    }
    // We want a set S (independent wrt conflict) such that for all i, (S & ~dom1[i]) != 0.
    // Note: adding vertices to S only helps, so we only need to check MAXIMAL conflict-independent sets!
    uint32_t ans = 0;
    auto dfs = [&](auto &self, int v, uint32_t cur, uint32_t avail) -> void {
        if (ans) return;
        if (avail == 0) {
            bool ok = true;
            for (uint32_t d1 : dom1) {
                if ((cur & d1) == cur) { ok = false; break; }
            }
            if (ok) ans = cur;
            return;
        }
        // Branch on maximal independent sets (Bron-Kerbosch style or simple)
        uint32_t rem = avail & (~((1u << v) - 1));
        if (!rem) {
            bool ok = true;
            for (uint32_t d1 : dom1) {
                if ((cur & d1) == cur) { ok = false; break; }
            }
            if (ok) ans = cur;
            return;
        }
        int u = __builtin_ctz(rem);
        self(self, u + 1, cur | (1u << u), avail & ~conflict[u]);
        self(self, u + 1, cur, avail & ~(1u << u));
    };
    dfs(dfs, 0, 0, (1u << n) - 1);
    return ans;
}

int main() {
    mt19937 rng(42);
    for (int min_d : {2, 3, 4}) {
        cout << "=== Searching for (H, S) with pairwise undir dist(S) >= " << min_d << " ===" << endl;
        bool found = false;
        for (int n = 4; n <= 11 && !found; n++) {
            int trials = (n <= 8 ? 50000 : 20000);
            for (int t = 0; t < trials && !found; t++) {
                Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
                double p = 0.15 + 0.35 * (t % 5) / 4.0;
                bool oriented = (t % 2 == 0);
                for (int u = 0; u < n; u++) {
                    for (int v = u + 1; v < n; v++) {
                        if (oriented) {
                            double r = uniform_real_distribution<double>(0, 1)(rng);
                            if (r < p / 2) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; }
                            else if (r < p) { D.out[v] |= 1u << u; D.inn[u] |= 1u << v; }
                        } else {
                            if (uniform_real_distribution<double>(0, 1)(rng) < p) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; }
                            if (uniform_real_distribution<double>(0, 1)(rng) < p) { D.out[v] |= 1u << u; D.inn[u] |= 1u << v; }
                        }
                    }
                }
                if (!is_sf(D)) continue;
                auto qks = get_qks(D);
                if (qks.empty()) continue;
                uint32_t S = find_bad_S(D, qks, min_d);
                if (S) {
                    cout << "FOUND! min_d=" << min_d << " n=" << n
                         << " sc=" << is_sc(D) << " #qks=" << qks.size()
                         << " |S|=" << __builtin_popcount(S) << " S_mask=" << S << "\n";
                    cout << "out masks: [";
                    for (int i = 0; i < n; i++) cout << D.out[i] << (i + 1 < n ? "," : "");
                    cout << "]\n";
                    found = true;
                }
            }
        }
        if (!found) cout << "Not found by random search for min_d=" << min_d << "\n";
    }
    return 0;
}
