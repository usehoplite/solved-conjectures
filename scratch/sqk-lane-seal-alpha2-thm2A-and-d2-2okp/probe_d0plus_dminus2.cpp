#include <bits/stdc++.h>
using namespace std;

// Test whether every source-free D_0 with Delta^-(D_0) <= 2 has two disjoint QKs Q1, Q2
// with N^+[Q1] u N^+[Q2] = V(D_0)  <==>  D_0^+ (n = 2*n0, Delta^- <= 2) has 2 disjoint QKs!

static const int MAXN = 16;

struct Digraph {
    int n;
    uint32_t out[MAXN];
    uint32_t in[MAXN];
};

inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0;
    while (s) { int u = __builtin_ctz(s); s &= s - 1; r |= g.out[u]; }
    return r;
}

void enum_qks(const Digraph& g, int idx, uint32_t cur, uint32_t forbid, vector<pair<uint32_t,uint32_t>>& qks) {
    if (idx == g.n) {
        if (cur == 0) return;
        uint32_t r1 = cur | out_mask(g, cur);
        uint32_t r2 = r1 | out_mask(g, r1 & ~cur);
        if (r2 == ((1u << g.n) - 1)) qks.push_back({cur, r1});
        return;
    }
    enum_qks(g, idx + 1, cur, forbid, qks);
    if (!((forbid >> idx) & 1)) {
        enum_qks(g, idx + 1, cur | (1u << idx), forbid | g.out[idx] | g.in[idx] | (1u << idx), qks);
    }
}

// Returns number of disjoint QK pairs (Q1, Q2) whose closed out-neighborhoods cover V(D_0)
int count_covering_disjoint_pairs(const Digraph& g, int* total_qks = nullptr) {
    vector<pair<uint32_t,uint32_t>> qks;
    enum_qks(g, 0, 0, 0, qks);
    if (total_qks) *total_qks = (int)qks.size();
    uint32_t full = (1u << g.n) - 1;
    int cnt = 0;
    int m = qks.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                cnt++;
            }
        }
    }
    return cnt;
}

void print_graph(const string& tag, const Digraph& g, int cp, int tq) {
    cout << tag << " n0=" << g.n << " (D0+ n=" << 2*g.n << ") cov_disj_pairs=" << cp << " total_qks=" << tq << " arcs=[";
    bool first = true;
    for (int i = 0; i < g.n; ++i)
        for (int j = 0; j < g.n; ++j)
            if ((g.out[i] >> j) & 1) { cout << (first ? "" : ",") << "(" << i << "," << j << ")"; first = false; }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(202616777ULL);
    auto t0 = chrono::steady_clock::now();
    int best_cp = 1e9, restarts = 0, evals = 0;
    Digraph best_g{}; int best_tq = 0;

    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 22) {
        restarts++;
        int n = 5 + (restarts % 9); // n0 = 5..13 (D0+ has n = 10..26!)
        Digraph g{}; g.n = n;
        for (int v = 0; v < n; ++v) {
            int u1 = (v + n - 1) % n;
            g.in[v] |= 1u << u1; g.out[u1] |= 1u << v;
            int u2 = (v + n - 2) % n;
            if (rng() % 10 < 8 && u2 != v && u2 != u1) {
                g.in[v] |= 1u << u2; g.out[u2] |= 1u << v;
            }
        }
        int tq = 0;
        int cur = count_covering_disjoint_pairs(g, &tq); evals++;
        if (cur < best_cp) { best_cp = cur; best_g = g; best_tq = tq; }
        if (best_cp == 0) {
            print_graph("FOUND_COUNTEREXAMPLE_D0+", g, cur, tq);
            break;
        }
        for (int step = 0; step < 500; ++step) {
            Digraph ng = g;
            int v = rng() % n;
            int deg = __builtin_popcount(ng.in[v]);
            int op = rng() % 3;
            if (op == 0 && deg == 1) {
                int u = rng() % n;
                if (u == v || ((ng.in[v] >> u) & 1)) continue;
                ng.in[v] |= 1u << u; ng.out[u] |= 1u << v;
            } else if (op == 1 && deg == 2) {
                int u1 = __builtin_ctz(ng.in[v]);
                int u2 = __builtin_ctz(ng.in[v] ^ (1u << u1));
                int rem_u = (rng() & 1) ? u1 : u2;
                ng.in[v] &= ~(1u << rem_u); ng.out[rem_u] &= ~(1u << v);
            } else {
                int u1 = __builtin_ctz(ng.in[v]);
                int rem_u = (deg == 2 && (rng() & 1)) ? __builtin_ctz(ng.in[v] ^ (1u << u1)) : u1;
                int nu = rng() % n;
                if (nu == v || ((ng.in[v] >> nu) & 1)) continue;
                ng.in[v] &= ~(1u << rem_u); ng.out[rem_u] &= ~(1u << v);
                ng.in[v] |= (1u << nu); ng.out[nu] |= (1u << v);
            }
            int ntq = 0;
            int nxt = count_covering_disjoint_pairs(ng, &ntq); evals++;
            double temp = 2.0 * pow(0.05, (double)step / 500.0);
            if (nxt <= cur || exp((double)(cur - nxt) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                g = ng; cur = nxt; tq = ntq;
                if (cur < best_cp) { best_cp = cur; best_g = g; best_tq = tq; }
                if (best_cp == 0) {
                    print_graph("FOUND_COUNTEREXAMPLE_D0+", g, cur, tq);
                    break;
                }
            }
        }
        if (best_cp == 0) break;
    }
    cout << "restarts=" << restarts << " evals=" << evals << " best_cov_disj_pairs=" << best_cp << "\n";
    print_graph("BEST_D0+", best_g, best_cp, best_tq);
    return 0;
}
