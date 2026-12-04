#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 14;
struct Digraph { int n; uint32_t out[MAXN], in[MAXN]; };

inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0; while (s) { int u = __builtin_ctz(s); s &= s-1; r |= g.out[u]; } return r;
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
    if (!((forbid >> idx) & 1))
        enum_qks(g, idx + 1, cur | (1u<<idx), forbid | g.out[idx] | g.in[idx] | (1u<<idx), qks);
}

pair<int,int> check_disj_and_P(const Digraph& g) {
    vector<pair<uint32_t,uint32_t>> qks;
    enum_qks(g, 0, 0, 0, qks);
    uint32_t full = (1u << g.n) - 1;
    int dp = 0, pp = 0, m = qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i].first & qks[j].first) == 0) {
                dp++;
                if ((qks[i].second | qks[j].second) == full) pp++;
            }
    return {dp, pp};
}

int main() {
    mt19937_64 rng(2026167111ULL);
    auto t0 = chrono::steady_clock::now();
    int best_dp = 1e9, best_p = 1e9, evals = 0, restarts = 0;
    Digraph best_pg{}; pair<int,int> best_pr{1e9,1e9};

    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 15) {
        restarts++;
        int n = 6 + (restarts % 7); // 6..12
        int k = 2 + (rng() % (n - 3));
        Digraph g{}; g.n = n;
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j)
                if (rng() % 2) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
        for (int i = k; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rng() % 2) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
        for (int i = 0; i < k; ++i)
            for (int j = k; j < n; ++j) {
                if (rng() % 3 == 0) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
                if (rng() % 3 == 0) { g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
            }
        bool sf = true;
        for (int v = 0; v < n; ++v) if (g.in[v] == 0) sf = false;
        if (!sf) continue;
        auto cur = check_disj_and_P(g); evals++;
        if (cur.first < best_dp) best_dp = cur.first;
        if (cur.second < best_p) { best_p = cur.second; best_pg = g; best_pr = cur; }
        if (best_p == 0) break;

        for (int step = 0; step < 500; ++step) {
            Digraph ng = g;
            int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
            // Respect 2-acyclic: inside [0..k-1] only u<v, inside [k..n-1] only u<v
            bool same_part = ((u < k) == (v < k));
            if (same_part && u > v) swap(u, v);
            // toggle arc u -> v
            if ((ng.out[u] >> v) & 1) {
                if (__builtin_popcount(ng.in[v]) <= 1) continue;
                ng.out[u] &= ~(1u<<v); ng.in[v] &= ~(1u<<u);
            } else {
                ng.out[u] |= (1u<<v); ng.in[v] |= (1u<<u);
            }
            auto nxt = check_disj_and_P(ng); evals++;
            if (nxt.second <= cur.second || (rng() % 12 == 0 && nxt.second <= cur.second + 2)) {
                g = ng; cur = nxt;
                if (cur.first < best_dp) best_dp = cur.first;
                if (cur.second < best_p) { best_p = cur.second; best_pg = g; best_pr = cur; }
                if (best_p == 0) break;
            }
        }
        if (best_p == 0) break;
    }
    cout << "[SA 2-acyclic SF] restarts=" << restarts << " evals=" << evals
         << " min_disj=" << best_dp << " min_P=" << best_p << "\n";
    cout << "BEST_P n=" << best_pg.n << " disj=" << best_pr.first << " P=" << best_pr.second << " arcs=[";
    bool first = true;
    for (int i = 0; i < best_pg.n; ++i)
        for (int j = 0; j < best_pg.n; ++j)
            if ((best_pg.out[i] >> j) & 1) { cout << (first ? "" : ",") << "(" << i << "," << j << ")"; first = false; }
    cout << "]\n";
    return 0;
}
