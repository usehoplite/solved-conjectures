#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;
static constexpr int MAXN = 24;

struct Digraph {
    int n;
    uint32_t out[MAXN], in[MAXN];
    Digraph(int n_ = 0) : n(n_) { for (int i = 0; i < MAXN; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void remove_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    inline uint32_t all_mask() const { return (1u << n) - 1u; }
    bool is_source_free() const { for (int i = 0; i < n; ++i) if (in[i] == 0) return false; return true; }
    inline uint32_t out_set(uint32_t S) const {
        uint32_t r = 0;
        while (S) { int u = __builtin_ctz(S); S &= S - 1; r |= out[u]; }
        return r;
    }
    inline uint32_t reach2_v(int v) const {
        return (1u << v) | out[v] | out_set(out[v]);
    }
    // Pure excess: 2 - |X(v)| + |U(v)| = 1 - |N+(v) U N-(v)| + |U(v)|
    // Note: U(v) = {u in V \ X(v) : N^-(u) subseteq N^-(v) \ N^+[v]} (since u notin reach2(v) iff N^-(u) cap N^+[v] = empty!)
    int pure_delta(int v) const {
        uint32_t X = (1u << v) | out[v] | in[v];
        uint32_t Sminus = in[v] & ~((1u << v) | out[v]);
        uint32_t J = all_mask() & ~X;
        int u_cnt = 0;
        uint32_t m = J;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((in[u] & ~Sminus) == 0) u_cnt++;
        }
        return 2 - __builtin_popcount(X) + u_cnt;
    }
    // Even weaker: U_weak(v) = {u != v : N^-(u) subseteq N^-(v)}
    int weak_dom_delta(int v) const {
        uint32_t X = (1u << v) | out[v] | in[v];
        int cnt = 0;
        for (int u = 0; u < n; ++u) if (u != v && (in[u] & ~in[v]) == 0) cnt++;
        return 2 - __builtin_popcount(X) + cnt;
    }
    string to_edge_string() const {
        string s = "[";
        bool first = true;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (has_arc(u, v)) { if (!first) s += ","; first = false; s += "(" + to_string(u) + "," + to_string(v) + ")"; }
        return s + "]";
    }
};

void search_pure(int n, bool oriented, bool use_weak, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    uniform_real_distribution<double> U01(0.0, 1.0);
    int best_min = -999;
    Digraph best_D(n);

    auto eval = [&](const Digraph& D) -> pair<int, int> {
        int mn = 999, sum_pos = 0;
        for (int v = 0; v < n; ++v) {
            int d = use_weak ? D.weak_dom_delta(v) : D.pure_delta(v);
            mn = min(mn, d);
            sum_pos += min(d, 2);
        }
        return {mn, sum_pos};
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j && U01(rng) < 0.2) {
                    if (!oriented || !D.has_arc(j, i)) D.add_arc(i, j);
                }
        auto [cm, cs] = eval(D);
        int cur = cm * 100 + cs;
        if (cm > best_min) { best_min = cm; best_D = D; }

        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            Digraph nxt = D;
            if (oriented) {
                int ch = rng() % 3;
                nxt.remove_arc(u, v); nxt.remove_arc(v, u);
                if (ch == 1) nxt.add_arc(u, v);
                else if (ch == 2) nxt.add_arc(v, u);
            } else {
                if (nxt.has_arc(u, v)) nxt.remove_arc(u, v);
                else nxt.add_arc(u, v);
            }
            if (!nxt.is_source_free()) continue;
            auto [nm, ns_sum] = eval(nxt);
            int ns = nm * 100 + ns_sum;
            double temp = max(1.0, 40.0 * (1.0 - (double)st / steps));
            if (ns >= cur || U01(rng) < exp((ns - cur) / temp)) {
                D = nxt; cur = ns;
                if (nm > best_min) { best_min = nm; best_D = D; }
            }
        }
    }
    cout << (use_weak ? "WEAK_DOM" : "PURE_U  ") << " n=" << setw(2) << n << (oriented ? " ori" : " gen")
         << " max(min_v delta)=" << setw(3) << best_min << "\n";
    if (best_min > 0) {
        cout << "  WITNESS: " << best_D.to_edge_string() << "\n";
    }
}

int main() {
    for (int n : {6, 8, 10, 12, 14, 16, 18}) {
        search_pure(n, true, false, 60, 2000, 100 + n);
    }
    for (int n : {6, 8, 10, 12, 14}) {
        search_pure(n, false, false, 60, 2000, 200 + n);
    }
    return 0;
}
