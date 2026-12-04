#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

// Count how many 2-partitions of [0..n-1] (with 0 in A1) are 2-acyclic!
// 0 means NON-2-ACYCLIC!
int count_2acyc_parts(const Digraph& D) {
    int n = D.n, cnt = 0;
    uint32_t full = (1u << n) - 1;
    uint32_t half = 1u << (n - 1);
    for (uint32_t s = 0; s < half; ++s) {
        uint32_t a1 = (s << 1) | 1u;
        if (is_acyclic(D, a1) && is_acyclic(D, full & ~a1)) cnt++;
    }
    return cnt;
}

bool is_sc(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    auto reach = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = adj[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == full;
    };
    return reach(D.out) && reach(D.in);
}

bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; if (D.out[u] & S) return false; }
    return true;
}

uint32_t Nplus_closed(const Digraph& D, uint32_t S) {
    uint32_t res = S, m = S;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= D.out[u]; }
    return res;
}

bool is_qk(const Digraph& D, uint32_t S) {
    if (!is_indep(D, S)) return false;
    uint32_t full = (1u << D.n) - 1;
    return Nplus_closed(D, Nplus_closed(D, S)) == full;
}

int count_2covers(const Digraph& D) {
    vector<uint32_t> qks;
    uint32_t full = (1u << D.n) - 1;
    function<void(uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t avail) {
        if (is_qk(D, chosen)) qks.push_back(chosen);
        uint32_t cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur); cur &= cur - 1;
            uint32_t forb = (1u << u) | D.out[u] | D.in[u];
            dfs(chosen | (1u << u), cur & ~forb);
        }
    };
    dfs(0, full);
    int cnt = 0;
    for (int i = 0; i < (int)qks.size(); ++i) {
        uint32_t c1 = Nplus_closed(D, qks[i]);
        for (int j = i + 1; j < (int)qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0 && (c1 | Nplus_closed(D, qks[j])) == full) cnt++;
    }
    return cnt;
}

// SA to minimize count_2acyc_parts(D) among oriented SC Delta^-<=3 on n=8 with delta^-,delta^+>=2 and NOT 3-regular!
int main() {
    mt19937 rng(2026);
    for (int target_arcs : {24, 23, 22, 21}) {
        int best_parts = 1e9;
        int found_zero = 0;
        for (int trial = 0; trial < 80; ++trial) {
            // Start with random valid graph
            Digraph D(8);
            vector<int> indeg(8, 3);
            for (int k = 0; k < 24 - target_arcs; ++k) indeg[k] = 2;
            bool init_ok = false;
            for (int tries = 0; tries < 500 && !init_ok; ++tries) {
                D = Digraph(8);
                bool ok = true;
                for (int v = 0; v < 8 && ok; ++v) {
                    vector<int> cands;
                    for (int u = 0; u < 8; ++u) if (u != v && !D.has_arc(v, u)) cands.push_back(u);
                    if ((int)cands.size() < indeg[v]) { ok = false; break; }
                    shuffle(cands.begin(), cands.end(), rng);
                    for (int i = 0; i < indeg[v]; ++i) D.add_arc(cands[i], v);
                }
                if (!ok) continue;
                int min_dp = 10, max_dp = 0, min_dm = 10;
                for (int v = 0; v < 8; ++v) {
                    min_dp = min(min_dp, __builtin_popcount(D.out[v]));
                    max_dp = max(max_dp, __builtin_popcount(D.out[v]));
                    min_dm = min(min_dm, __builtin_popcount(D.in[v]));
                }
                if (min_dp >= 2 && min_dm >= 2 && !(min_dp == 3 && max_dp == 3 && min_dm == 3) && is_sc(D))
                    init_ok = true;
            }
            if (!init_ok) continue;
            int cur = count_2acyc_parts(D);
            for (int step = 0; step < 600 && cur > 0; ++step) {
                // Move: pick a vertex v, replace one in-neighbor u1 -> v by u2 -> v (maintaining oriented, Delta^-<=3)
                int v = rng() % 8;
                vector<int> ins, non_ins;
                for (int u = 0; u < 8; ++u) {
                    if (u == v) continue;
                    if (D.has_arc(u, v)) ins.push_back(u);
                    else if (!D.has_arc(v, u)) non_ins.push_back(u);
                }
                if (ins.empty() || non_ins.empty()) continue;
                int u1 = ins[rng() % ins.size()];
                int u2 = non_ins[rng() % non_ins.size()];
                Digraph D2 = D;
                D2.del_arc(u1, v);
                D2.add_arc(u2, v);
                int min_dp = 10, max_dp = 0, min_dm = 10;
                for (int w = 0; w < 8; ++w) {
                    min_dp = min(min_dp, __builtin_popcount(D2.out[w]));
                    max_dp = max(max_dp, __builtin_popcount(D2.out[w]));
                    min_dm = min(min_dm, __builtin_popcount(D2.in[w]));
                }
                if (min_dp < 2 || min_dm < 2) continue;
                if (min_dp == 3 && max_dp == 3 && min_dm == 3) continue; // forbid 3-reg
                if (!is_sc(D2)) continue;
                int nxt = count_2acyc_parts(D2);
                if (nxt <= cur || (double)(rng() % 10000) / 10000.0 < exp(-(nxt - cur) / 0.8)) {
                    D = D2; cur = nxt;
                }
            }
            if (cur < best_parts) best_parts = cur;
            if (cur == 0) {
                found_zero++;
                if (found_zero == 1) {
                    cout << "FOUND non-3-reg non-2-acyc at |A|=" << target_arcs
                         << ", 2covers=" << count_2covers(D) << "\n";
                    for (int v = 0; v < 8; ++v) {
                        cout << "  v=" << v << " d-=" << __builtin_popcount(D.in[v])
                             << " d+=" << __builtin_popcount(D.out[v]) << " out={";
                        for (int w = 0; w < 8; ++w) if (D.has_arc(v, w)) cout << w << ",";
                        cout << "}\n";
                    }
                }
            }
        }
        cout << "|A|=" << target_arcs << ": best_2acyc_parts=" << best_parts << " found_non2ac=" << found_zero << "/80\n";
    }
    return 0;
}
