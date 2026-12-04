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

bool is_sc(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    auto reach = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = adj[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        return vis == full;
    };
    return reach(D.out) && reach(D.in);
}

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

bool is_2acyclic(const Digraph& D, uint32_t mask) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((mask >> i) & 1u) verts.push_back(i);
    int k = verts.size();
    if (k <= 6) return true;
    uint32_t half = 1u << (k - 1);
    for (uint32_t s = 0; s < half; ++s) {
        uint32_t a1 = (1u << verts[0]);
        for (int i = 1; i < k; ++i) if ((s >> (i - 1)) & 1u) a1 |= (1u << verts[i]);
        uint32_t a2 = mask & ~a1;
        if (is_acyclic(D, a1) && is_acyclic(D, a2)) return true;
    }
    return false;
}

bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        if (D.out[u] & S) return false;
    }
    return true;
}

uint32_t Nplus_closed(const Digraph& D, uint32_t S) {
    uint32_t res = S, m = S;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

bool is_qk(const Digraph& D, uint32_t S) {
    if (!is_indep(D, S)) return false;
    uint32_t full = (1u << D.n) - 1;
    uint32_t c1 = Nplus_closed(D, S);
    uint32_t c2 = Nplus_closed(D, c1);
    return c2 == full;
}

void find_out_kernels(const Digraph& D, uint32_t mask, vector<uint32_t>& out_ks, int limit = 500) {
    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t avail, uint32_t uncov) {
        if ((int)out_ks.size() >= limit) return;
        if (uncov == 0) { out_ks.push_back(chosen); return; }
        int best_v = -1, best_cnt = 1e9;
        uint32_t m = uncov;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            uint32_t cands = avail & (D.in[v] | (1u << v));
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_v = v; }
        }
        uint32_t cands = avail & (D.in[best_v] | (1u << best_v));
        uint32_t cur_avail = avail;
        while (cands) {
            int u = __builtin_ctz(cands);
            cands &= cands - 1;
            uint32_t forb = (1u << u) | D.out[u] | D.in[u];
            dfs(chosen | (1u << u), cur_avail & ~forb, uncov & ~((1u << u) | D.out[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, mask, mask);
}

void enumerate_qks(const Digraph& D, vector<uint32_t>& qks, int limit = 200000) {
    uint32_t full = (1u << D.n) - 1;
    function<void(uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t avail) {
        if ((int)qks.size() >= limit) return;
        if (is_qk(D, chosen)) qks.push_back(chosen);
        uint32_t cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur);
            cur &= cur - 1;
            uint32_t forb = (1u << u) | D.out[u] | D.in[u];
            dfs(chosen | (1u << u), cur & ~forb);
        }
    };
    dfs(0, full);
}

bool can_extend_K2_in_L1(const Digraph& D, uint32_t Q1, uint32_t K2) {
    uint32_t L1 = Nplus_closed(D, Q1) & ~Q1;
    uint32_t forb = K2, m = K2;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; forb |= D.out[u] | D.in[u]; }
    uint32_t F1 = L1 & ~forb;
    bool found = false;
    function<void(uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t avail) {
        if (found) return;
        if (is_qk(D, K2 | chosen)) { found = true; return; }
        uint32_t cur = avail;
        while (cur && !found) {
            int u = __builtin_ctz(cur);
            cur &= cur - 1;
            uint32_t f = (1u << u) | D.out[u] | D.in[u];
            dfs(chosen | (1u << u), cur & ~f);
        }
    };
    dfs(0, F1);
    return found;
}

// Build Two_P7_1switch (n=14, 3-regular): two P7s on 0..6 and 7..13, switch 0->1 and 7->8 to 0->8 and 7->1
Digraph make_two_p7_1switch() {
    Digraph D(14);
    int steps[3] = {1, 2, 4};
    for (int b : {0, 7})
        for (int i = 0; i < 7; ++i)
            for (int s : steps) D.add_arc(b + i, b + (i + s) % 7);
    D.del_arc(0, 1); D.del_arc(7, 8);
    D.add_arc(0, 8); D.add_arc(7, 1);
    return D;
}

// Build Three_P7_cycle (n=21, 3-regular): switch 0->1, 7->8, 14->15 to 0->8, 7->15, 14->1
Digraph make_three_p7_cycle() {
    Digraph D(21);
    int steps[3] = {1, 2, 4};
    for (int b : {0, 7, 14})
        for (int i = 0; i < 7; ++i)
            for (int s : steps) D.add_arc(b + i, b + (i + s) % 7);
    D.del_arc(0, 1); D.del_arc(7, 8); D.del_arc(14, 15);
    D.add_arc(0, 8); D.add_arc(7, 15); D.add_arc(14, 1);
    return D;
}

// Build Core_C7_20arcs: P7 minus 1 arc (wait: check if P7 minus 1 arc is non-2-acyclic!)
Digraph make_p7_minus_1() {
    Digraph D(7);
    int steps[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i)
        for (int s : steps) D.add_arc(i, (i + s) % 7);
    D.del_arc(0, 1);
    return D;
}

void check_large(const string& name, const Digraph& D) {
    vector<uint32_t> qks;
    enumerate_qks(D, qks, 50000);
    uint32_t full = (1u << D.n) - 1;
    int n_2cov = 0, n_L2OK = 0, n_K2ext = 0, n_maxind = 0, n_maxind_K2ext = 0;
    for (uint32_t q1 : qks) {
        // Check if q1 is maximal indep set
        bool max_ind = true;
        uint32_t adj = q1, m = q1;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; adj |= D.out[u] | D.in[u]; }
        if (adj != full) max_ind = false;
        if (max_ind) n_maxind++;
        uint32_t L2 = full & ~Nplus_closed(D, q1);
        vector<uint32_t> oks;
        find_out_kernels(D, L2, oks, 50);
        if (!oks.empty()) {
            n_L2OK++;
            bool ext = false;
            for (uint32_t k2 : oks) {
                if (can_extend_K2_in_L1(D, q1, k2)) { ext = true; break; }
            }
            if (ext) {
                n_K2ext++;
                if (max_ind) n_maxind_K2ext++;
            }
        }
    }
    // Sample/count 2-covers up to 5000 qks
    int lim = min((int)qks.size(), 2000);
    for (int i = 0; i < lim; ++i) {
        uint32_t c1 = Nplus_closed(D, qks[i]);
        for (int j = i + 1; j < lim; ++j)
            if ((qks[i] & qks[j]) == 0 && (c1 | Nplus_closed(D, qks[j])) == full) n_2cov++;
    }
    cout << name << " (n=" << D.n << "): QKs=" << qks.size()
         << " 2cov(<=2k)=" << n_2cov
         << " L2_OK=" << n_L2OK
         << " K2_ext=" << n_K2ext
         << " maxInd=" << n_maxind
         << " maxInd_K2ext=" << n_maxind_K2ext << "\n";
}

int main() {
    Digraph C7 = make_p7_minus_1();
    cout << "P7 minus (0->1) is_2acyclic=" << is_2acyclic(C7, (1u<<7)-1) << "\n";
    // Note: let's check if P7 minus 1 arc is Core_C7_20arcs!
    // Also test all 41 extensions of C7 by vertex 7 with N^+(7)={1}, d^-(7) in {1,2,3}
    int ext_total = 0, ext_non2ac = 0, ext_no2cov = 0, ext_noK2ext = 0, ext_no_tri_d1 = 0;
    for (uint32_t in7 = 1; in7 < (1u << 7); ++in7) {
        if ((in7 >> 1) & 1u) continue; // oriented: 7->1 so not 1->7
        int pc = __builtin_popcount(in7);
        if (pc < 1 || pc > 3) continue;
        Digraph D(8);
        for (int u = 0; u < 7; ++u)
            for (int v = 0; v < 7; ++v)
                if (C7.has_arc(u, v)) D.add_arc(u, v);
        D.add_arc(7, 1);
        for (int u = 0; u < 7; ++u) if ((in7 >> u) & 1u) D.add_arc(u, 7);
        if (!is_sc(D)) continue;
        ext_total++;
        if (!is_2acyclic(D, (1u<<8)-1)) ext_non2ac++;
        bool has_tri = (D.out[1] & in7) != 0;
        if (!has_tri) ext_no_tri_d1++;
        vector<uint32_t> qks;
        enumerate_qks(D, qks);
        uint32_t full = (1u<<8)-1;
        bool has2 = false, hasK2 = false;
        for (int i = 0; i < (int)qks.size() && !has2; ++i) {
            uint32_t c1 = Nplus_closed(D, qks[i]);
            for (int j = i + 1; j < (int)qks.size(); ++j)
                if ((qks[i] & qks[j]) == 0 && (c1 | Nplus_closed(D, qks[j])) == full) { has2 = true; break; }
        }
        for (uint32_t q1 : qks) {
            uint32_t L2 = full & ~Nplus_closed(D, q1);
            vector<uint32_t> oks;
            find_out_kernels(D, L2, oks, 100);
            for (uint32_t k2 : oks) if (can_extend_K2_in_L1(D, q1, k2)) { hasK2 = true; break; }
            if (hasK2) break;
        }
        if (!has2) ext_no2cov++;
        if (!hasK2) ext_noK2ext++;
    }
    cout << "P7-e + 1v (N+(7)={1}): total=" << ext_total << " non2ac=" << ext_non2ac
         << " no_tri=" << ext_no_tri_d1 << " no2cov=" << ext_no2cov << " noK2ext=" << ext_noK2ext << "\n";

    check_large("Two_P7_1switch", make_two_p7_1switch());
    check_large("Three_P7_cycle", make_three_p7_cycle());
    return 0;
}
