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
        uint32_t srcs = 0;
        uint32_t m = rem;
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

void find_out_kernels(const Digraph& D, uint32_t mask, vector<uint32_t>& out_ks, int limit = 200) {
    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t avail, uint32_t uncov) {
        if ((int)out_ks.size() >= limit) return;
        if (uncov == 0) {
            out_ks.push_back(chosen);
            return;
        }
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
            uint32_t n_chosen = chosen | (1u << u);
            uint32_t forb = (1u << u) | D.out[u] | D.in[u];
            uint32_t n_avail = cur_avail & ~forb;
            uint32_t n_uncov = uncov & ~((1u << u) | D.out[u]);
            dfs(n_chosen, n_avail, n_uncov);
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, mask, mask);
}

void enumerate_qks(const Digraph& D, vector<uint32_t>& qks) {
    uint32_t full = (1u << D.n) - 1;
    function<void(uint32_t, uint32_t)> dfs_all = [&](uint32_t chosen, uint32_t avail) {
        if (is_qk(D, chosen)) qks.push_back(chosen);
        uint32_t cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur);
            cur &= cur - 1;
            uint32_t forb = (1u << u) | D.out[u] | D.in[u];
            dfs_all(chosen | (1u << u), cur & ~forb);
        }
    };
    dfs_all(0, full);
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

Digraph random_3inreg_sc(int n, mt19937& rng) {
    while (true) {
        Digraph D(n);
        bool ok = true;
        for (int v = 0; v < n && ok; ++v) {
            vector<int> cands;
            for (int u = 0; u < n; ++u)
                if (u != v && !D.has_arc(v, u)) cands.push_back(u);
            if ((int)cands.size() < 3) { ok = false; break; }
            shuffle(cands.begin(), cands.end(), rng);
            for (int i = 0; i < 3; ++i) D.add_arc(cands[i], v);
        }
        if (ok && is_sc(D)) return D;
    }
}

Digraph make_circ(int n, vector<int> steps) {
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int s : steps)
            D.add_arc(i, (i + s) % n);
    return D;
}

void analyze_graph(const string& name, const Digraph& D) {
    vector<uint32_t> qks;
    enumerate_qks(D, qks);
    int n_qks = qks.size();
    int n_2cov = 0, n_q1_L2hasOK = 0, n_q1_K2ext = 0, n_q1_CmQ1_2acyc = 0, n_q1_sizege2 = 0, n_q1_L2empty = 0;
    uint32_t full = (1u << D.n) - 1;
    for (uint32_t q1 : qks) {
        if (__builtin_popcount(q1) >= 2) n_q1_sizege2++;
        uint32_t c1 = Nplus_closed(D, q1);
        uint32_t L2 = full & ~c1;
        if (L2 == 0) n_q1_L2empty++;
        if (D.n <= 12 && is_2acyclic(D, full & ~q1)) n_q1_CmQ1_2acyc++;
        vector<uint32_t> oks;
        find_out_kernels(D, L2, oks, 200);
        if (!oks.empty()) {
            n_q1_L2hasOK++;
            for (uint32_t k2 : oks) {
                if (can_extend_K2_in_L1(D, q1, k2)) { n_q1_K2ext++; break; }
            }
        }
    }
    for (int i = 0; i < n_qks; ++i) {
        uint32_t c1 = Nplus_closed(D, qks[i]);
        for (int j = i + 1; j < n_qks; ++j) {
            if ((qks[i] & qks[j]) == 0 && (c1 | Nplus_closed(D, qks[j])) == full)
                n_2cov++;
        }
    }
    cout << name << " (n=" << D.n << "): QKs=" << n_qks
         << " 2cov=" << n_2cov
         << " |Q1|>=2:" << n_q1_sizege2
         << " L2=0:" << n_q1_L2empty
         << " L2_OK:" << n_q1_L2hasOK
         << " K2_ext:" << n_q1_K2ext
         << " C-Q1_2ac:" << n_q1_CmQ1_2acyc << "\n";
}

int main() {
    analyze_graph("P7", make_circ(7, {1, 2, 4}));
    analyze_graph("Circ(9,{1,4,6})", make_circ(9, {1, 4, 6}));
    analyze_graph("Circ(10,{1,2,4})", make_circ(10, {1, 2, 4}));
    analyze_graph("Circ(11,{1,2,4})", make_circ(11, {1, 2, 4}));

    mt19937 rng(42);
    for (int n : {8, 9, 10}) {
        int total = 0, non2ac = 0;
        int fail_any_L2OK = 0, fail_any_K2ext = 0, fail_all_Q1_K2ext = 0;
        int fail_maxQ1_L2OK = 0, fail_maxQ1_K2ext = 0;
        int fail_CmQ1_2ac = 0;
        int target = (n == 8 ? 400 : (n == 9 ? 300 : 150));
        while (non2ac < target && total < 40000) {
            Digraph D = random_3inreg_sc(n, rng);
            total++;
            if (is_2acyclic(D, (1u << n) - 1)) continue;
            non2ac++;
            vector<uint32_t> qks;
            enumerate_qks(D, qks);
            uint32_t full = (1u << n) - 1;
            bool any_L2OK = false, any_K2ext = false, any_CmQ1_2ac = false;
            bool all_K2ext = true;
            int best_cov = -1;
            uint32_t best_q1 = 0;
            for (uint32_t q1 : qks) {
                int cov = __builtin_popcount(Nplus_closed(D, q1));
                if (cov > best_cov) { best_cov = cov; best_q1 = q1; }
                if (is_2acyclic(D, full & ~q1)) any_CmQ1_2ac = true;
                uint32_t L2 = full & ~Nplus_closed(D, q1);
                vector<uint32_t> oks;
                find_out_kernels(D, L2, oks, 200);
                bool this_ext = false;
                if (!oks.empty()) {
                    any_L2OK = true;
                    for (uint32_t k2 : oks) {
                        if (can_extend_K2_in_L1(D, q1, k2)) { this_ext = true; break; }
                    }
                }
                if (this_ext) any_K2ext = true;
                else all_K2ext = false;
            }
            if (!any_L2OK) fail_any_L2OK++;
            if (!any_K2ext) fail_any_K2ext++;
            if (!all_K2ext) fail_all_Q1_K2ext++;
            if (!any_CmQ1_2ac) fail_CmQ1_2ac++;
            uint32_t L2b = full & ~Nplus_closed(D, best_q1);
            vector<uint32_t> oksb;
            find_out_kernels(D, L2b, oksb, 200);
            if (oksb.empty()) fail_maxQ1_L2OK++;
            else {
                bool ext = false;
                for (uint32_t k2 : oksb) if (can_extend_K2_in_L1(D, best_q1, k2)) { ext = true; break; }
                if (!ext) fail_maxQ1_K2ext++;
            }
        }
        cout << "n=" << n << " (scanned=" << total << ", non2ac=" << non2ac << "): "
             << "fail_any_L2OK=" << fail_any_L2OK
             << " fail_any_K2ext=" << fail_any_K2ext
             << " fail_maxQ1_L2OK=" << fail_maxQ1_L2OK
             << " fail_maxQ1_K2ext=" << fail_maxQ1_K2ext
             << " fail_allQ1_K2ext=" << fail_all_Q1_K2ext
             << " fail_CmQ1_2ac=" << fail_CmQ1_2ac << "\n";
    }
    return 0;
}
