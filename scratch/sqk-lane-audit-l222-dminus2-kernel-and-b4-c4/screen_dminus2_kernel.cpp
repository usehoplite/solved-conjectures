#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
};

static inline bool is_sc(const Digraph &D) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t vis = 1u, q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != full) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == full;
}

static inline uint32_t nplus_closed(const Digraph &D, uint32_t S) {
    uint32_t res = S, tmp = S;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        res |= D.out[u];
    }
    return res;
}

static inline uint32_t n2_closed(const Digraph &D, uint32_t S) {
    uint32_t n1 = nplus_closed(D, S);
    uint32_t res = n1, tmp = n1 & ~S;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        res |= D.out[u];
    }
    return res;
}

static bool has_kernel_rec(const Digraph &D, uint32_t uncov, uint32_t avail) {
    while (true) {
        bool changed = false;
        uint32_t tmp = uncov;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t coverers = D.in[v] & avail;
            if (coverers == 0) {
                if (!(avail & (1u << v))) return false;
                uint32_t vbit = 1u << v;
                uncov &= ~(vbit | D.out[v]);
                avail &= ~(vbit | D.out[v] | D.in[v]);
                changed = true;
                break;
            }
        }
        if (!changed) break;
    }
    if (uncov == 0) return true;
    int best_v = -1, best_deg = 999;
    uint32_t tmp = uncov;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        int deg = __builtin_popcount(D.in[v] & avail) + ((avail >> v) & 1);
        if (deg < best_deg) {
            best_deg = deg;
            best_v = v;
            if (deg <= 2) break;
        }
    }
    uint32_t cands = (D.in[best_v] & avail) | (avail & (1u << best_v));
    while (cands) {
        int u = __builtin_ctz(cands);
        cands &= cands - 1;
        uint32_t ubit = 1u << u;
        if (has_kernel_rec(D, uncov & ~(ubit | D.out[u]), avail & ~(ubit | D.out[u] | D.in[u]))) {
            return true;
        }
    }
    return false;
}

static bool has_kernel(const Digraph &D, uint32_t M) {
    return has_kernel_rec(D, M, M);
}

static bool is_odd_cycle_free(const Digraph &D, uint32_t M) {
    int n = D.n;
    int idx[20], low[20], comp[20];
    bool onst[20];
    int st[20], top = 0, timer = 0, ccnt = 0;
    memset(idx, -1, sizeof(idx));
    memset(onst, 0, sizeof(onst));
    function<void(int)> dfs = [&](int u) {
        idx[u] = low[u] = timer++;
        st[top++] = u;
        onst[u] = true;
        uint32_t nxt = D.out[u] & M;
        while (nxt) {
            int v = __builtin_ctz(nxt);
            nxt &= nxt - 1;
            if (idx[v] == -1) {
                dfs(v);
                low[u] = min(low[u], low[v]);
            } else if (onst[v]) {
                low[u] = min(low[u], idx[v]);
            }
        }
        if (low[u] == idx[u]) {
            while (true) {
                int w = st[--top];
                onst[w] = false;
                comp[w] = ccnt;
                if (w == u) break;
            }
            ccnt++;
        }
    };
    uint32_t tmp = M;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (idx[u] == -1) dfs(u);
    }
    int col[20];
    memset(col, -1, sizeof(col));
    for (int c = 0; c < ccnt; c++) {
        uint32_t cmask = 0;
        for (int u = 0; u < n; u++) if (((M >> u) & 1) && comp[u] == c) cmask |= (1u << u);
        if (__builtin_popcount(cmask) <= 1) continue;
        int s = __builtin_ctz(cmask);
        col[s] = 0;
        int q[20], qh = 0, qt = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            uint32_t adj = (D.out[u] | D.in[u]) & cmask;
            while (adj) {
                int v = __builtin_ctz(adj);
                adj &= adj - 1;
                if (col[v] == -1) {
                    col[v] = col[u] ^ 1;
                    q[qt++] = v;
                } else if (col[v] == col[u]) {
                    return false;
                }
            }
        }
    }
    return true;
}

static void enum_qks_rec(const Digraph &D, int idx, uint32_t cur, uint32_t forb, vector<uint32_t> &qks) {
    uint32_t full = (1u << D.n) - 1u;
    if (idx == D.n) {
        if (cur && n2_closed(D, cur) == full) qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, forb, qks);
    if (!(forb & (1u << idx))) {
        enum_qks_rec(D, idx + 1, cur | (1u << idx), forb | (1u << idx) | D.out[idx] | D.in[idx], qks);
    }
}

struct Stats {
    long long total = 0;
    long long has_qk_with_comp_kernel = 0;
    long long has_qk_with_comp_ocf = 0;
    long long has_kernel = 0;
    long long kernel_has_comp_kernel = 0;
    long long has_strongp = 0;
    int printed_no_comp_kernel = 0;
    int printed_no_comp_ocf = 0;
    int printed_kernel_no_comp_kernel = 0;
};

static void print_digraph(const string &label, const Digraph &D) {
    cout << "WITNESS " << label << " n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; u++) {
        uint32_t o = D.out[u];
        while (o) {
            int v = __builtin_ctz(o);
            o &= o - 1;
            cout << " (" << u << "," << v << ")";
        }
    }
    cout << "\n";
}

static void check_graph(const Digraph &D, Stats &st, bool print_witnesses = true) {
    st.total++;
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);

    bool ok_comp_ker = false;
    bool ok_comp_ocf = false;
    bool graph_has_ker = false;
    bool ker_ok_comp_ker = false;

    for (uint32_t q : qks) {
        uint32_t comp = full & ~q;
        bool is_ker = (nplus_closed(D, q) == full);
        if (is_ker) graph_has_ker = true;
        if (!ok_comp_ker || (is_ker && !ker_ok_comp_ker)) {
            if (has_kernel(D, comp)) {
                ok_comp_ker = true;
                if (is_ker) ker_ok_comp_ker = true;
            }
        }
        if (!ok_comp_ocf) {
            if (is_odd_cycle_free(D, comp)) {
                ok_comp_ocf = true;
            }
        }
    }
    if (ok_comp_ker) st.has_qk_with_comp_kernel++;
    else if (print_witnesses && st.printed_no_comp_kernel < 3) {
        st.printed_no_comp_kernel++;
        print_digraph("NO_QK_WITH_COMP_KERNEL", D);
    }

    if (ok_comp_ocf) st.has_qk_with_comp_ocf++;
    else if (print_witnesses && st.printed_no_comp_ocf < 2) {
        st.printed_no_comp_ocf++;
        print_digraph("NO_QK_WITH_COMP_OCF", D);
    }

    if (graph_has_ker) {
        st.has_kernel++;
        if (ker_ok_comp_ker) st.kernel_has_comp_kernel++;
        else if (print_witnesses && st.printed_kernel_no_comp_kernel < 3) {
            st.printed_kernel_no_comp_kernel++;
            print_digraph("KERNEL_GRAPH_NO_KERNEL_WITH_COMP_KERNEL", D);
        }
    }

    if (ok_comp_ker) {
        st.has_strongp++;
    } else {
        bool sp = false;
        for (size_t i = 0; i < qks.size() && !sp; i++) {
            uint32_t n1i = nplus_closed(D, qks[i]);
            for (size_t j = i + 1; j < qks.size(); j++) {
                if ((qks[i] & qks[j]) == 0 && (n1i | nplus_closed(D, qks[j])) == full) {
                    sp = true;
                    break;
                }
            }
        }
        if (sp) st.has_strongp++;
        else print_digraph("NO_STRONG_P", D);
    }
}

int main() {
    auto t0 = chrono::steady_clock::now();

    uint32_t pairs[6][10];
    for (int v = 0; v < 6; v++) {
        int k = 0;
        for (int a = 0; a < 6; a++) {
            if (a == v) continue;
            for (int b = a + 1; b < 6; b++) {
                if (b == v) continue;
                pairs[v][k++] = (1u << a) | (1u << b);
            }
        }
    }

    Stats st6_sc;
    for (int i0 = 0; i0 < 10; i0++)
    for (int i1 = 0; i1 < 10; i1++)
    for (int i2 = 0; i2 < 10; i2++)
    for (int i3 = 0; i3 < 10; i3++)
    for (int i4 = 0; i4 < 10; i4++)
    for (int i5 = 0; i5 < 10; i5++) {
        Digraph D;
        D.n = 6;
        D.in[0] = pairs[0][i0];
        D.in[1] = pairs[1][i1];
        D.in[2] = pairs[2][i2];
        D.in[3] = pairs[3][i3];
        D.in[4] = pairs[4][i4];
        D.in[5] = pairs[5][i5];
        for (int u = 0; u < 6; u++) D.out[u] = 0;
        for (int v = 0; v < 6; v++) {
            uint32_t m = D.in[v];
            int a = __builtin_ctz(m);
            int b = __builtin_ctz(m & (m - 1));
            D.out[a] |= (1u << v);
            D.out[b] |= (1u << v);
        }
        if (!is_sc(D)) continue;
        check_graph(D, st6_sc, true);
    }

    auto t1 = chrono::steady_clock::now();
    cout << "=== Exhaustive n=6 2-in-regular SC ("
         << chrono::duration<double>(t1 - t0).count() << "s) ===\n";
    cout << "total=" << st6_sc.total
         << " comp_kernel=" << st6_sc.has_qk_with_comp_kernel
         << " comp_ocf=" << st6_sc.has_qk_with_comp_ocf
         << " strongp=" << st6_sc.has_strongp
         << " has_ker=" << st6_sc.has_kernel
         << " ker_with_comp_ker=" << st6_sc.kernel_has_comp_kernel << "\n";

    mt19937 rng(20261205);
    Stats st_rand;
    for (int n = 7; n <= 14; n++) {
        int trials = (n <= 11 ? 500 : 300);
        for (int tr = 0; tr < trials; tr++) {
            Digraph D;
            D.n = n;
            for (int u = 0; u < n; u++) D.in[u] = D.out[u] = 0;
            bool force_2in = (tr % 3 != 0);
            bool oriented = (tr % 2 == 0);
            for (int v = 0; v < n; v++) {
                int deg = force_2in ? 2 : (1 + (rng() % 2));
                vector<int> cands;
                for (int u = 0; u < n; u++) {
                    if (u == v) continue;
                    if (oriented && ((D.out[v] >> u) & 1)) continue;
                    cands.push_back(u);
                }
                if (cands.empty()) {
                    for (int u = 0; u < n; u++) if (u != v) cands.push_back(u);
                }
                shuffle(cands.begin(), cands.end(), rng);
                int take = min(deg, (int)cands.size());
                for (int k = 0; k < take; k++) {
                    int u = cands[k];
                    D.in[v] |= (1u << u);
                    D.out[u] |= (1u << v);
                }
            }
            check_graph(D, st_rand, true);
        }
    }
    auto t2 = chrono::steady_clock::now();
    cout << "=== Random Delta^- <= 2 SF (n=7..14, "
         << chrono::duration<double>(t2 - t1).count() << "s) ===\n";
    cout << "total=" << st_rand.total
         << " comp_kernel=" << st_rand.has_qk_with_comp_kernel
         << " comp_ocf=" << st_rand.has_qk_with_comp_ocf
         << " strongp=" << st_rand.has_strongp
         << " has_ker=" << st_rand.has_kernel
         << " ker_with_comp_ker=" << st_rand.kernel_has_comp_kernel << "\n";
    return 0;
}
