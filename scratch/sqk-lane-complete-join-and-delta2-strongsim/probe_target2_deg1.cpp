#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1U << v);
        in[v] |= (1U << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
    uint32_t n1(uint32_t mask) const {
        uint32_t res = mask;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1U) res |= out[i];
        return res;
    }
    uint32_t n2(uint32_t mask) const { return n1(n1(mask)); }
};

vector<uint32_t> get_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1U << n) - 1U;
    vector<uint32_t> adj(n, 0), qks;
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i];
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mask, uint32_t forbid) {
        if (idx == n) {
            if (mask && D.n2(mask) == full) qks.push_back(mask);
            return;
        }
        dfs(idx + 1, mask, forbid);
        if (!((forbid >> idx) & 1U))
            dfs(idx + 1, mask | (1U << idx), forbid | adj[idx] | (1U << idx));
    };
    dfs(0, 0, 0);
    return qks;
}

int main() {
    mt19937 rng(777);
    int din1_tested = 0, din1_has_conflict = 0, din1_swap_works = 0;
    int dout1_tested = 0, dout1_has_conflict = 0, dout1_swap_works = 0;

    for (int trial = 0; trial < 3000; trial++) {
        int n = 6 + (rng() % 5);
        Digraph C(n);
        for (int i = 0; i < n - 1; i++)
            for (int j = i + 1; j < n - 1; j++) {
                int r = rng() % 3;
                if (r == 0) C.add_arc(i, j);
                else if (r == 1) C.add_arc(j, i);
            }
        int v = n - 1;
        C.add_arc(0, v);
        for (int j = 1; j < n - 1; j++) if (rng() % 2 == 0) C.add_arc(v, j);
        if (__builtin_popcount(C.out[v]) < 2) continue;
        Digraph Cp(n - 1);
        for (int i = 0; i < n - 1; i++)
            for (int j = 0; j < n - 1; j++)
                if (C.has_arc(i, j)) Cp.add_arc(i, j);
        bool sf = true;
        for (int i = 0; i < n - 1; i++) if (Cp.in[i] == 0) sf = false;
        if (!sf) continue;

        din1_tested++;
        auto qks = get_qks(Cp);
        uint32_t full = (1U << n) - 1U;
        bool has_conf = false;
        bool all_conf_swappable = true;
        for (auto q : qks) {
            bool q_ok = (C.n2(q) == full);
            bool qv_ok = ((q & (C.out[v] | C.in[v])) == 0) && (C.n2(q | (1U << v)) == full);
            if (!q_ok && !qv_ok) {
                has_conf = true;
                uint32_t qswap = (q & ~C.out[v]) | (1U << v);
                if (C.n2(qswap) != full) all_conf_swappable = false;
            }
        }
        if (has_conf) {
            din1_has_conflict++;
            if (all_conf_swappable) din1_swap_works++;
        }
    }
    cout << "d^-(v)=1: tested=" << din1_tested << " has_conflict=" << din1_has_conflict
         << " all_conf_swappable=" << din1_swap_works << "\n";

    for (int trial = 0; trial < 3000; trial++) {
        int n = 6 + (rng() % 5);
        Digraph C(n);
        for (int i = 0; i < n - 1; i++)
            for (int j = i + 1; j < n - 1; j++) {
                int r = rng() % 3;
                if (r == 0) C.add_arc(i, j);
                else if (r == 1) C.add_arc(j, i);
            }
        int v = n - 1, w = 0;
        C.add_arc(v, w);
        uint32_t Nw = C.out[w] | (1U << w);
        for (int j = 1; j < n - 1; j++)
            if (!((Nw >> j) & 1U) && (rng() % 2 == 0)) C.add_arc(j, v);
        if (__builtin_popcount(C.in[v]) < 2) continue;
        Digraph Cp(n - 1);
        for (int i = 0; i < n - 1; i++)
            for (int j = 0; j < n - 1; j++)
                if (C.has_arc(i, j)) Cp.add_arc(i, j);
        bool sf = true;
        for (int i = 0; i < n - 1; i++) if (Cp.in[i] == 0) sf = false;
        if (!sf) continue;

        dout1_tested++;
        auto qks = get_qks(Cp);
        uint32_t full = (1U << n) - 1U;
        bool has_conf = false;
        bool all_conf_swappable = true;
        for (auto q : qks) {
            bool q_ok = (C.n2(q) == full);
            bool qv_ok = ((q & (C.out[v] | C.in[v])) == 0) && (C.n2(q | (1U << v)) == full);
            if (!q_ok && !qv_ok) {
                has_conf = true;
                uint32_t qswap = (q & ~(1U << w)) | (1U << v);
                if (C.n2(qswap) != full) all_conf_swappable = false;
            }
        }
        if (has_conf) {
            dout1_has_conflict++;
            if (all_conf_swappable) dout1_swap_works++;
        }
    }
    cout << "d^+(v)=1 (N+[w] cap N-(v)=0): tested=" << dout1_tested
         << " has_conflict=" << dout1_has_conflict
         << " all_conf_swappable=" << dout1_swap_works << "\n";
    return 0;
}
