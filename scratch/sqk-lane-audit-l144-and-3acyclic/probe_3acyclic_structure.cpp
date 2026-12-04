#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n,0), in(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sc() const {
        for (int s = 0; s < n; s++) {
            uint32_t vis = (1u << s), q = (1u << s);
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != ((1u << n) - 1)) return false;
        }
        return true;
    }
    bool is_dag_mask(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t srcs = 0;
            uint32_t m = rem;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                if ((in[u] & rem) == 0) srcs |= (1u << u);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    vector<uint32_t> all_qks() const {
        uint32_t allm = (1u << n) - 1;
        vector<uint32_t> undir(n, 0), reach2(n, 0);
        for (int u = 0; u < n; u++) {
            undir[u] = out[u] | in[u];
            uint32_t r = (1u << u) | out[u];
            uint32_t o = out[u];
            while (o) {
                int v = __builtin_ctz(o); o &= o - 1;
                r |= out[v];
            }
            reach2[u] = r;
        }
        vector<uint32_t> res;
        function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
            if (cov == allm) { res.push_back(cur); return; }
            uint32_t rem_cov = cov;
            for (int v = idx; v < n; v++)
                if (!((forb >> v) & 1)) rem_cov |= reach2[v];
            if (rem_cov != allm) return;
            for (int v = idx; v < n; v++) {
                if ((forb >> v) & 1) continue;
                dfs(v + 1, cur | (1u << v), forb | (1u << v) | undir[v], cov | reach2[v]);
            }
        };
        dfs(0, 0, 0, 0);
        return res;
    }
};

Digraph build_P7() {
    Digraph D(7);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) D.add_arc(i, (i + d) % 7);
    return D;
}

// P7^{ori} (n=15): 0..6 = P7, 7..13 = private sinks of 0..6 (i -> i+7),
// and 14 = hub with (7..13) -> 14 and 14 -> (0..6)? Wait: let's test!
Digraph build_P7_ori() {
    Digraph D(15);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) {
        for (int d : qr) D.add_arc(i, (i + d) % 7);
        D.add_arc(i, i + 7);
        D.add_arc(i + 7, 14);
        D.add_arc(14, i);
    }
    return D;
}

int main() {
    Digraph P7 = build_P7();
    auto q7 = P7.all_qks();
    cout << "P7 (n=7): SC=" << P7.is_sc() << ", #QKs=" << q7.size() << "\n";

    Digraph P7o = build_P7_ori();
    auto q15 = P7o.all_qks();
    int disj = 0, min_sz = 100;
    for (auto a : q15) {
        min_sz = min(min_sz, __builtin_popcount(a));
        for (auto b : q15) if ((a & b) == 0) disj++;
    }
    cout << "P7_ori_v1 (n=15): SC=" << P7o.is_sc() << ", #QKs=" << q15.size()
         << ", disj_pairs=" << disj << ", min_QK_sz=" << min_sz << "\n";
    uint32_t A1 = (1u<<0)|(1u<<1)|(1u<<2)|(1u<<10)|(1u<<11)|(1u<<12)|(1u<<13);
    uint32_t A2 = (1u<<3)|(1u<<4)|(1u<<5)|(1u<<7)|(1u<<8)|(1u<<9);
    uint32_t A3 = (1u<<6)|(1u<<14);
    cout << "A1 dag=" << P7o.is_dag_mask(A1) << " A2 dag=" << P7o.is_dag_mask(A2) << " A3 dag=" << P7o.is_dag_mask(A3) << "\n";

    Digraph P7p(14);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) {
        for (int d : qr) P7p.add_arc(i, (i + d) % 7);
        P7p.add_arc(i, i + 7);
        P7p.add_arc(i + 7, i);
    }
    auto q14 = P7p.all_qks();
    int disj14 = 0, min14 = 100;
    for (auto a : q14) {
        min14 = min(min14, __builtin_popcount(a));
        for (auto b : q14) if ((a & b) == 0) disj14++;
    }
    cout << "P7^+ (n=14, digons): SC=" << P7p.is_sc() << ", #QKs=" << q14.size()
         << ", disj_pairs=" << disj14 << ", min_QK_sz=" << min14 << "\n";
    return 0;
}
