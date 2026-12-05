#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    bool is_sf() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    bool is_ori() const {
        for (int u = 0; u < n; ++u) if (out[u] & in[u]) return false;
        return true;
    }
    bool is_sc() const {
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == ((1u << n) - 1u);
    }
};

bool is_indep(const Digraph& D, uint32_t Q) {
    uint32_t m = Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; if (D.out[u] & Q) return false; }
    return true;
}
uint32_t nplus_closed(const Digraph& D, uint32_t Q) {
    uint32_t cov = Q, m = Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u]; }
    return cov;
}
bool is_qk(const Digraph& D, uint32_t Q) {
    if (!is_indep(D, Q)) return false;
    return nplus_closed(D, nplus_closed(D, Q)) == ((1u << D.n) - 1u);
}
bool solve_out_kernel(const Digraph& D, uint32_t uncov, uint32_t avail) {
    if (uncov == 0) return true;
    int best_v = -1, best_deg = 100;
    uint32_t m = uncov;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        int c = __builtin_popcount((D.in[v] | (1u << v)) & avail);
        if (c == 0) return false;
        if (c < best_deg) { best_deg = c; best_v = v; if (c == 1) break; }
    }
    uint32_t covs = (D.in[best_v] | (1u << best_v)) & avail;
    while (covs) {
        int u = __builtin_ctz(covs); covs &= covs - 1;
        if (solve_out_kernel(D, uncov & ~(D.out[u] | (1u << u)), avail & ~(D.out[u] | D.in[u] | (1u << u))))
            return true;
    }
    return false;
}
void enum_qks(const Digraph& D, int idx, uint32_t Q, uint32_t banned, vector<uint32_t>& qks) {
    if (idx == D.n) { if (is_qk(D, Q)) qks.push_back(Q); return; }
    enum_qks(D, idx + 1, Q, banned, qks);
    if (!(banned & (1u << idx)))
        enum_qks(D, idx + 1, Q | (1u << idx), banned | D.out[idx] | D.in[idx] | (1u << idx), qks);
}
uint64_t canon5(const Digraph& D) {
    int p[5] = {0,1,2,3,4};
    uint64_t best = ~0ULL;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 5; ++i) {
            uint32_t row = 0, o = D.out[p[i]];
            for (int j = 0; j < 5; ++j) if (o & (1u << p[j])) row |= (1u << j);
            code = (code << 5) | row;
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + 5));
    return best;
}

int main() {
    int n = 5;
    vector<vector<uint32_t>> choices(n);
    for (int u = 0; u < n; ++u) {
        choices[u].push_back(0);
        for (int v = 0; v < n; ++v) if (v != u) choices[u].push_back(1u << v);
        for (int v = 0; v < n; ++v) if (v != u)
            for (int w = v + 1; w < n; ++w) if (w != u)
                choices[u].push_back((1u << v) | (1u << w));
    }
    Digraph cur(n);
    unordered_set<uint64_t> seen_ck, seen_ori_oct;
    int ori_sf = 0, ori_ck_fail = 0;
    function<void(int)> dfs = [&](int u) {
        if (u == n) {
            if (!cur.is_sf()) return;
            bool ori = cur.is_ori();
            if (ori) ori_sf++;
            vector<uint32_t> qks;
            enum_qks(cur, 0, 0, 0, qks);
            uint32_t full = 31;
            bool ck = false;
            for (uint32_t Q : qks) {
                if (solve_out_kernel(cur, full ^ Q, full ^ Q)) { ck = true; break; }
            }
            if (!ck) {
                if (ori) ori_ck_fail++;
                if (seen_ck.insert(canon5(cur)).second) {
                    cout << "UNIQUE n=5 CompKer CE (ori=" << ori << " sc=" << cur.is_sc() << " |QKs|=" << qks.size() << "):";
                    for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b)
                        if (cur.out[a] & (1u << b)) cout << " " << a << "->" << b;
                    cout << "\n  QKs:";
                    for (uint32_t Q : qks) {
                        cout << " {";
                        for (int a=0;a<5;++a) if (Q&(1u<<a)) cout << a << ",";
                        cout << "}";
                    }
                    cout << "\n";
                    // Check Strong-P
                    int sp = 0;
                    for (uint32_t q1 : qks) for (uint32_t q2 : qks)
                        if ((q1 & q2) == 0 && nplus_closed(cur, q1 | q2) == full) sp++;
                    cout << "  Strong-P ordered pairs: " << sp << "\n";
                }
            }
            return;
        }
        for (uint32_t mask : choices[u]) {
            cur.out[u] = mask;
            for (int v = 0; v < n; ++v) if (mask & (1u << v)) cur.in[v] |= (1u << u);
            dfs(u + 1);
            for (int v = 0; v < n; ++v) if (mask & (1u << v)) cur.in[v] &= ~(1u << u);
        }
    };
    dfs(0);
    cout << "Oriented n=5 SF Delta^+<=2: total=" << ori_sf << " CompKer_fail=" << ori_ck_fail << "\n";
    return 0;
}
