#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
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
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indep(uint32_t mask) const {
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    uint32_t Nplus(uint32_t mask) const {
        uint32_t res = 0, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    uint32_t Nplus_closed(uint32_t mask) const { return mask | Nplus(mask); }
    uint32_t Npp_closed(uint32_t mask) const {
        uint32_t np = Nplus_closed(mask);
        return np | Nplus(np);
    }
    bool is_qk(uint32_t mask, uint32_t sub) const {
        if ((mask & ~sub) != 0) return false;
        if (!is_indep(mask)) return false;
        uint32_t np = mask, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; np |= (out[u] & sub); }
        uint32_t npp = np; m = np;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; npp |= (out[u] & sub); }
        return (npp & sub) == sub;
    }
    bool is_qk_full(uint32_t mask) const { return is_qk(mask, (1u << n) - 1); }
};

void enum_qks(const Digraph& D, uint32_t sub, vector<uint32_t>& qks, int cap = 2000) {
    qks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if (sub & (1u << i)) verts.push_back(i);
    int k = verts.size();
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if ((int)qks.size() >= cap) return;
        if (idx == k) {
            if (D.is_qk(cur, sub)) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!(forb & (1u << v))) {
            uint32_t nforb = forb | (D.out[v] & sub) | (D.in[v] & sub) | (1u << v);
            dfs(idx + 1, cur | (1u << v), nforb);
        }
    };
    dfs(0, 0, 0);
}

struct SEval {
    int best_pure, best_safe, best_rep, best_H, best_all;
};

SEval eval_S(const Digraph& D, int s_sz, bool compute_all = false) {
    uint32_t all = (1u << D.n) - 1;
    uint32_t S = (1u << s_sz) - 1;
    vector<uint32_t> qS;
    enum_qks(D, S, qS);
    SEval r{999, 999, 999, 999, 999};
    for (uint32_t Q0 : qS) {
        uint32_t Z = all & ~D.Npp_closed(Q0);
        if (Z == 0) r.best_pure = min(r.best_pure, __builtin_popcount(Q0));
        if ((D.Nplus(Z) & Q0) == 0) r.best_safe = min(r.best_safe, __builtin_popcount(Q0 | Z));
        uint32_t Qrep = Z | (Q0 & ~D.Nplus(Z));
        if (D.is_qk_full(Qrep)) r.best_rep = min(r.best_rep, __builtin_popcount(Qrep));
        uint32_t H = all & ~D.Nplus_closed(Q0);
        vector<uint32_t> qH;
        enum_qks(D, H, qH, 500);
        for (uint32_t QH : qH) {
            uint32_t QY = QH | (Q0 & ~D.Nplus(QH));
            r.best_H = min(r.best_H, __builtin_popcount(QY));
        }
    }
    if (compute_all) {
        vector<uint32_t> qAll;
        enum_qks(D, all, qAll, 5000);
        for (uint32_t Q : qAll) r.best_all = min(r.best_all, __builtin_popcount(Q));
    }
    return r;
}

void print_digraph(const Digraph& D, int s_sz) {
    cout << "Digraph n=" << D.n << " |S|=" << s_sz << " |R|=" << (D.n - s_sz) << ":\n";
    for (int i = 0; i < D.n; ++i) {
        cout << "  " << i << (i < s_sz ? "(S)" : "(R)") << " ->";
        for (int j = 0; j < D.n; ++j) if (D.has_arc(i, j)) cout << " " << j;
        cout << "\n";
    }
}

int main() {
    mt19937 rng(12345);
    cout << "=== SA Attack on S-seeded QKs when |R| > n/2 (n=7..13) ===" << endl;
    for (int n = 7; n <= 13; n += 2) {
        int half = n / 2;
        int s_sz = half;
        for (int oriented = 1; oriented >= 0; --oriented) {
            bool found_rep_H = false;
            for (int restart = 0; restart < 40 && !found_rep_H; ++restart) {
                Digraph D(n);
                for (int i = 0; i < s_sz; ++i)
                    D.add_arc(i, (i + 1) % s_sz);
                for (int j = s_sz; j < n; ++j)
                    D.add_arc(j % s_sz, j);
                for (int i = 0; i < s_sz; ++i)
                    for (int j = s_sz; j < n; ++j)
                        if (!D.has_arc(i, j) && (rng() % 3 == 0)) D.add_arc(j, i);

                auto score = [&](const Digraph& G) -> int {
                    SEval e = eval_S(G, s_sz, false);
                    int m = min(e.best_rep, e.best_H);
                    return m * 100 + min(e.best_safe, 20) * 5 + min(e.best_pure, 20);
                };
                int cur_sc = score(D);
                for (int step = 0; step < 600; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || (u >= s_sz && v >= s_sz)) continue;
                    Digraph D2 = D;
                    if (D2.has_arc(u, v)) D2.del_arc(u, v);
                    else {
                        D2.add_arc(u, v);
                        if (oriented && D2.has_arc(v, u)) D2.del_arc(v, u);
                    }
                    if (!D2.is_source_free()) continue;
                    int sc2 = score(D2);
                    if (sc2 >= cur_sc || (rng() % 100 < 5)) {
                        D = D2; cur_sc = sc2;
                        if (cur_sc / 100 > half) {
                            SEval e = eval_S(D, s_sz, true);
                            if (min(e.best_rep, e.best_H) > half) {
                                cout << "[FOUND!] n=" << n << " oriented=" << oriented
                                     << " half=" << half
                                     << " pure=" << e.best_pure
                                     << " safe=" << e.best_safe
                                     << " rep=" << e.best_rep
                                     << " H=" << e.best_H
                                     << " true_min_QK=" << e.best_all << "\n";
                                print_digraph(D, s_sz);
                                found_rep_H = true;
                                break;
                            }
                        }
                    }
                }
            }
            if (!found_rep_H) {
                cout << "n=" << n << " oriented=" << oriented << ": 0 failures for min(rep, H)\n";
            }
        }
    }
    return 0;
}
