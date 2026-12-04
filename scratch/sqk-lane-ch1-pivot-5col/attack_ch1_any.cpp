#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (inn[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; ++i) if (out[i] & inn[i]) return false;
        return true;
    }
};

struct QKResult {
    vector<u64> qks;
    bool capped = false;
    vector<u64> r2;
};

QKResult enumerate_qks(const Digraph &D, int cap = 500000) {
    int n = D.n;
    u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) {
            int j = __builtin_ctzll(o);
            o &= o - 1;
            r |= D.out[j];
        }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.undir[i];
    }
    QKResult res;
    res.r2 = r2;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if ((int)res.qks.size() >= cap) { res.capped = true; return; }
        if (cov == all_m) {
            res.qks.push_back(cur);
        }
        if (v >= n) return;
        u64 rem = avail & (~((1ULL << v) - 1));
        if (cov != all_m) {
            u64 mc = cov, t = rem;
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                mc |= r2[u];
            }
            if (mc != all_m) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        self(self, u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, all_m);
    return res;
}

struct CH1Info {
    int max_def = -1000;
    int sum_pos_def = 0;
    int num_clusters = 0;
    u64 worst_A = 0, worst_B1 = 0;
};

CH1Info eval_ch1(const Digraph &D, u64 Q) {
    CH1Info info;
    u64 rem = Q;
    while (rem) {
        int s = __builtin_ctzll(rem);
        u64 comp = (1ULL << s);
        u64 front = comp;
        rem &= ~comp;
        while (front) {
            u64 b1 = 0, t = front;
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                b1 |= D.undir[u];
            }
            u64 nxt = 0;
            u64 r = rem;
            while (r) {
                int v = __builtin_ctzll(r);
                r &= r - 1;
                if (D.undir[v] & b1) nxt |= (1ULL << v);
            }
            comp |= nxt;
            rem &= ~nxt;
            front = nxt;
        }
        u64 b1 = 0, t = comp;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            b1 |= D.undir[u];
        }
        b1 &= ~comp;
        int szA = __builtin_popcountll(comp);
        int szB = __builtin_popcountll(b1);
        int def = szA - szB;
        info.num_clusters++;
        if (def > 0) info.sum_pos_def += def;
        if (def > info.max_def) {
            info.max_def = def;
            info.worst_A = comp;
            info.worst_B1 = b1;
        }
    }
    return info;
}

int eval_hd3_def(const Digraph &D, u64 Q) {
    int n = D.n;
    u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 vmq = all_m & ~Q;
    vector<u64> nb(n, 0);
    u64 tq = Q;
    while (tq) {
        int i = __builtin_ctzll(tq);
        tq &= tq - 1;
        u64 d1 = D.undir[i];
        u64 d2 = d1, t = d1;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; d2 |= D.undir[j]; }
        u64 d3 = d2; t = d2;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; d3 |= D.undir[j]; }
        nb[i] = d3 & vmq;
    }
    vector<int> mr(n, -1);
    auto aug = [&](auto &&self, int u, u64 &vis) -> bool {
        u64 cand = nb[u] & ~vis;
        while (cand) {
            int v = __builtin_ctzll(cand);
            cand &= cand - 1;
            vis |= (1ULL << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) {
                mr[v] = u;
                return true;
            }
        }
        return false;
    };
    int m = 0;
    tq = Q;
    while (tq) {
        int u = __builtin_ctzll(tq);
        tq &= tq - 1;
        u64 vis = 0;
        if (aug(aug, u, vis)) m++;
    }
    return __builtin_popcountll(Q) - m;
}

Digraph make_ch1_gadget(int a_sz, int b2_sz, int leaf_sz) {
    int n = 3 + leaf_sz + 2 + a_sz + b2_sz;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int off_L0 = 3;
    for (int i = 0; i < leaf_sz; ++i) D.add_arc(0, off_L0 + i);
    int b1 = off_L0 + leaf_sz;
    int b2 = b1 + 1;
    D.add_arc(1, b1);
    D.add_arc(b1, b2);
    int off_A = b2 + 1;
    for (int i = 0; i < a_sz; ++i) {
        D.add_arc(b1, off_A + i);
        D.add_arc(off_A + i, b2);
    }
    int off_T = off_A + a_sz;
    for (int i = 0; i < b2_sz; ++i) D.add_arc(b2, off_T + i);
    return D;
}

void run_sa_ch1_any(int n, bool allow_digons, int restarts, int steps, int seed) {
    mt19937_64 rng(seed);
    int best_good = 1e9;
    int best_min_def = -1000;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        double p = 0.12 + 0.15 * (r % 3);
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                if (i == j) continue;
                if (!allow_digons && ((D.out[j] >> i) & 1)) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p) D.add_arc(i, j);
            }
        }
        auto score = [&](const Digraph &G) -> pair<int, int> {
            auto qr = enumerate_qks(G, 5000);
            if (qr.capped) return {5000, -10};
            int good = 0;
            int min_max_def = 1000;
            for (u64 q : qr.qks) {
                auto info = eval_ch1(G, q);
                if (info.max_def <= 0) good++;
                if (info.max_def < min_max_def) min_max_def = info.max_def;
            }
            return {good, -min_max_def};
        };
        auto cur_sc = score(D);
        double temp = 2.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            Digraph G = D;
            bool has = (G.out[u] >> v) & 1;
            if (has) {
                G.out[u] &= ~(1ULL << v);
                G.inn[v] &= ~(1ULL << u);
                if (!((G.out[v] >> u) & 1)) {
                    G.undir[u] &= ~(1ULL << v);
                    G.undir[v] &= ~(1ULL << u);
                }
            } else {
                if (!allow_digons && ((G.out[v] >> u) & 1)) {
                    G.out[v] &= ~(1ULL << u);
                    G.inn[u] &= ~(1ULL << v);
                }
                G.add_arc(u, v);
            }
            if (!G.is_source_free()) continue;
            auto nxt_sc = score(G);
            double diff = (nxt_sc.first - cur_sc.first) + 0.1 * (nxt_sc.second - cur_sc.second);
            if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / temp)) {
                D = G;
                cur_sc = nxt_sc;
                if (cur_sc.first < best_good || (cur_sc.first == best_good && -cur_sc.second > best_min_def)) {
                    best_good = cur_sc.first;
                    best_min_def = -cur_sc.second;
                    bestD = D;
                    if (best_good == 0) {
                        cout << "!!! COUNTEREXAMPLE TO C_H1_any FOUND at n=" << n
                             << " digons=" << allow_digons << " min_def=" << best_min_def << " !!!\n";
                        for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i + 1 == n ? "\n" : ",");
                        return;
                    }
                }
            }
            temp *= 0.996;
        }
    }
    cout << "SA n=" << n << " digons=" << allow_digons
         << ": best_good_C_H1_QKs=" << best_good << " best_min_max_def=" << best_min_def << "\n";
}

int main() {
    auto Dg = make_ch1_gadget(3, 4, 4);
    auto qr = enumerate_qks(Dg);
    int min_sz = 1e9, min_cnt = 0, min_ch1 = 0, any_ch1 = 0, any_hd3 = 0, min_hd3 = 0;
    for (u64 q : qr.qks) min_sz = min(min_sz, (int)__builtin_popcountll(q));
    for (u64 q : qr.qks) {
        int sz = __builtin_popcountll(q);
        bool ch1 = (eval_ch1(Dg, q).max_def <= 0);
        bool hd3 = (eval_hd3_def(Dg, q) == 0);
        if (ch1) any_ch1++;
        if (hd3) any_hd3++;
        if (sz == min_sz) {
            min_cnt++;
            if (ch1) min_ch1++;
            if (hd3) min_hd3++;
        }
    }
    cout << "Gadget(3,4,4) n=" << Dg.n << " sf=" << Dg.is_source_free() << " ori=" << Dg.is_oriented()
         << " #QKs=" << qr.qks.size() << " min_sz=" << min_sz << " min_cnt=" << min_cnt
         << " min_ch1=" << min_ch1 << " any_ch1=" << any_ch1
         << " min_hd3=" << min_hd3 << " any_hd3=" << any_hd3 << "\n";

    int shown = 0;
    for (u64 q : qr.qks) {
        if (eval_ch1(Dg, q).max_def <= 0 && shown < 5) {
            cout << "  C_H1-ok QK (sz=" << __builtin_popcountll(q) << "):";
            for (int i = 0; i < Dg.n; ++i) if ((q >> i) & 1) cout << " " << i;
            cout << " hd3_def=" << eval_hd3_def(Dg, q) << "\n";
            shown++;
        }
    }

    for (int n : {8, 10, 12, 14, 16}) {
        run_sa_ch1_any(n, false, 15, 1500, 100 + n);
        run_sa_ch1_any(n, true, 10, 1200, 200 + n);
    }
    return 0;
}
