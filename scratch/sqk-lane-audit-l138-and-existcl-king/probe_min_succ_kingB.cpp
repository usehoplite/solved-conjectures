#include <bits/stdc++.h>
using namespace std;

inline uint64_t compute_kings(const uint64_t* adj, uint64_t M) {
    uint64_t kings = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t out1 = adj[u] & M;
        uint64_t reach = (1ULL << u) | out1;
        uint64_t t = out1;
        while (t) {
            int y = __builtin_ctzll(t);
            t &= t - 1;
            reach |= (adj[y] & M);
        }
        if ((reach & M) == M) kings |= (1ULL << u);
    }
    return kings;
}

inline uint64_t compute_src_scc(const uint64_t* adj, uint64_t M) {
    if (M == 0) return 0;
    uint64_t src = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t vis = (1ULL << u);
        uint64_t q = vis;
        while (q) {
            int x = __builtin_ctzll(q);
            q &= q - 1;
            uint64_t nxt = (adj[x] & M) & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis == M) src |= (1ULL << u);
    }
    return src;
}

struct Eval3 {
    int64_t W;
    int G_sz, B_sz, srcB_sz, kingB_sz;
    int succ_kingB, succ_srcB, succ_exist;
    int64_t best_kingB, best_srcB, best_exist;
    int unk_kingB;
};

Eval3 eval3(int n, const uint64_t* adj, const int64_t* w) {
    Eval3 r{};
    int64_t W = 0;
    for (int i = 0; i < n; ++i) W += w[i];
    r.W = W;
    int64_t cov[64];
    uint64_t G = 0, B = 0;
    for (int i = 0; i < n; ++i) {
        int64_t c = w[i];
        uint64_t m = adj[i];
        while (m) { int j = __builtin_ctzll(m); m &= m - 1; c += w[j]; }
        cov[i] = c;
        if (2 * c >= W) G |= (1ULL << i);
        else B |= (1ULL << i);
    }
    r.G_sz = __builtin_popcountll(G);
    r.B_sz = __builtin_popcountll(B);
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t srcB = compute_src_scc(adj, B);
    uint64_t kingB = compute_kings(adj, B);
    r.srcB_sz = __builtin_popcountll(srcB);
    r.kingB_sz = __builtin_popcountll(kingB);
    r.best_kingB = r.best_srcB = r.best_exist = -1;

    for (int v = 0; v < n; ++v) {
        uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
        int64_t bl = 0;
        int gk = 0;
        if (Hv == 0) {
            bl = cov[v];
            gk = ((G >> v) & 1ULL) ? 1 : 0;
        } else {
            uint64_t Kv = compute_kings(adj, Hv);
            gk = __builtin_popcountll(Kv & G);
            uint64_t t = Kv;
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                if (cov[u] > bl) bl = cov[u];
            }
        }
        bool ok = (2 * bl >= W);
        if (ok) r.succ_exist++;
        if (bl > r.best_exist) r.best_exist = bl;
        if ((srcB >> v) & 1ULL) {
            if (ok) r.succ_srcB++;
            if (bl > r.best_srcB) r.best_srcB = bl;
        }
        if ((kingB >> v) & 1ULL) {
            if (ok) r.succ_kingB++;
            if (bl > r.best_kingB) r.best_kingB = bl;
            r.unk_kingB += gk;
        }
    }
    return r;
}

int main() {
    mt19937_64 rng(142142142ULL);
    for (int n : {12, 14, 16, 18, 20, 24}) {
        int min_sk = n, min_ss = n, min_se = n;
        int best_ks = 0, best_src = 0, best_g = 0;
        double min_rk = 1.0;

        for (int r = 0; r < 40; ++r) {
            uint64_t adj[64] = {};
            int64_t w[64] = {};
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);
            int g_init = min(7, n - 7);
            for (int i = 0; i < g_init; ++i) w[i] = 10 + (rng() % 15);
            for (int i = g_init; i < n; ++i) w[i] = (r % 2 == 0) ? 0 : (rng() % 4);
            if (accumulate(w, w + n, 0LL) == 0) w[0] = 1;

            Eval3 cur = eval3(n, adj, w);
            auto sc = [&](const Eval3& e) -> double {
                if (e.srcB_sz < 7) return 100.0 + (7 - e.srcB_sz) * 15.0;
                return 3.0 * e.succ_kingB + 0.5 * e.unk_kingB + 0.5 * e.succ_srcB + (double)e.best_kingB / (double)e.W;
            };
            double cur_sc = sc(cur);

            for (int step = 0; step < 18000; ++step) {
                double T = 1.5 * pow(0.01 / 1.5, (double)step / 18000.0);
                if ((rng() % 10) < 7) {
                    int u = rng() % n;
                    int v = rng() % (n - 1);
                    if (v >= u) v++;
                    adj[u] ^= (1ULL << v);
                    adj[v] ^= (1ULL << u);
                    Eval3 nxt = eval3(n, adj, w);
                    double nxt_sc = sc(nxt);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                    } else {
                        adj[u] ^= (1ULL << v);
                        adj[v] ^= (1ULL << u);
                    }
                } else {
                    int u = rng() % n;
                    int64_t ow = w[u];
                    int64_t nw = max<int64_t>(0, ow + (int64_t)(rng() % 9) - 4);
                    if (rng() % 5 == 0) nw = 0;
                    w[u] = nw;
                    if (cur.W - ow + nw == 0) { w[u] = ow; continue; }
                    Eval3 nxt = eval3(n, adj, w);
                    double nxt_sc = sc(nxt);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                    } else {
                        w[u] = ow;
                    }
                }
                if (cur.srcB_sz >= 7) {
                    double rk = (double)cur.best_kingB / (double)cur.W;
                    if (rk < min_rk) min_rk = rk;
                    if (cur.succ_kingB < min_sk) {
                        min_sk = cur.succ_kingB;
                        best_ks = cur.kingB_sz;
                        best_src = cur.srcB_sz;
                        best_g = cur.G_sz;
                    }
                    if (cur.succ_srcB < min_ss) min_ss = cur.succ_srcB;
                    if (cur.succ_exist < min_se) min_se = cur.succ_exist;
                    if (cur.succ_kingB == 0) {
                        cout << "!!! COUNTEREXAMPLE TO King(T[B]) at n=" << n
                             << " G=" << cur.G_sz << " B=" << cur.B_sz
                             << " srcB=" << cur.srcB_sz << " kingB=" << cur.kingB_sz
                             << " best_kingB=" << cur.best_kingB << "/" << cur.W
                             << " succ_srcB=" << cur.succ_srcB << " succ_exist=" << cur.succ_exist << " !!!\n";
                        cout << "w=["; for(int i=0;i<n;i++) cout<<w[i]<<(i+1<n?",":""); cout<<"]\n";
                        cout << "adj=["; for(int i=0;i<n;i++) cout<<adj[i]<<"ULL"<<(i+1<n?",":""); cout<<"]\n";
                        return 0;
                    }
                }
            }
        }
        cout << "n=" << n << " (srcB>=7): min_succ_kingB=" << min_sk << " (at kingB=" << best_ks
             << ", srcB=" << best_src << ", G=" << best_g << "), min_succ_srcB=" << min_ss
             << ", min_succ_exist=" << min_se << ", min_best_kingB=" << fixed << setprecision(4) << min_rk << "\n" << flush;
    }
    return 0;
}
