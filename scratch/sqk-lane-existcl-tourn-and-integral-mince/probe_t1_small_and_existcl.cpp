#include <bits/stdc++.h>
using namespace std;

inline uint64_t compute_kings(int n, const uint64_t* adj, uint64_t M) {
    uint64_t kings = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t reach = (1ULL << u) | (adj[u] & M);
        uint64_t out1 = adj[u] & M;
        while (out1) {
            int y = __builtin_ctzll(out1);
            out1 &= out1 - 1;
            reach |= (adj[y] & M);
        }
        if ((reach & M) == M) kings |= (1ULL << u);
    }
    return kings;
}

struct Res {
    double exist, r1, r_in, r_minB;
    int kstar, B_sz, G_sz;
    bool unique_kstar;
};

Res eval_t(int n, const uint64_t* adj, const vector<double>& w) {
    double W = 0;
    for (int i = 0; i < n; ++i) W += w[i];
    vector<double> cov(n);
    int kstar = 0;
    for (int i = 0; i < n; ++i) {
        double c = w[i];
        uint64_t m = adj[i];
        while (m) { int j = __builtin_ctzll(m); m &= m - 1; c += w[j]; }
        cov[i] = c / W;
        if (cov[i] > cov[kstar] + 1e-12) kstar = i;
    }
    int kstar_cnt = 0;
    for (int i = 0; i < n; ++i) if (fabs(cov[i] - cov[kstar]) < 1e-9) kstar_cnt++;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<double> bl(n, 0.0);
    double exist = -1;
    for (int v = 0; v < n; ++v) {
        uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
        double b = 0;
        if (Hv == 0) b = cov[v];
        else {
            uint64_t K = compute_kings(n, adj, Hv);
            while (K) { int u = __builtin_ctzll(K); K &= K - 1; if (cov[u] > b) b = cov[u]; }
        }
        bl[v] = b;
        if (b > exist) exist = b;
    }
    double r1 = -1, r_in = -1;
    for (int v = 0; v < n; ++v) {
        if (v == kstar || ((adj[kstar] >> v) & 1ULL)) r1 = max(r1, bl[v]);
        if (v == kstar || ((adj[v] >> kstar) & 1ULL)) r_in = max(r_in, bl[v]);
    }
    uint64_t B = 0;
    int B_sz = 0, G_sz = 0;
    for (int v = 0; v < n; ++v) {
        if (cov[v] < 0.5 - 1e-12) { B |= (1ULL << v); B_sz++; }
        else G_sz++;
    }
    double r_minB = 1.0;
    if (B_sz > 0) {
        int min_in = 1e9;
        vector<int> inB(n, 0);
        for (int u = 0; u < n; ++u) {
            if (!((B >> u) & 1ULL)) continue;
            uint64_t m = adj[u] & B;
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; inB[v]++; }
        }
        for (int v = 0; v < n; ++v) if ((B >> v) & 1ULL) min_in = min(min_in, inB[v]);
        r_minB = -1;
        for (int v = 0; v < n; ++v) if (((B >> v) & 1ULL) && inB[v] == min_in) r_minB = max(r_minB, bl[v]);
    }
    return {exist, r1, r_in, r_minB, kstar, B_sz, G_sz, kstar_cnt == 1};
}

// Search for smallest n breaking R_in (mode=0) or R_min_inB (mode=1)
void find_smallest(int mode, const string& name, int n_min, int n_max) {
    cout << "=== Finding smallest counterexample for " << name << " ===" << endl;
    mt19937_64 rng(42 + mode * 999);
    for (int n = n_min; n <= n_max; ++n) {
        double best = 1e9;
        vector<uint64_t> badj(n);
        vector<double> bw(n);
        Res bres{};
        int restarts = (n <= 8) ? 80 : 30;
        int iters = (n <= 8) ? 2000 : 4000;
        for (int r = 0; r < restarts; ++r) {
            vector<uint64_t> adj(n, 0);
            vector<double> w(n, 0.0);
            int c = 1 + (rng() % n);
            for (int i = 0; i < c; ++i) w[i] = 1 + (rng() % 10);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);
            auto gv = [&](const Res& x) { return mode == 0 ? x.r_in : x.r_minB; };
            Res cur = eval_t(n, adj.data(), w);
            double cv = gv(cur);
            if (cv < best) { best = cv; badj = adj; bw = w; bres = cur; }
            for (int it = 0; it < iters; ++it) {
                double temp = 0.05 * pow(0.01, (double)it / iters);
                if (rng() % 5 < 4) {
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    Res nxt = eval_t(n, adj.data(), w);
                    double nv = gv(nxt);
                    if (nv <= cv || uniform_real_distribution<double>(0,1)(rng) < exp(-(nv-cv)/temp)) {
                        cv = nv; cur = nxt;
                        if (cv < best) { best = cv; badj = adj; bw = w; bres = cur; }
                    } else {
                        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    }
                } else {
                    int u = rng() % n;
                    double ow = w[u];
                    double nw = (rng() % 3 == 0) ? 0.0 : (double)(1 + (rng() % 15));
                    double tot = 0; for (double x : w) tot += x;
                    if (tot - ow + nw < 0.5) continue;
                    w[u] = nw;
                    Res nxt = eval_t(n, adj.data(), w);
                    double nv = gv(nxt);
                    if (nv <= cv || uniform_real_distribution<double>(0,1)(rng) < exp(-(nv-cv)/temp)) {
                        cv = nv; cur = nxt;
                        if (cv < best) { best = cv; badj = adj; bw = w; bres = cur; }
                    } else w[u] = ow;
                }
            }
            if (best < 0.499) break;
        }
        cout << "  n=" << n << ": min_" << name << "=" << fixed << setprecision(5) << best
             << " (exist=" << bres.exist << ", |G|=" << bres.G_sz << ", |B|=" << bres.B_sz << ")" << endl;
        if (best < 0.499) {
            cout << "    FOUND at n=" << n << "! w=[";
            for (int i = 0; i < n; ++i) cout << (i ? "," : "") << (long long)llround(bw[i]);
            cout << "] adj=[";
            for (int i = 0; i < n; ++i) cout << (i ? "," : "") << badj[i];
            cout << "]\n";
            break;
        }
    }
}

// Also test a greedy-killer-count objective for Exist-CL!
// Objective: count how many vertices v in V(T) have best_lift(v) >= 0.5!
// Minimizing (# succeeding pivots) + 0.01 * sum(max(0, best_lift(v) - 0.49)) is MUCH smoother than min(max(best_lift))!
void attack_exist_cl_smooth(int n, int core, int iters, int restarts, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_succ = n + 1;
    double best_max = 1.0;
    vector<uint64_t> badj(n);
    vector<double> bw(n);

    auto score = [&](const uint64_t* adj, const vector<double>& w, int& succ_out, double& max_out) {
        double W = 0; for (int i = 0; i < n; ++i) W += w[i];
        vector<double> cov(n);
        for (int i = 0; i < n; ++i) {
            double c = w[i]; uint64_t m = adj[i];
            while (m) { int j = __builtin_ctzll(m); m &= m - 1; c += w[j]; }
            cov[i] = c / W;
        }
        uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        int succ = 0;
        double mx = 0.0, excess = 0.0;
        for (int v = 0; v < n; ++v) {
            uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
            double b = 0;
            if (Hv == 0) b = cov[v];
            else {
                uint64_t K = compute_kings(n, adj, Hv);
                while (K) { int u = __builtin_ctzll(K); K &= K - 1; if (cov[u] > b) b = cov[u]; }
            }
            if (b >= 0.5 - 1e-12) { succ++; excess += (b - 0.5); }
            if (b > mx) mx = b;
        }
        succ_out = succ;
        max_out = mx;
        return (double)succ + 0.5 * excess;
    };

    for (int r = 0; r < restarts; ++r) {
        vector<uint64_t> adj(n, 0);
        vector<double> w(n, 0.0);
        // Seed core with Paley P_7 if core == 7 and r % 2 == 0
        for (int i = 0; i < core; ++i) w[i] = 1.0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rng() & 1) adj[i] |= (1ULL << j);
                else adj[j] |= (1ULL << i);
        if (core == 7 && r % 2 == 0) {
            int qr[7] = {0,1,1,0,1,0,0};
            for (int i = 0; i < 7; ++i) {
                adj[i] &= ~((1ULL << 7) - 1ULL);
                for (int j = 0; j < 7; ++j) if (i != j && qr[(j - i + 7) % 7]) adj[i] |= (1ULL << j);
            }
        }
        int cs; double cm;
        double cv = score(adj.data(), w, cs, cm);
        if (cs < best_succ || (cs == best_succ && cm < best_max)) {
            best_succ = cs; best_max = cm; badj = adj; bw = w;
        }
        for (int it = 0; it < iters; ++it) {
            double temp = 1.5 * pow(0.02, (double)it / iters);
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            int ns; double nm;
            double nv = score(adj.data(), w, ns, nm);
            if (nv <= cv || uniform_real_distribution<double>(0,1)(rng) < exp(-(nv-cv)/temp)) {
                cv = nv; cs = ns; cm = nm;
                if (cs < best_succ || (cs == best_succ && cm < best_max)) {
                    best_succ = cs; best_max = cm; badj = adj; bw = w;
                }
            } else {
                adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            }
        }
    }
    cout << "[Smooth Exist-CL] n=" << n << " core=" << core
         << " min_succ_pivots=" << best_succ << "/" << n
         << " best_max_lift=" << fixed << setprecision(5) << best_max << endl;
    if (best_succ == 0) {
        cout << "  *** EXIST-CL COUNTEREXAMPLE FOUND AT n=" << n << " ***\n";
        cout << "  w=["; for (int i=0;i<n;++i) cout<<(i?",":"")<<(long long)llround(bw[i]);
        cout << "] adj=["; for (int i=0;i<n;++i) cout<<(i?",":"")<<badj[i]; cout << "]\n";
    }
}

int main() {
    find_smallest(0, "R_in", 3, 10);
    find_smallest(1, "R_min_inB", 3, 14);
    cout << "=== Smooth-Objective Attack on Exist-CL (minimizing # succeeding pivots) ===" << endl;
    attack_exist_cl_smooth(15, 7, 15000, 12, 7001);
    attack_exist_cl_smooth(21, 7, 15000, 12, 7002);
    attack_exist_cl_smooth(28, 7, 15000, 10, 7003);
    attack_exist_cl_smooth(35, 7, 15000, 8, 7004);
    attack_exist_cl_smooth(35, 11, 15000, 8, 7005);
    return 0;
}
