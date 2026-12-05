#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> adj;
};

static bool is_sc(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    for (int s = 0; s < n; s++) {
        uint32_t vis = 1u << s, fr = vis;
        while (fr) {
            uint32_t nxt = 0, f = fr;
            while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= D.adj[u]; }
            nxt &= ~vis; vis |= nxt; fr = nxt;
        }
        if (vis != full) return false;
    }
    return true;
}

static int weighted_king(const Digraph &D, uint32_t mask, const vector<double> &w) {
    int best = -1, best_deg = -1;
    double best_w = -1.0;
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        uint32_t cov = (D.adj[u] & mask) | (1u << u);
        double cw = 0.0;
        uint32_t t = cov;
        while (t) { int x = __builtin_ctz(t); t &= t - 1; cw += w[x]; }
        int deg = __builtin_popcount(cov);
        if (cw > best_w + 1e-12 || (fabs(cw - best_w) <= 1e-12 && deg > best_deg)) {
            best_w = cw; best_deg = deg; best = u;
        }
    }
    return best;
}

// Best king k in D[nb] maximizing FULL coverage w(N^+_D[{u, k}])!
static int best_full_king_in_nb(const Digraph &D, int u, uint32_t nb, const vector<uint32_t> &c1, const vector<double> &w) {
    int best = -1, best_deg = -1;
    double best_w = -1.0;
    uint32_t m = nb;
    while (m) {
        int k = __builtin_ctz(m); m &= m - 1;
        // Check k is a king of D[nb]
        uint32_t k1 = (D.adj[k] & nb) | (1u << k);
        uint32_t k2 = k1, t = D.adj[k] & nb;
        while (t) { int x = __builtin_ctz(t); t &= t - 1; k2 |= (D.adj[x] & nb); }
        if (k2 != nb) continue;
        uint32_t cov = c1[u] | c1[k];
        double cw = 0.0;
        t = cov;
        while (t) { int x = __builtin_ctz(t); t &= t - 1; cw += w[x]; }
        int deg = __builtin_popcount(cov);
        if (cw > best_w + 1e-12 || (fabs(cw - best_w) <= 1e-12 && deg > best_deg)) {
            best_w = cw; best_deg = deg; best = k;
        }
    }
    return best;
}

int main() {
    mt19937_64 rng(2026120599ULL);
    long long total_non_qk = 0;
    long long kr1_ok = 0, kr1_lowcov = 0, kr1_notqk = 0;
    long long krfull_ok = 0, krfull_lowcov = 0, krfull_notqk = 0;
    long long iter_kr_ok = 0, iter_kr_fail = 0;
    long long iter_full_ok = 0, iter_full_fail = 0;

    for (int trial = 0; trial < 30000; trial++) {
        int n = 6 + (trial % 7); // 6..12
        // Force a C_3 in N_Gbar(0) on {1,2,3}
        vector<uint32_t> g(n, 0);
        for (int b : {1, 2, 3}) { g[0] |= (1u << b); g[b] |= 1u; }
        vector<pair<int,int>> edges;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if (i == 0 && j <= 3) continue;
                if (i >= 1 && i <= 3 && j <= 3) continue;
                edges.push_back({i, j});
            }
        shuffle(edges.begin(), edges.end(), rng);
        double dens = (trial % 3 == 0) ? 1.0 : ((trial % 3 == 1) ? 0.7 : 0.35);
        uniform_real_distribution<double> uni(0.0, 1.0);
        for (auto [u, v] : edges)
            if ((g[u] & g[v]) == 0 && uni(rng) <= dens) { g[u] |= (1u << v); g[v] |= (1u << u); }

        Digraph D{n, vector<uint32_t>(n, 0)};
        D.adj[1] |= (1u << 2); D.adj[2] |= (1u << 3); D.adj[3] |= (1u << 1);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                if ((g[u] >> v) & 1) continue;
                if (u >= 1 && u <= 3 && v <= 3) continue;
                if (rng() & 1) D.adj[u] |= (1u << v);
                else D.adj[v] |= (1u << u);
            }
        if (!is_sc(D)) continue;

        uint32_t full = (1u << n) - 1;
        vector<uint32_t> c1(n), c2(n), nonadj(n);
        for (int u = 0; u < n; u++) {
            c1[u] = D.adj[u] | (1u << u);
            uint32_t ad = D.adj[u];
            for (int v = 0; v < n; v++) if ((D.adj[v] >> u) & 1) ad |= (1u << v);
            nonadj[u] = full & ~(ad | (1u << u));
        }
        for (int u = 0; u < n; u++) {
            uint32_t r = c1[u], m = D.adj[u];
            while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= D.adj[v]; }
            c2[u] = r;
        }

        // Generate adversarial weight: ~0.51 on {1,2,3}, ~0.48 on N^-(0), ~0.01 on rest
        vector<double> w(n, 0.0);
        if (trial % 2 == 0) {
            w[1] = 17; w[2] = 17; w[3] = 17;
            int cnt_in0 = 0;
            for (int v = 4; v < n; v++) if ((D.adj[v] >> 0) & 1) cnt_in0++;
            for (int v = 4; v < n; v++) {
                if ((D.adj[v] >> 0) & 1) w[v] = (cnt_in0 > 0) ? (48.0 / cnt_in0) : 1.0;
                else w[v] = 0.1;
            }
            w[0] = 0.1;
        } else {
            for (int v = 0; v < n; v++) w[v] = 1.0 + (rng() % 50);
            w[1] += 30; w[2] += 30; w[3] += 30;
        }
        double sw = accumulate(w.begin(), w.end(), 0.0);
        for (double &x : w) x /= sw;

        // Find IS-maximizer S
        double best_sw = -1.0; int best_sd = -1; uint32_t best_S = 0;
        for (int u = 0; u < n; u++) {
            uint32_t cov = c1[u];
            double cw = 0.0; uint32_t t = cov;
            while (t) { int x = __builtin_ctz(t); t &= t - 1; cw += w[x]; }
            int d = __builtin_popcount(cov);
            if (cw > best_sw + 1e-12 || (fabs(cw - best_sw) <= 1e-12 && d > best_sd)) {
                best_sw = cw; best_sd = d; best_S = (1u << u);
            }
            uint32_t m = nonadj[u] >> (u + 1);
            int base = u + 1;
            while (m) {
                int v = base + __builtin_ctz(m); m &= m - 1;
                uint32_t cov2 = c1[u] | c1[v];
                double cw2 = 0.0; uint32_t t2 = cov2;
                while (t2) { int x = __builtin_ctz(t2); t2 &= t2 - 1; cw2 += w[x]; }
                int d2 = __builtin_popcount(cov2);
                if (cw2 > best_sw + 1e-12 || (fabs(cw2 - best_sw) <= 1e-12 && d2 > best_sd)) {
                    best_sw = cw2; best_sd = d2; best_S = (1u << u) | (1u << v);
                }
            }
        }
        auto two_cov_mask = [&](uint32_t S) {
            uint32_t r = 0, m = S;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= c2[u]; }
            return r;
        };
        auto one_cov_w = [&](uint32_t S) {
            uint32_t r = 0, m = S;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= c1[u]; }
            double cw = 0.0;
            while (r) { int x = __builtin_ctz(r); r &= r - 1; cw += w[x]; }
            return cw;
        };
        if (two_cov_mask(best_S) == full) continue;
        total_non_qk++;

        // 1-step standard KR
        uint32_t U = full & ~two_cov_mask(best_S);
        int ustar = weighted_king(D, U, w);
        uint32_t nb = nonadj[ustar];
        uint32_t kr1 = (nb == 0) ? (1u << ustar) : ((1u << ustar) | (1u << weighted_king(D, nb, w)));
        bool qk1 = (two_cov_mask(kr1) == full);
        double cov1 = one_cov_w(kr1);
        if (!qk1) kr1_notqk++;
        if (cov1 < 0.5 - 1e-9) kr1_lowcov++;
        if (qk1 && cov1 >= 0.5 - 1e-9) kr1_ok++;

        // 1-step full-coverage king KR
        uint32_t krfull = (nb == 0) ? (1u << ustar) : ((1u << ustar) | (1u << best_full_king_in_nb(D, ustar, nb, c1, w)));
        bool qkf = (two_cov_mask(krfull) == full);
        double covf = one_cov_w(krfull);
        if (!qkf) krfull_notqk++;
        if (covf < 0.5 - 1e-9) krfull_lowcov++;
        if (qkf && covf >= 0.5 - 1e-9) krfull_ok++;

        // Iterated standard KR
        auto run_iter = [&](bool use_full) {
            uint32_t cur = use_full ? krfull : kr1;
            set<uint32_t> seen = {best_S, cur};
            for (int step = 0; step < 12; step++) {
                if (two_cov_mask(cur) == full && one_cov_w(cur) >= 0.5 - 1e-9) return true;
                if (two_cov_mask(cur) == full) return false; // QK but low cov
                uint32_t R = full & ~two_cov_mask(cur);
                int rstar = weighted_king(D, R, w);
                uint32_t rnb = nonadj[rstar];
                uint32_t nxt = (rnb == 0) ? (1u << rstar) :
                    ((1u << rstar) | (1u << (use_full ? best_full_king_in_nb(D, rstar, rnb, c1, w) : weighted_king(D, rnb, w))));
                if (seen.count(nxt)) return false;
                seen.insert(nxt);
                cur = nxt;
            }
            return false;
        };
        if (run_iter(false)) iter_kr_ok++; else iter_kr_fail++;
        if (run_iter(true)) iter_full_ok++; else iter_full_fail++;
    }
    cout << "total_non_qk=" << total_non_qk << "\n";
    cout << "1-step std KR:  ok=" << kr1_ok << " notqk=" << kr1_notqk << " lowcov=" << kr1_lowcov << "\n";
    cout << "1-step full KR: ok=" << krfull_ok << " notqk=" << krfull_notqk << " lowcov=" << krfull_lowcov << "\n";
    cout << "iter std KR:    ok=" << iter_kr_ok << " fail=" << iter_kr_fail << "\n";
    cout << "iter full KR:   ok=" << iter_full_ok << " fail=" << iter_full_fail << "\n";
    return 0;
}
