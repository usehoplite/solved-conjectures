#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    void del_arc(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

struct EvalRes {
    int score;
    int sf_pen, sink_pen, thm21_pen, hit_pen, cd_pen, extra_pen;
};

EvalRes evaluate(const Digraph& D, int min_din=1, int min_dout=1, int max_dout=64) {
    int n = D.n;
    int e = (n % 2 == 0) ? 1 : 0;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    EvalRes er{0, 0, 0, 0, 0, 0, 0};

    for (int v = 0; v < n; ++v) {
        int din = __builtin_popcountll(D.in[v]);
        int dout = __builtin_popcountll(D.out[v]);
        if (din == 0) er.sf_pen += 50;
        else if (din < min_din) er.extra_pen += 20 * (min_din - din);
        if (dout == 0) er.sink_pen += 50;
        else if (dout < min_dout) er.extra_pen += 20 * (min_dout - dout);
        if (dout > max_dout) er.extra_pen += 30 * (dout - max_dout);
    }

    for (int v = 0; v < n; ++v) {
        uint64_t Npv = D.out[v];
        int dout = __builtin_popcountll(Npv);
        if (dout == 0) continue;
        uint64_t H0 = all_mask & ~(Npv | (1ULL << v));
        uint64_t S_init = 0;
        uint64_t tmp = H0;
        while (tmp) {
            int x = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((D.in[x] & H0) == 0) S_init |= (1ULL << x);
        }

        int worst_thm21 = 0, worst_hit = 0, worst_cd = 0;
        for (int mode = 0; mode < 4; ++mode) {
            uint64_t R = H0;
            uint64_t Q0 = 0, P0 = 0;
            while (true) {
                int pick = -1;
                int best_deg = (mode == 2) ? 1000 : -1;
                uint64_t t = R;
                while (t) {
                    int x = __builtin_ctzll(t);
                    t &= t - 1;
                    if ((D.in[x] & R) == 0 && (D.out[x] & R) != 0) {
                        if (mode == 0) { pick = x; break; }
                        else if (mode == 1) { pick = x; }
                        else {
                            int deg = __builtin_popcountll(D.out[x] & R);
                            if (mode == 2 && deg < best_deg) { best_deg = deg; pick = x; }
                            if (mode == 3 && deg > best_deg) { best_deg = deg; pick = x; }
                        }
                    }
                }
                if (pick == -1) break;
                Q0 |= (1ULL << pick);
                uint64_t nbrs = D.out[pick] & R;
                P0 |= nbrs;
                R &= ~(nbrs | (1ULL << pick));
            }
            uint64_t S_iso_all = 0;
            tmp = R;
            while (tmp) {
                int x = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                if ((D.in[x] & R) == 0) S_iso_all |= (1ULL << x);
            }
            uint64_t R_sf = R & ~S_iso_all;
            uint64_t S_rem = S_iso_all & S_init;
            uint64_t I_cov = S_iso_all & ~S_init;

            int srem = __builtin_popcountll(S_rem);
            int icov = __builtin_popcountll(I_cov);
            int p0 = __builtin_popcountll(P0);
            int q0 = __builtin_popcountll(Q0);

            int need = dout + 2 + e + (p0 - q0) + icov;
            if (srem < need) worst_thm21 = max(worst_thm21, need - srem);
            if ((D.in[v] & (Q0 | R_sf)) == 0) worst_hit = 5;

            uint64_t cov = 0;
            tmp = S_iso_all;
            while (tmp) {
                int x = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                cov |= D.out[x];
            }
            if ((Npv & ~cov) == 0) worst_cd = 5;
        }
        er.thm21_pen += worst_thm21;
        er.hit_pen += worst_hit;
        er.cd_pen += worst_cd;
    }

    er.score = er.sf_pen + er.sink_pen + er.thm21_pen + er.hit_pen + er.cd_pen + er.extra_pen;
    return er;
}

int main(int argc, char** argv) {
    int n = (argc > 1) ? atoi(argv[1]) : 24;
    int min_din = (argc > 2) ? atoi(argv[2]) : 1;
    int min_dout = (argc > 3) ? atoi(argv[3]) : 1;
    int max_dout = (argc > 4) ? atoi(argv[4]) : 64;
    int restarts = (argc > 5) ? atoi(argv[5]) : 4;
    int steps = (argc > 6) ? atoi(argv[6]) : 10000;

    mt19937_64 rng(20261680 + n * 131 + min_din * 17 + max_dout * 3);
    int global_best = 1e9;
    EvalRes best_er{};

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        double p = min(0.30, (double)min(max_dout, 6) / max(1, n - 1));
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                double z = uniform_real_distribution<double>(0, 1)(rng);
                if (z < p * 0.5) D.add_arc(u, v);
                else if (z < p) D.add_arc(v, u);
            }
        }
        EvalRes cur = evaluate(D, min_din, min_dout, max_dout);
        if (cur.score < global_best) { global_best = cur.score; best_er = cur; }
        double T0 = 4.0, T1 = 0.05;
        for (int s = 0; s < steps; ++s) {
            if (cur.score == 0) break;
            double T = T0 * pow(T1 / T0, (double)s / steps);
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            int old_state = uv ? 1 : (vu ? 2 : 0);
            int new_state = (old_state + 1 + (rng() % 2)) % 3;
            if (uv) D.del_arc(u, v);
            if (vu) D.del_arc(v, u);
            if (new_state == 1) D.add_arc(u, v);
            else if (new_state == 2) D.add_arc(v, u);

            EvalRes nxt = evaluate(D, min_din, min_dout, max_dout);
            int diff = nxt.score - cur.score;
            if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / T)) {
                cur = nxt;
                if (cur.score < global_best) {
                    global_best = cur.score;
                    best_er = cur;
                }
            } else {
                if (new_state == 1) D.del_arc(u, v);
                else if (new_state == 2) D.del_arc(v, u);
                if (old_state == 1) D.add_arc(u, v);
                else if (old_state == 2) D.add_arc(v, u);
            }
        }
        if (global_best == 0) {
            cout << "WITNESS FOUND at n=" << n << "!\n";
            return 0;
        }
    }
    cout << "n=" << n << " dmin_in=" << min_din << " dmin_out=" << min_dout << " max_dout=" << max_dout
         << " best_score=" << global_best
         << " (thm21=" << best_er.thm21_pen << " hit=" << best_er.hit_pen
         << " cd=" << best_er.cd_pen << " sf=" << best_er.sf_pen
         << " sink=" << best_er.sink_pen << " extra=" << best_er.extra_pen << ")\n";
    return 0;
}
