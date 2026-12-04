#include <bits/stdc++.h>
using namespace std;

struct Bits {
    uint64_t lo = 0, hi = 0;
    inline void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    inline void reset(int i) { if (i < 64) lo &= ~(1ULL << i); else hi &= ~(1ULL << (i - 64)); }
    inline bool test(int i) const { return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    inline bool any() const { return (lo | hi) != 0; }
    inline bool none() const { return (lo | hi) == 0; }
    inline int count() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    inline int ctz() const { return lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi)); }
    inline Bits operator&(const Bits& o) const { return {lo & o.lo, hi & o.hi}; }
    inline Bits operator|(const Bits& o) const { return {lo | o.lo, hi | o.hi}; }
    inline Bits operator~() const { return {~lo, ~hi}; }
    inline Bits& operator|=(const Bits& o) { lo |= o.lo; hi |= o.hi; return *this; }
    inline Bits& operator&=(const Bits& o) { lo &= o.lo; hi &= o.hi; return *this; }
    inline bool is_subset_of(const Bits& o) const { return ((lo & ~o.lo) | (hi & ~o.hi)) == 0; }
};

struct Eval {
    int score, sf_pen, thm21_pen, hit_pen, cd_iso_pen, weak_pen, dplus;
};

Eval evaluate(int n, const vector<Bits>& adj, const vector<Bits>& radj, int dcap, bool only_thm21) {
    Bits ALL;
    for (int i = 0; i < n; ++i) ALL.set(i);
    int e = (n % 2 == 0) ? 1 : 0;
    int sf_pen = 0, thm21_pen = 0, hit_pen = 0, cd_iso_pen = 0, weak_pen = 0, dplus = 0;
    for (int v = 0; v < n; ++v) {
        int dp = adj[v].count();
        int dm = radj[v].count();
        if (dp > dplus) dplus = dp;
        if (dp == 0) sf_pen += 50;
        if (dm == 0) sf_pen += 50;
        if (dcap > 0 && dp > dcap) sf_pen += 15 * (dp - dcap);
    }
    if (sf_pen > 0) return {10000 + sf_pen, sf_pen, 0, 0, 0, 0, dplus};

    for (int v = 0; v < n; ++v) {
        Bits Nv = adj[v];
        Bits R = ALL & (~Nv);
        R.reset(v);
        // Count weak S_v
        int sv_cnt = 0;
        {
            Bits tmp = R;
            while (tmp.any()) {
                int u = tmp.ctz(); tmp.reset(u);
                if ((radj[u] & R).none()) sv_cnt++;
            }
        }
        int wmg = sv_cnt - (adj[v].count() + 2 + e);
        if (wmg < 0) weak_pen += (-wmg);

        Bits Q0, P0;
        while (true) {
            int picked = -1;
            Bits tmp = R;
            while (tmp.any()) {
                int u = tmp.ctz(); tmp.reset(u);
                if ((radj[u] & R).none() && (adj[u] & R).any()) { picked = u; break; }
            }
            if (picked < 0) break;
            Q0.set(picked);
            Bits cov = adj[picked] & R;
            P0 |= cov;
            R &= (~cov);
            R.reset(picked);
        }
        Bits S_iso_all;
        {
            Bits tmp = R;
            while (tmp.any()) {
                int w = tmp.ctz(); tmp.reset(w);
                if ((radj[w] & R).none()) S_iso_all.set(w);
            }
        }
        Bits R_sf = R & (~S_iso_all);
        Bits I_cov, S_rem;
        {
            Bits tmp = S_iso_all;
            while (tmp.any()) {
                int w = tmp.ctz(); tmp.reset(w);
                if ((radj[w] & P0).any()) I_cov.set(w);
                else S_rem.set(w);
            }
        }
        int req = adj[v].count() + 2 + (P0.count() - Q0.count()) + I_cov.count() + e;
        int mg = S_rem.count() - req;
        if (mg < 0) thm21_pen += (-mg);
        if ((radj[v] & (Q0 | R_sf)).none()) hit_pen += 1;
        Bits out_iso;
        {
            Bits tmp = S_iso_all;
            while (tmp.any()) {
                int w = tmp.ctz(); tmp.reset(w);
                out_iso |= adj[w];
            }
        }
        if (Nv.is_subset_of(out_iso)) cd_iso_pen += 1;
    }
    int score = only_thm21 ? (thm21_pen * 3) : (thm21_pen * 3 + hit_pen * 6 + cd_iso_pen * 6);
    return {score, sf_pen, thm21_pen, hit_pen, cd_iso_pen, weak_pen, dplus};
}

void seed_g_guard_cycle(int k, int m, int L, vector<Bits>& adj, vector<Bits>& radj) {
    int n = k * m * (L + 2);
    adj.assign(n, Bits()); radj.assign(n, Bits());
    auto H = [&](int c, int j) { return ((c % k + k) % k) * m + j; };
    auto Lv = [&](int c, int j, int t) { return k * m + (((c % k + k) % k) * m + j) * L + t; };
    auto G = [&](int c, int j) { return k * m * (L + 1) + ((c % k + k) % k) * m + j; };
    auto add = [&](int u, int v) { adj[u].set(v); radj[v].set(u); };
    for (int c = 0; c < k; ++c) {
        for (int j = 0; j < m; ++j) {
            for (int j2 = 0; j2 < m; ++j2) add(H(c, j), H(c + 1, j2));
            for (int t = 0; t < L; ++t) add(H(c, j), Lv(c, j, t));
            for (int t = 0; t < L; ++t) {
                for (int j2 = 0; j2 < m; ++j2) if (j2 != j) add(Lv(c, j, t), H(c, j2));
                add(Lv(c, j, t), G(c, j));
            }
            for (int j2 = 0; j2 < m; ++j2) add(G(c, j), H(c + 1, j2));
            add(G(c, j), G(c - 1, j));
        }
    }
}

void seed_c5_hub_4leaves(vector<Bits>& adj, vector<Bits>& radj) {
    // n=25, D+=6, D-=6, passes Weak-2.1 at exact 0
    int n = 25;
    adj.assign(n, Bits()); radj.assign(n, Bits());
    auto add = [&](int u, int v) { adj[u].set(v); radj[v].set(u); };
    for (int c = 0; c < 5; ++c) {
        add(c, (c + 1) % 5);
        add(c, (c + 2) % 5);
        for (int t = 0; t < 4; ++t) {
            int lv = 5 + c * 4 + t;
            add(c, lv);
            add(lv, (c + 4) % 5);
        }
    }
}

int main() {
    mt19937 rng(2026);
    // Part 1: Seeded SA from G_guard_cycle(3,3,7) (n=81) optimizing Thm 2.1+ + Hit-Cap + True Clean-Dom
    {
        vector<Bits> adj, radj;
        seed_g_guard_cycle(3, 3, 7, adj, radj);
        int n = 81;
        Eval cur = evaluate(n, adj, radj, 0, false);
        cout << "[Seeded G_guard_cycle(3,3,7) n=81] init: score=" << cur.score
             << " thm21=" << cur.thm21_pen << " hit=" << cur.hit_pen
             << " cd_iso=" << cur.cd_iso_pen << "\n" << flush;
        Eval best = cur;
        double T = 10.0;
        for (int step = 0; step < 6000; ++step) {
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            int os = adj[u].test(v) ? 1 : (adj[v].test(u) ? 2 : 0);
            int ns = (os + 1 + (rng() & 1)) % 3;
            if (os == 1) { adj[u].reset(v); radj[v].reset(u); }
            else if (os == 2) { adj[v].reset(u); radj[u].reset(v); }
            if (ns == 1) { adj[u].set(v); radj[v].set(u); }
            else if (ns == 2) { adj[v].set(u); radj[u].set(v); }
            Eval nxt = evaluate(n, adj, radj, 0, false);
            int d = nxt.score - cur.score;
            if (d <= 0 || exp(-d / T) > uniform_real_distribution<double>(0, 1)(rng)) {
                cur = nxt;
                if (cur.score < best.score) best = cur;
                if (cur.score == 0) break;
            } else {
                if (ns == 1) { adj[u].reset(v); radj[v].reset(u); }
                else if (ns == 2) { adj[v].reset(u); radj[u].reset(v); }
                if (os == 1) { adj[u].set(v); radj[v].set(u); }
                else if (os == 2) { adj[v].set(u); radj[u].set(v); }
            }
            T *= 0.9995;
        }
        cout << "[Seeded G_guard_cycle(3,3,7) n=81] best: score=" << best.score
             << " thm21=" << best.thm21_pen << " hit=" << best.hit_pen
             << " cd_iso=" << best.cd_iso_pen << " D+=" << best.dplus << "\n" << flush;
    }
    // Part 2: Seeded SA from C5_2_hub_4leaves (n=25, D+<=6) optimizing Thm 2.1+ ONLY (and all)
    for (bool only21 : {true, false}) {
        vector<Bits> adj, radj;
        seed_c5_hub_4leaves(adj, radj);
        int n = 25;
        Eval cur = evaluate(n, adj, radj, 6, only21);
        Eval best = cur;
        double T = 10.0;
        for (int step = 0; step < 25000; ++step) {
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            int os = adj[u].test(v) ? 1 : (adj[v].test(u) ? 2 : 0);
            int ns = (os + 1 + (rng() & 1)) % 3;
            if (os == 1) { adj[u].reset(v); radj[v].reset(u); }
            else if (os == 2) { adj[v].reset(u); radj[u].reset(v); }
            if (ns == 1) { adj[u].set(v); radj[v].set(u); }
            else if (ns == 2) { adj[v].set(u); radj[u].set(v); }
            Eval nxt = evaluate(n, adj, radj, 6, only21);
            int d = nxt.score - cur.score;
            if (d <= 0 || exp(-d / T) > uniform_real_distribution<double>(0, 1)(rng)) {
                cur = nxt;
                if (cur.score < best.score) best = cur;
                if (cur.score == 0) break;
            } else {
                if (ns == 1) { adj[u].reset(v); radj[v].reset(u); }
                else if (ns == 2) { adj[v].reset(u); radj[u].reset(v); }
                if (os == 1) { adj[u].set(v); radj[v].set(u); }
                else if (os == 2) { adj[v].set(u); radj[u].set(v); }
            }
            T *= 0.9998;
        }
        cout << "[Seeded C5_hub_4leaves n=25 D+<=6 only21=" << only21 << "] best: score=" << best.score
             << " thm21=" << best.thm21_pen << " hit=" << best.hit_pen
             << " cd_iso=" << best.cd_iso_pen << " weak=" << best.weak_pen << " D+=" << best.dplus << "\n" << flush;
    }
    return 0;
}
