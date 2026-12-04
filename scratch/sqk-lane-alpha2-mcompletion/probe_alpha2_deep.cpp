#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; i++) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_alpha2() const {
        for (int i = 0; i < n; i++) {
            uint32_t non_i = ((1u << n) - 1) & ~adj[i] & ~(1u << i);
            uint32_t m = non_i & ~((1u << (i + 1)) - 1);
            while (m) {
                int j = __builtin_ctz(m);
                m &= m - 1;
                if (non_i & ~adj[j] & ~((1u << (j + 1)) - 1)) return false;
            }
        }
        return true;
    }
    uint32_t Npp_closed(int u) const {
        uint32_t r = out[u] | (1u << u);
        uint32_t o = out[u];
        while (o) {
            int v = __builtin_ctz(o);
            o &= o - 1;
            r |= out[v];
        }
        return r;
    }
    uint32_t M(int u) const { return ((1u << n) - 1) & ~adj[u] & ~(1u << u); }
};

struct Diag {
    int phi_ge_half_valid;
    int max_phi_valid;
    int max_cov_su_valid;
    int max_cov_is_valid;
    double best_canon_phi;
    double best_canon_all;
    double best_flex;
};

Diag evaluate(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t npp[32], npl[32], Mset[32];
    for (int u = 0; u < n; u++) {
        npp[u] = D.Npp_closed(u);
        npl[u] = D.out[u] | (1u << u);
        Mset[u] = D.M(u);
    }
    auto weight = [&](uint32_t mask) {
        double s = 0;
        while (mask) { s += w[__builtin_ctz(mask)]; mask &= mask - 1; }
        return s;
    };

    double max_phi = -1, max_su_cov = -1, max_is_cov = -1;
    int arg_phi = -1, arg_su = -1;
    int arg_phi_cnt = -1, arg_su_cnt = -1;
    bool su_valid[32];
    double su_cov[32], phi_val[32];
    int su_cov_cnt[32];

    Diag d{0, 0, 0, 0, 0, 0, 0};

    for (int u = 0; u < n; u++) {
        uint32_t mu = Mset[u];
        phi_val[u] = weight(npl[u]) + 0.5 * weight(mu);
        int phi_cnt = 2 * __builtin_popcount(npl[u]) + __builtin_popcount(mu);
        if (phi_val[u] > max_phi + 1e-12 || (fabs(phi_val[u] - max_phi) <= 1e-12 && phi_cnt > arg_phi_cnt)) {
            max_phi = phi_val[u]; arg_phi = u; arg_phi_cnt = phi_cnt;
        }
        if (mu == 0) {
            su_valid[u] = (npp[u] == all);
            su_cov[u] = weight(npl[u]);
            su_cov_cnt[u] = __builtin_popcount(npl[u]);
            if (su_valid[u]) d.best_flex = max(d.best_flex, su_cov[u]);
        } else {
            int best_x = -1, best_cnt = -1;
            double best_wx = -1;
            uint32_t m = mu;
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                uint32_t cov = npl[x] & mu;
                double wx = weight(cov);
                int cnt = __builtin_popcount(cov);
                if (wx > best_wx + 1e-12 || (fabs(wx - best_wx) <= 1e-12 && cnt > best_cnt)) {
                    best_wx = wx; best_cnt = cnt; best_x = x;
                }
                if ((npp[u] | npp[x]) == all) {
                    d.best_flex = max(d.best_flex, weight(npl[u] | npl[x]));
                }
            }
            su_valid[u] = ((npp[u] | npp[best_x]) == all);
            uint32_t cov_mask = npl[u] | npl[best_x];
            su_cov[u] = weight(cov_mask);
            su_cov_cnt[u] = __builtin_popcount(cov_mask);
        }
        if (su_cov[u] > max_su_cov + 1e-12 || (fabs(su_cov[u] - max_su_cov) <= 1e-12 && su_cov_cnt[u] > arg_su_cnt)) {
            max_su_cov = su_cov[u]; arg_su = u; arg_su_cnt = su_cov_cnt[u];
        }
        if (su_valid[u]) {
            d.best_canon_all = max(d.best_canon_all, su_cov[u]);
            if (phi_val[u] >= 0.5 - 1e-12) {
                d.phi_ge_half_valid++;
                d.best_canon_phi = max(d.best_canon_phi, su_cov[u]);
            }
        }
    }
    d.max_phi_valid = su_valid[arg_phi] ? 1 : 0;
    d.max_cov_su_valid = su_valid[arg_su] ? 1 : 0;

    // Also check argmax over ALL independent sets S of size <= 2 of (w(N^+[S]), |N^+[S]|)
    int best_is_cnt = -1;
    uint32_t best_is_mask = 0;
    for (int u = 0; u < n; u++) {
        double c = weight(npl[u]);
        int cnt = __builtin_popcount(npl[u]);
        if (c > max_is_cov + 1e-12 || (fabs(c - max_is_cov) <= 1e-12 && cnt > best_is_cnt)) {
            max_is_cov = c; best_is_cnt = cnt; best_is_mask = (1u << u);
        }
        uint32_t m = Mset[u] & ~((1u << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            uint32_t cm = npl[u] | npl[v];
            double c2 = weight(cm);
            int cnt2 = __builtin_popcount(cm);
            if (c2 > max_is_cov + 1e-12 || (fabs(c2 - max_is_cov) <= 1e-12 && cnt2 > best_is_cnt)) {
                max_is_cov = c2; best_is_cnt = cnt2; best_is_mask = (1u << u) | (1u << v);
            }
        }
    }
    uint32_t cov = 0, m = best_is_mask;
    while (m) { cov |= npp[__builtin_ctz(m)]; m &= m - 1; }
    d.max_cov_is_valid = (cov == all) ? 1 : 0;
    return d;
}

int main() {
    // 1. Exhaustive n=5 oriented alpha<=2 with uniform weights + random weights
    int n = 5;
    int pairs[10][2], idx = 0;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { pairs[idx][0] = i; pairs[idx][1] = j; idx++; }
    int total_a2 = 0, fails_canon_phi = 0, fails_max_phi = 0, fails_max_su = 0, fails_max_is = 0;
    double min_canon_phi = 1.0;
    mt19937_64 rng(12345);
    vector<double> unif(5, 0.2);

    // 3^10 = 59049 oriented digraphs on 5 vertices
    for (int code = 0; code < 59049; code++) {
        Digraph D; D.init(5);
        int tmp = code;
        for (int p = 0; p < 10; p++) {
            int s = tmp % 3; tmp /= 3;
            if (s == 1) D.add_arc(pairs[p][0], pairs[p][1]);
            else if (s == 2) D.add_arc(pairs[p][1], pairs[p][0]);
        }
        if (!D.is_alpha2()) continue;
        total_a2++;
        auto r = evaluate(D, unif);
        if (r.best_canon_phi < 0.5 - 1e-12) fails_canon_phi++;
        if (!r.max_phi_valid) fails_max_phi++;
        if (!r.max_cov_su_valid) fails_max_su++;
        if (!r.max_cov_is_valid) fails_max_is++;
        min_canon_phi = min(min_canon_phi, r.best_canon_phi);
    }
    cout << "Exhaustive oriented n=5 (uniform w): total_a2=" << total_a2
         << " fails_canon_phi=" << fails_canon_phi
         << " fails_max_phi=" << fails_max_phi
         << " fails_max_su=" << fails_max_su
         << " fails_max_is=" << fails_max_is
         << " min_canon_phi=" << min_canon_phi << "\n";

    // 2. Targeted SA to break Canonical S_u (both best_canon_phi < 0.5 and best_canon_all < 0.5) on n=5..14
    // Objective: minimize best_canon_phi (with extra penalty for phi_ge_half_valid)
    int sa_fails_phi = 0, sa_fails_all = 0, sa_fails_flex = 0;
    double sa_min_phi = 1.0, sa_min_all = 1.0;
    int printed = 0;
    for (int trial = 0; trial < 300; trial++) {
        int nn = 5 + (trial % 10);
        bool digons = (trial % 2 == 1);
        Digraph D; D.init(nn);
        for (int i = 0; i < nn; i++) for (int j = i + 1; j < nn; j++) {
            int r = rng() % (digons ? 3 : 2);
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
            else { D.add_arc(i, j); D.add_arc(j, i); }
        }
        for (int k = 0; k < nn * 3; k++) {
            int u = rng() % nn, v = rng() % nn;
            if (u == v) continue;
            Digraph D2 = D;
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (D2.is_alpha2()) D = D2;
        }
        vector<double> w(nn);
        double sw = 0;
        for (int i = 0; i < nn; i++) { w[i] = (rng() % 20 == 0) ? 0.0 : ((rng() % 100) + 1); sw += w[i]; }
        if (sw < 1e-9) { w[0] = 1.0; sw = 1.0; }
        for (int i = 0; i < nn; i++) w[i] /= sw;

        auto cur = evaluate(D, w);
        double cur_obj = cur.best_canon_phi + 0.02 * cur.phi_ge_half_valid;
        for (int step = 0; step < 4000; step++) {
            double temp = 0.08 * pow(0.0005, (double)step / 4000.0);
            Digraph D2 = D;
            vector<double> w2 = w;
            int mv = rng() % 4;
            if (mv == 0) {
                int u = rng() % nn;
                w2[u] = (rng() % 5 == 0) ? 0.0 : max(0.0, w2[u] + ((double)(rng() % 2001) / 1000.0 - 1.0) * 0.2);
                double s = 0; for (double x : w2) s += x;
                if (s < 1e-9) continue;
                for (double& x : w2) x /= s;
            } else {
                int u = rng() % nn, v = rng() % nn;
                if (u == v) continue;
                int state = rng() % (digons ? 4 : 3);
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                if (state == 1) D2.add_arc(u, v);
                else if (state == 2) D2.add_arc(v, u);
                else if (state == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
                if (!D2.is_alpha2()) continue;
            }
            auto nxt = evaluate(D2, w2);
            double nxt_obj = nxt.best_canon_phi + 0.02 * nxt.phi_ge_half_valid;
            if (nxt_obj < cur_obj || ((double)rng() / rng.max()) < exp((cur_obj - nxt_obj) / temp)) {
                D = D2; w = w2; cur = nxt; cur_obj = nxt_obj;
            }
            if (cur.best_canon_phi < 0.5 - 1e-9) {
                if (printed < 2) {
                    printed++;
                    cout << "CANON_PHI CE! n=" << nn << " digons=" << digons
                         << " canon_phi=" << cur.best_canon_phi
                         << " canon_all=" << cur.best_canon_all
                         << " flex=" << cur.best_flex << "\n";
                    for (int i = 0; i < nn; i++) {
                        cout << "  " << i << " (w=" << fixed << setprecision(5) << w[i] << "):";
                        for (int j = 0; j < nn; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                }
                break;
            }
        }
        if (cur.best_canon_phi < 0.5 - 1e-9) sa_fails_phi++;
        if (cur.best_canon_all < 0.5 - 1e-9) sa_fails_all++;
        if (cur.best_flex < 0.5 - 1e-9) sa_fails_flex++;
        sa_min_phi = min(sa_min_phi, cur.best_canon_phi);
        sa_min_all = min(sa_min_all, cur.best_canon_all);
    }
    cout << "SA (300x4000=1.2M evals): fails_phi=" << sa_fails_phi
         << " fails_all=" << sa_fails_all
         << " fails_flex=" << sa_fails_flex
         << " min_phi=" << sa_min_phi
         << " min_all=" << sa_min_all << "\n";
    return 0;
}
