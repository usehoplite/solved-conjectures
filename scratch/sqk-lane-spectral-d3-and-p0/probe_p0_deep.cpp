#include <bits/stdc++.h>
using namespace std;

// Part 1: On tournaments (n=7..11), test H_v-only canonical selectors for P0:
//   - P0_best: sum_v w(v) * max_{q in K_{1/2}(H_v)} cov_D(q) / W^2
//   - P0_maxcovH: q_v = argmax_{q in K_{1/2}(H_v)} w(N^+_{H_v}[q]) (worst-case tiebreak)
//   - P0_maxdegH: q_v = argmax_{q in K_{1/2}(H_v)} |N^+_{H_v}[q]| (worst-case tiebreak)
// Part 2: On GENERAL digraphs (n=6..9), aggressive SA minimizing P0, R0, R1!

void enum_qks(int n, const uint32_t out[16], uint32_t mask, vector<uint32_t> &qks) {
    qks.clear();
    int verts[16], nv = 0;
    for (int i = 0; i < n; i++) if (mask & (1u << i)) verts[nv++] = i;
    uint32_t adj[16], n2[16];
    for (int i = 0; i < nv; i++) {
        int u = verts[i];
        uint32_t ou = out[u] & mask;
        uint32_t r = (1u << u) | ou;
        uint32_t t = ou;
        while (t) { int y = __builtin_ctz(t); t &= t - 1; r |= (out[y] & mask); }
        n2[i] = r;
    }
    for (int i = 0; i < nv; i++) {
        int u = verts[i];
        uint32_t a = 0;
        for (int j = 0; j < nv; j++) {
            int v = verts[j];
            if (i != j && (((out[u] >> v) & 1) || ((out[v] >> u) & 1))) a |= (1u << j);
        }
        adj[i] = a;
    }
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail, uint32_t cov2) {
        if (cov2 == mask) qks.push_back(cur);
        for (int i = idx; i < nv; i++) {
            if (!(avail & (1u << i))) continue;
            dfs(i + 1, cur | (1u << verts[i]), avail & ~adj[i], cov2 | n2[i]);
        }
    };
    dfs(0, 0, (1u << nv) - 1u, 0);
}

int cov_w(const uint32_t out[16], const int w[16], uint32_t Q, uint32_t mask) {
    uint32_t cov = Q, t = Q;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; cov |= (out[u] & mask); }
    int s = 0;
    while (cov) { int u = __builtin_ctz(cov); cov &= cov - 1; s += w[u]; }
    return s;
}

struct TournP0 {
    double best = 1.0, maxcovH = 1.0, maxdegH = 1.0;
};

TournP0 eval_tourn(int n, const uint32_t out[16], const int w[16]) {
    uint32_t all = (1u << n) - 1u;
    int W = 0;
    for (int i = 0; i < n; i++) W += w[i];
    if (W == 0) return {};

    double s_best = 0, s_maxcov = 0, s_maxdeg = 0;
    for (int v = 0; v < n; v++) {
        uint32_t H = all & ~((1u << v) | out[v]);
        if (H == 0) {
            s_best += w[v]; s_maxcov += w[v]; s_maxdeg += w[v];
            continue;
        }
        int WH = 0;
        for (int i = 0; i < n; i++) if (H & (1u << i)) WH += w[i];
        // Kings of H
        double b_lift = 0.0;
        int best_cH = -1, best_dH = -1;
        double lift_at_maxc = 1.0, lift_at_maxd = 1.0;
        uint32_t hm = H;
        while (hm) {
            int q = __builtin_ctz(hm); hm &= hm - 1;
            uint32_t oq = out[q] & H;
            uint32_t r2 = (1u << q) | oq, t = oq;
            while (t) { int y = __builtin_ctz(t); t &= t - 1; r2 |= (out[y] & H); }
            if (r2 != H) continue;
            int cH = cov_w(out, w, 1u << q, H);
            if (2 * cH < WH) continue;
            double cD = (double)cov_w(out, w, 1u << q, all) / W;
            b_lift = max(b_lift, cD);
            if (cH > best_cH) { best_cH = cH; lift_at_maxc = cD; }
            else if (cH == best_cH) { lift_at_maxc = min(lift_at_maxc, cD); }
            int dH = __builtin_popcount(oq);
            if (dH > best_dH) { best_dH = dH; lift_at_maxd = cD; }
            else if (dH == best_dH) { lift_at_maxd = min(lift_at_maxd, cD); }
        }
        s_best += w[v] * b_lift;
        s_maxcov += w[v] * lift_at_maxc;
        s_maxdeg += w[v] * lift_at_maxd;
    }
    return {s_best / W, s_maxcov / W, s_maxdeg / W};
}

struct GenRes { double p0, r0, ex; };
GenRes eval_gen(int n, const uint32_t out[16], const int w[16]) {
    uint32_t all = (1u << n) - 1u;
    int W = 0;
    for (int i = 0; i < n; i++) W += w[i];
    if (W == 0) return {1, 1, 1};
    double sp0 = 0, br0 = -1, bex = -1;
    vector<uint32_t> qks;
    for (int v = 0; v < n; v++) {
        uint32_t H = all & ~((1u << v) | out[v]);
        double bl = 0;
        if (H == 0) bl = 1.0;
        else {
            int WH = 0;
            for (int i = 0; i < n; i++) if (H & (1u << i)) WH += w[i];
            enum_qks(n, out, H, qks);
            for (uint32_t Qp : qks) {
                if (2 * cov_w(out, w, Qp, H) >= WH) {
                    bool hit = false;
                    uint32_t t = Qp;
                    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((out[u] >> v) & 1) { hit = true; break; } }
                    uint32_t Ql = hit ? Qp : (Qp | (1u << v));
                    bl = max(bl, (double)cov_w(out, w, Ql, all) / W);
                }
            }
        }
        sp0 += w[v] * bl;
        bex = max(bex, bl);
        if (w[v] > 0) br0 = max(br0, bl);
    }
    return {sp0 / W, br0, bex};
}

int main() {
    mt19937 rng(202612044);

    // 1. Tournament SA for P0_maxcovH and P0_maxdegH
    double min_mc = 1.0, min_md = 1.0;
    long long tevals = 0;
    for (int mode = 0; mode < 2; mode++) {
        for (int n : {7, 8, 9, 10, 11}) {
            for (int r = 0; r < 25; r++) {
                uint32_t out[16] = {0};
                int w[16];
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i);
                for (int i = 0; i < n; i++) w[i] = 1 + rng() % 15;
                auto getv = [&](const TournP0 &t) { return mode == 0 ? t.maxcovH : t.maxdegH; };
                TournP0 cur = eval_tourn(n, out, w);
                for (int step = 0; step < 500; step++) {
                    uint32_t nout[16]; memcpy(nout, out, sizeof(out));
                    int nw[16]; memcpy(nw, w, sizeof(w));
                    if (rng() & 1) {
                        int u = rng() % n, v = rng() % n; if (u == v) continue;
                        nout[u] ^= (1u << v); nout[v] ^= (1u << u);
                    } else {
                        int u = rng() % n;
                        nw[u] = max(0, nw[u] + (int)(rng() % 7) - 3);
                        if (accumulate(nw, nw + n, 0) == 0) nw[u] = 1;
                    }
                    TournP0 nxt = eval_tourn(n, nout, nw);
                    tevals++;
                    min_mc = min(min_mc, nxt.maxcovH);
                    min_md = min(min_md, nxt.maxdegH);
                    double temp = 0.03 * (1.0 - (double)step / 500.0) + 0.002;
                    if (getv(nxt) <= getv(cur) || exp((getv(cur) - getv(nxt)) / temp) > (double)(rng() % 10000) / 10000.0) {
                        memcpy(out, nout, sizeof(out)); memcpy(w, nw, sizeof(w)); cur = nxt;
                    }
                }
            }
        }
    }
    cout << "=== TOURNAMENT CANONICAL H_v-ONLY P0 SA (evals=" << tevals << ") ===\n";
    cout << "min P0_maxcovH = " << fixed << setprecision(6) << min_mc << "\n";
    cout << "min P0_maxdegH = " << min_md << "\n";

    // 2. General digraph SA minimizing P0 (n=6..9)
    double min_p0_g = 1.0, min_r0_g = 1.0, min_ex_g = 1.0;
    long long gevals = 0;
    bool printed_ce = false;
    for (int n : {6, 7, 8, 9}) {
        for (int r = 0; r < 20; r++) {
            uint32_t out[16] = {0};
            int w[16];
            int p = 35 + rng() % 55;
            bool dig = (r % 3 == 0);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if ((int)(rng() % 100) < p) {
                        int k = dig ? (rng() % 5) : (rng() % 2);
                        if (k == 0 || k == 2) out[i] |= (1u << j);
                        if (k == 1 || k == 3) out[j] |= (1u << i);
                        if (k == 4) { out[i] |= (1u << j); out[j] |= (1u << i); }
                    }
            for (int i = 0; i < n; i++) w[i] = 1 + rng() % 12;
            GenRes cur = eval_gen(n, out, w);
            for (int step = 0; step < 300; step++) {
                uint32_t nout[16]; memcpy(nout, out, sizeof(out));
                int nw[16]; memcpy(nw, w, sizeof(w));
                if (rng() & 1) {
                    int u = rng() % n, v = rng() % n; if (u == v) continue;
                    int op = rng() % 3;
                    if (op == 0) nout[u] ^= (1u << v);
                    else if (op == 1) { nout[u] &= ~(1u<<v); nout[v] &= ~(1u<<u); }
                    else { nout[u] |= (1u<<v); nout[v] &= ~(1u<<u); }
                } else {
                    int u = rng() % n;
                    nw[u] = max(0, nw[u] + (int)(rng() % 7) - 3);
                    if (accumulate(nw, nw + n, 0) == 0) nw[u] = 1;
                }
                GenRes nxt = eval_gen(n, nout, nw);
                gevals++;
                if (nxt.p0 < min_p0_g) {
                    min_p0_g = nxt.p0;
                    if (nxt.p0 < 0.5 - 1e-9 && !printed_ce) {
                        printed_ce = true;
                        cout << "[GENERAL SA P0 FAIL!] n=" << n << " p0=" << nxt.p0
                             << " r0=" << nxt.r0 << " ex=" << nxt.ex << "\n";
                        cout << "  w=[";
                        for (int i = 0; i < n; i++) cout << (i?",":"") << nw[i];
                        cout << "] arcs=[";
                        bool f = true;
                        for (int i = 0; i < n; i++)
                            for (int j = 0; j < n; j++)
                                if ((nout[i] >> j) & 1) { if (!f) cout << ","; f = false; cout << "(" << i << "," << j << ")"; }
                        cout << "]\n";
                    }
                }
                min_r0_g = min(min_r0_g, nxt.r0);
                min_ex_g = min(min_ex_g, nxt.ex);
                double temp = 0.03 * (1.0 - (double)step / 300.0) + 0.002;
                if (nxt.p0 <= cur.p0 || exp((cur.p0 - nxt.p0) / temp) > (double)(rng() % 10000) / 10000.0) {
                    memcpy(out, nout, sizeof(out)); memcpy(w, nw, sizeof(w)); cur = nxt;
                }
            }
        }
    }
    cout << "\n=== GENERAL DIGRAPH SA FOR P0/R0/EX (evals=" << gevals << ") ===\n";
    cout << "min_p0_gen = " << fixed << setprecision(6) << min_p0_g << "\n";
    cout << "min_r0_gen = " << min_r0_g << "\n";
    cout << "min_ex_gen = " << min_ex_g << "\n";
    return 0;
}
