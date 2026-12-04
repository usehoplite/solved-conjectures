#include <bits/stdc++.h>
using namespace std;

// Aggressive SA on ORIENTED (digon-free) general digraphs (n=5..9) minimizing P0, R0, R1!
void enum_qks(int n, const uint32_t out[16], uint32_t mask, vector<uint32_t> &qks) {
    qks.clear();
    int verts[16], nv = 0;
    for (int i = 0; i < n; i++) if (mask & (1u << i)) verts[nv++] = i;
    uint32_t adj[16], n2[16];
    for (int i = 0; i < nv; i++) {
        int u = verts[i];
        uint32_t ou = out[u] & mask, r = (1u << u) | ou, t = ou;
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

struct Res { double p0, r0, ex; };
Res eval_oriented(int n, const uint32_t out[16], const int w[16]) {
    uint32_t all = (1u << n) - 1u;
    int W = 0; for (int i = 0; i < n; i++) W += w[i];
    if (W == 0) return {1, 1, 1};
    double sp0 = 0, br0 = -1, bex = -1;
    vector<uint32_t> qks;
    for (int v = 0; v < n; v++) {
        uint32_t H = all & ~((1u << v) | out[v]);
        double bl = 0;
        if (H == 0) bl = 1.0;
        else {
            int WH = 0; for (int i = 0; i < n; i++) if (H & (1u << i)) WH += w[i];
            enum_qks(n, out, H, qks);
            for (uint32_t Qp : qks) {
                if (2 * cov_w(out, w, Qp, H) >= WH) {
                    bool hit = false; uint32_t t = Qp;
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
    mt19937 rng(202612047);
    double min_p0 = 1.0, min_r0 = 1.0, min_ex = 1.0;
    long long evals = 0;
    bool printed = false;
    for (int n : {5, 6, 7, 8, 9}) {
        for (int r = 0; r < 25; r++) {
            uint32_t out[16] = {0};
            int w[16];
            int p = 25 + rng() % 70;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if ((int)(rng() % 100) < p) {
                        if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i);
                    }
            for (int i = 0; i < n; i++) w[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 10);
            if (accumulate(w, w + n, 0) == 0) w[0] = 1;
            Res cur = eval_oriented(n, out, w);
            for (int step = 0; step < 400; step++) {
                uint32_t nout[16]; memcpy(nout, out, sizeof(out));
                int nw[16]; memcpy(nw, w, sizeof(w));
                if (rng() & 1) {
                    int u = rng() % n, v = rng() % n; if (u == v) continue;
                    // Strictly oriented moves only!
                    int op = rng() % 3;
                    nout[u] &= ~(1u<<v); nout[v] &= ~(1u<<u);
                    if (op == 0) nout[u] |= (1u<<v);
                    else if (op == 1) nout[v] |= (1u<<u);
                } else {
                    int u = rng() % n;
                    nw[u] = max(0, nw[u] + (int)(rng() % 7) - 3);
                    if (accumulate(nw, nw + n, 0) == 0) nw[u] = 1;
                }
                Res nxt = eval_oriented(n, nout, nw);
                evals++;
                if (nxt.p0 < min_p0) {
                    min_p0 = nxt.p0;
                    if (min_p0 < 0.5 - 1e-9 && !printed) {
                        printed = true;
                        cout << "[ORIENTED GENERAL P0 FAIL] n=" << n << " p0=" << nxt.p0
                             << " r0=" << nxt.r0 << " ex=" << nxt.ex << "\n";
                        cout << "  w=["; for (int i = 0; i < n; i++) cout << (i?",":"") << nw[i];
                        cout << "] arcs=[";
                        bool f = true;
                        for (int i = 0; i < n; i++)
                            for (int j = 0; j < n; j++)
                                if ((nout[i] >> j) & 1) { if (!f) cout << ","; f = false; cout << "(" << i << "," << j << ")"; }
                        cout << "]\n";
                    }
                }
                min_r0 = min(min_r0, nxt.r0);
                min_ex = min(min_ex, nxt.ex);
                double temp = 0.025 * (1.0 - (double)step / 400.0) + 0.001;
                if (nxt.p0 <= cur.p0 || exp((cur.p0 - nxt.p0) / temp) > (double)(rng() % 10000) / 10000.0) {
                    memcpy(out, nout, sizeof(out)); memcpy(w, nw, sizeof(w)); cur = nxt;
                }
            }
        }
    }
    cout << "=== ORIENTED GENERAL DIGRAPH SA FOR P0/R0/EX (evals=" << evals << ") ===\n";
    cout << "min_p0 = " << fixed << setprecision(6) << min_p0 << "\n";
    cout << "min_r0 = " << min_r0 << "\n";
    cout << "min_ex = " << min_ex << "\n";
    return 0;
}
