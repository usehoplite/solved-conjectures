#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t adj[20];
    uint32_t radj[20];
};

inline void rebuild_radj(Digraph &D) {
    for (int i = 0; i < D.n; ++i) D.radj[i] = 0;
    for (int i = 0; i < D.n; ++i) {
        uint32_t a = D.adj[i];
        while (a) { int j = __builtin_ctz(a); D.radj[j] |= (1u << i); a &= a - 1; }
    }
}

inline bool is_source_free(const Digraph &D) {
    for (int i = 0; i < D.n; ++i) if (D.radj[i] == 0) return false;
    return true;
}

inline bool is_qk_in(const Digraph &D, uint32_t mask, uint32_t S) {
    if (!S || (S & ~mask)) return false;
    uint32_t r1 = S, t = S;
    while (t) {
        int u = __builtin_ctz(t);
        if (D.adj[u] & S) return false;
        r1 |= (D.adj[u] & mask);
        t &= t - 1;
    }
    uint32_t r2 = r1; t = r1;
    while (t) { int u = __builtin_ctz(t); r2 |= (D.adj[u] & mask); t &= t - 1; }
    return r2 == mask;
}

void enum_qks_in(const Digraph &D, uint32_t mask, vector<uint32_t> &out) {
    out.clear();
    int verts[20], k = 0;
    uint32_t t = mask;
    while (t) { verts[k++] = __builtin_ctz(t); t &= t - 1; }
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t r1) {
        if (idx == k) {
            if (!cur) return;
            uint32_t r2 = r1, tt = r1;
            while (tt) { int u = __builtin_ctz(tt); r2 |= (D.adj[u] & mask); tt &= tt - 1; }
            if (r2 == mask) out.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, r1);
        if (((D.adj[v] | D.radj[v]) & cur) == 0) {
            dfs(idx + 1, cur | (1u << v), r1 | (1u << v) | (D.adj[v] & mask));
        }
    };
    dfs(0, 0, 0);
}

void get_mcomp_zk(const Digraph &D, int B, int k, vector<uint32_t> &mc) {
    uint32_t full = (1u << D.n) - 1;
    mc.clear();
    vector<uint32_t> qms;
    auto rot = [&](uint32_t S, int sh) {
        uint32_t R = 0;
        for (int b = 0; b < B; ++b)
            for (int i = 0; i < k; ++i)
                if ((S >> (b * k + i)) & 1) R |= (1u << (b * k + ((i + sh) % k)));
        return R;
    };
    for (int b = 0; b < B; ++b) {
        int u = b * k;
        uint32_t Mu = full & ~((1u << u) | D.adj[u] | D.radj[u]);
        if (Mu == 0) {
            if (is_qk_in(D, full, 1u << u))
                for (int sh = 0; sh < k; ++sh) mc.push_back(rot(1u << u, sh));
        } else {
            enum_qks_in(D, Mu, qms);
            for (uint32_t qm : qms) {
                uint32_t q = qm | (1u << u);
                if (is_qk_in(D, full, q))
                    for (int sh = 0; sh < k; ++sh) mc.push_back(rot(q, sh));
            }
        }
    }
    sort(mc.begin(), mc.end());
    mc.erase(unique(mc.begin(), mc.end()), mc.end());
}

void get_dpruned(const Digraph &D, const vector<uint32_t> &mc, vector<uint32_t> &dp) {
    uint32_t full = (1u << D.n) - 1;
    vector<uint32_t> allp;
    for (uint32_t q : mc) {
        for (uint32_t sub = q; sub > 0; sub = (sub - 1) & q) {
            if (is_qk_in(D, full, sub)) allp.push_back(sub);
        }
    }
    sort(allp.begin(), allp.end());
    allp.erase(unique(allp.begin(), allp.end()), allp.end());
    dp.clear();
    for (uint32_t q : allp) {
        bool minimal = true;
        for (uint32_t p : allp) {
            if (p != q && (p & q) == p) { minimal = false; break; }
        }
        if (minimal) dp.push_back(q);
    }
}

struct ZkParams {
    int B, k;
    int intra[5][3];
    int inter[5][5][5];
};

void build_from_zk(const ZkParams &P, Digraph &D) {
    D.n = P.B * P.k;
    for (int i = 0; i < D.n; ++i) D.adj[i] = 0;
    for (int b = 0; b < P.B; ++b) {
        for (int d = 1; d <= P.k / 2; ++d) {
            int st = P.intra[b][d];
            if (!st) continue;
            for (int i = 0; i < P.k; ++i) {
                int u = b * P.k + i, v = b * P.k + ((i + d) % P.k);
                if (st == 1 || st == 3) D.adj[u] |= (1u << v);
                if (st == 2 || st == 3) D.adj[v] |= (1u << u);
            }
        }
    }
    for (int b1 = 0; b1 < P.B; ++b1) {
        for (int b2 = b1 + 1; b2 < P.B; ++b2) {
            for (int sh = 0; sh < P.k; ++sh) {
                int st = P.inter[b1][b2][sh];
                if (!st) continue;
                for (int i = 0; i < P.k; ++i) {
                    int u = b1 * P.k + i, v = b2 * P.k + ((i + sh) % P.k);
                    if (st == 1 || st == 3) D.adj[u] |= (1u << v);
                    if (st == 2 || st == 3) D.adj[v] |= (1u << u);
                }
            }
        }
    }
    rebuild_radj(D);
}

int main() {
    mt19937 rng(2026);
    // Hunt for FSQK >= 3/4 on Z_4 x 3 (n=12) and FSQK >= 4/5 on Z_5 x 3 (n=15) and FSQK = 1 on Z_3 x 3 (n=9)
    vector<pair<int,int>> configs = {{3, 3}, {3, 4}, {3, 5}};
    for (auto [B, k] : configs) {
        int n = B * k;
        double best = 0.0;
        Digraph bestD; bestD.n = n;
        int evals = 0;
        int restarts = (n <= 12 ? 80 : 30);
        int steps = (n <= 12 ? 800 : 300);
        for (int r = 0; r < restarts; ++r) {
            ZkParams P; P.B = B; P.k = k;
            for (int b = 0; b < B; ++b)
                for (int d = 1; d <= k / 2; ++d)
                    P.intra[b][d] = (b == 0 ? 0 : (rng() % 3));
            for (int b1 = 0; b1 < B; ++b1)
                for (int b2 = b1 + 1; b2 < B; ++b2)
                    for (int sh = 0; sh < k; ++sh)
                        P.inter[b1][b2][sh] = rng() % 3;
            Digraph D; build_from_zk(P, D);
            if (!is_source_free(D)) continue;
            vector<uint32_t> mc, dp;
            get_mcomp_zk(D, B, k, mc);
            get_dpruned(D, mc, dp);
            auto eval = [&](const vector<uint32_t> &d) {
                if (d.empty()) return 2.0;
                uint32_t om0 = (1u << k) - 1;
                int mh = k;
                for (uint32_t q : d) mh = min(mh, __builtin_popcount(q & om0));
                return (double)mh / k;
            };
            auto smooth = [&](double v, const vector<uint32_t> &d) {
                if (d.empty()) return 2.0;
                uint32_t om0 = (1u << k) - 1;
                double s = 0;
                for (uint32_t q : d) s += (double)__builtin_popcount(q & om0) / k;
                return v + 0.25 * (s / d.size()) + 0.08 / (1.0 + d.size());
            };
            double cv = eval(dp), csc = smooth(cv, dp);
            if (cv > best) { best = cv; bestD = D; }
            for (int st = 0; st < steps; ++st) {
                ZkParams Q = P;
                if (rng() % 5 == 0) {
                    int b = 1 + (rng() % (B - 1)), d = 1 + (rng() % (k / 2));
                    Q.intra[b][d] = rng() % 3;
                } else {
                    int b1 = rng() % B, b2 = rng() % B;
                    if (b1 == b2) continue;
                    if (b1 > b2) swap(b1, b2);
                    Q.inter[b1][b2][rng() % k] = rng() % 3;
                }
                Digraph Dn; build_from_zk(Q, Dn);
                if (!is_source_free(Dn)) continue;
                ++evals;
                get_mcomp_zk(Dn, B, k, mc);
                get_dpruned(Dn, mc, dp);
                double nv = eval(dp), nsc = smooth(nv, dp);
                double T = 0.06 * pow(0.02, (double)st / steps);
                if (nsc >= csc || uniform_real_distribution<double>(0, 1)(rng) < exp((nsc - csc) / T)) {
                    P = Q; D = Dn; cv = nv; csc = nsc;
                    if (nv > best) {
                        best = nv; bestD = Dn;
                        if (nv > 0.99) goto done_k;
                    }
                }
            }
        }
        done_k:
        cout << "ori Z_" << k << "x" << B << " (n=" << n << ") evals=" << evals
             << " max_FSQK_on_orb0=" << fixed << setprecision(6) << best << endl;
        if (best > 0.67) {
            cout << "  !!! HIGHER FSQK FOUND !!! adj=[";
            for (int i = 0; i < bestD.n; ++i) { if (i) cout << ", "; cout << bestD.adj[i]; }
            cout << "]" << endl;
        }
    }
    return 0;
}
