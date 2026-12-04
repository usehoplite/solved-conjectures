#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t adj[16];
    uint32_t radj[16];
};

inline void rebuild_radj(Digraph &D) {
    for (int i = 0; i < D.n; ++i) D.radj[i] = 0;
    for (int i = 0; i < D.n; ++i) {
        uint32_t a = D.adj[i];
        while (a) { int j = __builtin_ctz(a); D.radj[j] |= (1u << i); a &= a - 1; }
    }
}

inline uint32_t n1(const Digraph &D, uint32_t S) {
    uint32_t r = S, t = S;
    while (t) { int u = __builtin_ctz(t); r |= D.adj[u]; t &= t - 1; }
    return r;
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
    int verts[16], k = 0;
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

void get_mcomp(const Digraph &D, vector<uint32_t> &mc) {
    uint32_t full = (1u << D.n) - 1;
    mc.clear();
    vector<uint32_t> qms;
    for (int u = 0; u < D.n; ++u) {
        uint32_t Mu = full & ~((1u << u) | D.adj[u] | D.radj[u]);
        if (Mu == 0) {
            if (is_qk_in(D, full, 1u << u)) mc.push_back(1u << u);
        } else {
            enum_qks_in(D, Mu, qms);
            for (uint32_t qm : qms) {
                uint32_t q = qm | (1u << u);
                if (is_qk_in(D, full, q)) mc.push_back(q);
            }
        }
    }
    sort(mc.begin(), mc.end());
    mc.erase(unique(mc.begin(), mc.end()), mc.end());
}

double min_cov_frac(const Digraph &D, const vector<uint32_t> &mc, int &best_v) {
    if (mc.empty()) { best_v = 0; return 0.0; }
    int cnt[16] = {0};
    for (uint32_t q : mc) {
        uint32_t cov = n1(D, q);
        for (int v = 0; v < D.n; ++v) if ((cov >> v) & 1) cnt[v]++;
    }
    int mn = (int)mc.size() + 1;
    best_v = 0;
    for (int v = 0; v < D.n; ++v) {
        if (cnt[v] < mn) { mn = cnt[v]; best_v = v; }
    }
    return (double)mn / mc.size();
}

struct Z3Plus1 {
    int B;
    int z_to_b[5];
    int intra[5];
    int inter[5][5][3];
};

void build_z3p1(const Z3Plus1 &P, Digraph &D) {
    D.n = 1 + 3 * P.B;
    for (int i = 0; i < D.n; ++i) D.adj[i] = 0;
    for (int b = 0; b < P.B; ++b) {
        int st = P.z_to_b[b];
        for (int i = 0; i < 3; ++i) {
            int v = 1 + 3 * b + i;
            if (st == 1 || st == 3) D.adj[0] |= (1u << v);
            if (st == 2 || st == 3) D.adj[v] |= (1u << 0);
        }
        if (P.intra[b] == 1) {
            for (int i = 0; i < 3; ++i) D.adj[1 + 3*b + i] |= (1u << (1 + 3*b + ((i+1)%3)));
        } else if (P.intra[b] == 2) {
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j)
                    if (i != j) D.adj[1 + 3*b + i] |= (1u << (1 + 3*b + j));
        }
    }
    for (int b1 = 0; b1 < P.B; ++b1) {
        for (int b2 = b1 + 1; b2 < P.B; ++b2) {
            for (int sh = 0; sh < 3; ++sh) {
                int st = P.inter[b1][b2][sh];
                if (!st) continue;
                for (int i = 0; i < 3; ++i) {
                    int u = 1 + 3*b1 + i;
                    int v = 1 + 3*b2 + ((i + sh) % 3);
                    if (st == 1 || st == 3) D.adj[u] |= (1u << v);
                    if (st == 2 || st == 3) D.adj[v] |= (1u << u);
                }
            }
        }
    }
    rebuild_radj(D);
}

int main() {
    mt19937 rng(1337);
    cout << "=== HUNT 1: Uncovered Vertex z in M-Completion (val_WLQK = 0!) via Z_3 + 1 ===" << endl;
    for (int digon : {0, 1}) {
        for (int B : {3, 4}) {
            int n = 1 + 3 * B;
            double best = 1.0;
            Digraph bestD; bestD.n = n;
            int evals = 0;
            int restarts = (B == 3 ? 80 : 30);
            int steps = (B == 3 ? 1000 : 400);
            for (int r = 0; r < restarts; ++r) {
                Z3Plus1 P; P.B = B;
                for (int b = 0; b < B; ++b) {
                    P.z_to_b[b] = rng() % (digon ? 4 : 3);
                    P.intra[b] = rng() % (digon ? 3 : 2);
                }
                for (int b1 = 0; b1 < B; ++b1)
                    for (int b2 = b1 + 1; b2 < B; ++b2)
                        for (int sh = 0; sh < 3; ++sh)
                            P.inter[b1][b2][sh] = rng() % (digon ? 4 : 3);
                Digraph D; build_z3p1(P, D);
                vector<uint32_t> mc; get_mcomp(D, mc);
                int bv = 0;
                double cv = min_cov_frac(D, mc, bv);
                if (cv < best) { best = cv; bestD = D; }
                if (best < 1e-9) break;
                for (int st = 0; st < steps; ++st) {
                    Z3Plus1 Q = P;
                    int mv = rng() % 10;
                    if (mv < 3) {
                        Q.z_to_b[rng() % B] = rng() % (digon ? 4 : 3);
                    } else if (mv < 5) {
                        Q.intra[rng() % B] = rng() % (digon ? 3 : 2);
                    } else {
                        int b1 = rng() % B, b2 = rng() % B;
                        if (b1 == b2) continue;
                        if (b1 > b2) swap(b1, b2);
                        Q.inter[b1][b2][rng() % 3] = rng() % (digon ? 4 : 3);
                    }
                    Digraph Dn; build_z3p1(Q, Dn);
                    ++evals;
                    get_mcomp(Dn, mc);
                    double nv = min_cov_frac(Dn, mc, bv);
                    double T = 0.08 * pow(0.02, (double)st / steps);
                    if (nv <= cv || uniform_real_distribution<double>(0, 1)(rng) < exp((cv - nv) / T)) {
                        P = Q; D = Dn; cv = nv;
                        if (nv < best) {
                            best = nv; bestD = Dn;
                            if (nv < 1e-9) goto done_z3p1;
                        }
                    }
                }
            }
            done_z3p1:
            cout << (digon ? "digon" : "ori  ") << " 1+Z3x" << B << " (n=" << n << ") evals=" << evals
                 << " min_cov_frac=" << fixed << setprecision(6) << best << endl;
            if (best < 1e-9) {
                cout << "  !!! UNCOVERED VERTEX FOUND -> M-COMPLETION WLQK = 0 !!!" << endl;
                cout << "n=" << bestD.n << " adj=[";
                for (int i = 0; i < bestD.n; ++i) { if (i) cout << ", "; cout << bestD.adj[i]; }
                cout << "]" << endl;
            }
        }
    }
    cout << "\n=== HUNT 2: General SA for Uncovered Vertex z (n=7..10) ===" << endl;
    for (int digon : {0, 1}) {
        for (int n : {7, 8, 9, 10}) {
            double best = 1.0;
            Digraph bestD; bestD.n = n;
            int evals = 0;
            int restarts = (n <= 8 ? 60 : 30);
            int steps = (n <= 8 ? 1500 : 800);
            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.n = n;
                for (int i = 0; i < n; ++i) D.adj[i] = 0;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        int rv = rng() % (digon ? 4 : 3);
                        if (rv == 0) D.adj[i] |= (1u << j);
                        else if (rv == 1) D.adj[j] |= (1u << i);
                        else if (digon && rv == 2) { D.adj[i] |= (1u << j); D.adj[j] |= (1u << i); }
                    }
                rebuild_radj(D);
                vector<uint32_t> mc; get_mcomp(D, mc);
                int bv = 0; double cv = min_cov_frac(D, mc, bv);
                if (cv < best) { best = cv; bestD = D; }
                if (best < 1e-9) break;
                for (int st = 0; st < steps; ++st) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    uint32_t ou = D.adj[u], ov = D.adj[v];
                    if (digon) D.adj[u] ^= (1u << v);
                    else {
                        bool uv = (D.adj[u] >> v) & 1, vu = (D.adj[v] >> u) & 1;
                        int s = uv ? 1 : (vu ? 2 : 0), ns = (s + 1 + (rng() % 2)) % 3;
                        D.adj[u] &= ~(1u << v); D.adj[v] &= ~(1u << u);
                        if (ns == 1) D.adj[u] |= (1u << v);
                        else if (ns == 2) D.adj[v] |= (1u << u);
                    }
                    rebuild_radj(D); ++evals;
                    get_mcomp(D, mc);
                    double nv = min_cov_frac(D, mc, bv);
                    double T = 0.08 * pow(0.02, (double)st / steps);
                    if (nv <= cv || uniform_real_distribution<double>(0, 1)(rng) < exp((cv - nv) / T)) {
                        cv = nv;
                        if (nv < best) { best = nv; bestD = D; if (nv < 1e-9) goto done_gen; }
                    } else {
                        D.adj[u] = ou; D.adj[v] = ov; rebuild_radj(D);
                    }
                }
            }
            done_gen:
            cout << (digon ? "digon" : "ori  ") << " n=" << n << " evals=" << evals
                 << " min_cov_frac=" << fixed << setprecision(6) << best << endl;
            if (best < 1e-9) {
                cout << "  !!! UNCOVERED VERTEX FOUND -> M-COMPLETION WLQK = 0 !!!" << endl;
                cout << "n=" << bestD.n << " adj=[";
                for (int i = 0; i < bestD.n; ++i) { if (i) cout << ", "; cout << bestD.adj[i]; }
                cout << "]" << endl;
            }
        }
    }
    return 0;
}
