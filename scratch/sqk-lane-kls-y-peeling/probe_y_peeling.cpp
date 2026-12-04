#include <bits/stdc++.h>
using namespace std;

// Bitmask digraph for n <= 24
struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indep(uint32_t mask) const {
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    uint32_t Nplus(uint32_t mask) const {
        uint32_t res = 0, m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    uint32_t Nplus_closed(uint32_t mask) const {
        return mask | Nplus(mask);
    }
    uint32_t Npp_closed(uint32_t mask) const {
        uint32_t np = Nplus_closed(mask);
        return np | Nplus(np);
    }
    bool is_qk(uint32_t mask, uint32_t sub) const {
        if ((mask & ~sub) != 0) return false;
        if (!is_indep(mask)) return false;
        uint32_t np = mask;
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            np |= (out[u] & sub);
        }
        uint32_t npp = np;
        m = np;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            npp |= (out[u] & sub);
        }
        return (npp & sub) == sub;
    }
    bool is_qk_full(uint32_t mask) const {
        return is_qk(mask, (1u << n) - 1);
    }
};

// Enumerate all QKs of D[sub] (up to a cap)
void enum_qks(const Digraph& D, uint32_t sub, vector<uint32_t>& qks, int cap = 5000) {
    qks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if (sub & (1u << i)) verts.push_back(i);
    int k = verts.size();
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if ((int)qks.size() >= cap) return;
        if (idx == k) {
            if (D.is_qk(cur, sub)) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!(forb & (1u << v))) {
            uint32_t nforb = forb | (D.out[v] & sub) | (D.in[v] & sub) | (1u << v);
            dfs(idx + 1, cur | (1u << v), nforb);
        }
    };
    dfs(0, 0, 0);
}

// Check if D[sub] is acyclic and if so return its unique 1-kernel
bool is_acyclic_and_kernel(const Digraph& D, uint32_t sub, uint32_t& R) {
    int cnt = __builtin_popcount(sub);
    vector<int> indeg(D.n, 0);
    for (int i = 0; i < D.n; ++i) if (sub & (1u << i)) {
        indeg[i] = __builtin_popcount(D.in[i] & sub);
    }
    vector<int> order;
    queue<int> q;
    for (int i = 0; i < D.n; ++i) if ((sub & (1u << i)) && indeg[i] == 0) q.push(i);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        order.push_back(u);
        uint32_t nb = D.out[u] & sub;
        while (nb) {
            int v = __builtin_ctz(nb); nb &= nb - 1;
            if (--indeg[v] == 0) q.push(v);
        }
    }
    if ((int)order.size() != cnt) return false;
    R = 0;
    uint32_t dom = 0;
    for (int u : order) {
        if (!(dom & (1u << u))) {
            R |= (1u << u);
            dom |= (1u << u) | (D.out[u] & sub);
        }
    }
    return true;
}

uint32_t find_maximal_acyclic(const Digraph& D, mt19937& rng) {
    vector<int> perm(D.n);
    iota(perm.begin(), perm.end(), 0);
    shuffle(perm.begin(), perm.end(), rng);
    uint32_t B = 0, R = 0;
    for (int v : perm) {
        if (is_acyclic_and_kernel(D, B | (1u << v), R)) {
            B |= (1u << v);
        }
    }
    return B;
}

struct EvalResult {
    int k1_sz;
    int min_qw_sz;
    int min_qy_H_Y;
    int min_qy_H_YU;
    int min_qy_Z_safe_Y;
    int min_qy_Z_safe_YU;
    int min_qy_Z_rep_Y;
    int min_qy_Z_rep_YU;
    int min_pure_YU;
    int R_sz, Y_sz, U_sz;
};

EvalResult eval_B(const Digraph& D, uint32_t B) {
    uint32_t all = (1u << D.n) - 1;
    uint32_t R = 0;
    is_acyclic_and_kernel(D, B, R);
    uint32_t Y = D.Nplus(R);
    uint32_t U = all & ~(R | Y);
    uint32_t R0 = R;
    for (int i = 0; i < D.n; ++i) if (R0 & (1u << i)) {
        if (D.Nplus(R0 & ~(1u << i)) == Y) R0 &= ~(1u << i);
    }
    uint32_t Rrem = R & ~R0;
    uint32_t S2p = 0, T2 = 0;
    for (int i = 0; i < D.n; ++i) if (Rrem & (1u << i)) {
        if (D.in[i] & Y) S2p |= (1u << i);
        else T2 |= (1u << i);
    }
    uint32_t K1 = R0 | T2;

    EvalResult res;
    res.R_sz = __builtin_popcount(R);
    res.Y_sz = __builtin_popcount(Y);
    res.U_sz = __builtin_popcount(U);
    res.k1_sz = __builtin_popcount(K1);
    res.min_qw_sz = 1e9;
    res.min_qy_H_Y = 1e9;
    res.min_qy_H_YU = 1e9;
    res.min_qy_Z_safe_Y = 1e9;
    res.min_qy_Z_safe_YU = 1e9;
    res.min_qy_Z_rep_Y = 1e9;
    res.min_qy_Z_rep_YU = 1e9;
    res.min_pure_YU = 1e9;

    vector<uint32_t> qU;
    enum_qks(D, U, qU);
    for (uint32_t W : qU) {
        uint32_t R1 = R0 & ~D.Nplus(W);
        uint32_t Slost = Rrem & ~D.Npp_closed(W | R1);
        uint32_t QW = W | R1 | Slost;
        res.min_qw_sz = min(res.min_qw_sz, __builtin_popcount(QW));
    }

    vector<uint32_t> qY;
    enum_qks(D, Y, qY);
    for (uint32_t QY0 : qY) {
        uint32_t H = all & ~D.Nplus_closed(QY0);
        vector<uint32_t> qH;
        enum_qks(D, H, qH);
        for (uint32_t QH : qH) {
            uint32_t QY = QH | (QY0 & ~D.Nplus(QH));
            res.min_qy_H_Y = min(res.min_qy_H_Y, __builtin_popcount(QY));
        }
        uint32_t Z = all & ~D.Npp_closed(QY0);
        vector<uint32_t> qZ;
        enum_qks(D, Z, qZ);
        for (uint32_t QZ : qZ) {
            if ((D.Nplus(QZ) & QY0) == 0) {
                uint32_t QY = QY0 | QZ;
                res.min_qy_Z_safe_Y = min(res.min_qy_Z_safe_Y, __builtin_popcount(QY));
            }
            uint32_t QYrep = QZ | (QY0 & ~D.Nplus(QZ));
            if (D.is_qk_full(QYrep)) {
                res.min_qy_Z_rep_Y = min(res.min_qy_Z_rep_Y, __builtin_popcount(QYrep));
            }
        }
    }

    uint32_t YU = Y | U;
    vector<uint32_t> qYU;
    enum_qks(D, YU, qYU);
    for (uint32_t Q0 : qYU) {
        uint32_t H = all & ~D.Nplus_closed(Q0);
        vector<uint32_t> qH;
        enum_qks(D, H, qH);
        for (uint32_t QH : qH) {
            uint32_t QY = QH | (Q0 & ~D.Nplus(QH));
            res.min_qy_H_YU = min(res.min_qy_H_YU, __builtin_popcount(QY));
        }
        uint32_t Z = all & ~D.Npp_closed(Q0);
        if (Z == 0) {
            res.min_pure_YU = min(res.min_pure_YU, __builtin_popcount(Q0));
        }
        if ((D.Nplus(Z) & Q0) == 0) {
            res.min_qy_Z_safe_YU = min(res.min_qy_Z_safe_YU, __builtin_popcount(Q0 | Z));
        }
        uint32_t QYrep = Z | (Q0 & ~D.Nplus(Z));
        if (D.is_qk_full(QYrep)) {
            res.min_qy_Z_rep_YU = min(res.min_qy_Z_rep_YU, __builtin_popcount(QYrep));
        }
    }
    return res;
}

Digraph random_sf_digraph(int n, double p, bool oriented, mt19937& rng) {
    uniform_real_distribution<double> dist(0.0, 1.0);
    while (true) {
        Digraph D(n);
        if (oriented) {
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (dist(rng) < p) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
        } else {
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    if (i != j && dist(rng) < p) D.add_arc(i, j);
        }
        if (D.is_source_free()) return D;
    }
}

Digraph random_large_indep_sf(int n, int r_sz, double p_S, double p_SR, double p_RS, bool oriented, mt19937& rng) {
    uniform_real_distribution<double> dist(0.0, 1.0);
    int s_sz = n - r_sz;
    while (true) {
        Digraph D(n);
        if (oriented) {
            for (int i = 0; i < s_sz; ++i)
                for (int j = i + 1; j < s_sz; ++j)
                    if (dist(rng) < p_S) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
            for (int i = 0; i < s_sz; ++i)
                for (int j = s_sz; j < n; ++j) {
                    double r = dist(rng);
                    if (r < p_SR) D.add_arc(i, j);
                    else if (r < p_SR + p_RS) D.add_arc(j, i);
                }
        } else {
            for (int i = 0; i < s_sz; ++i)
                for (int j = 0; j < s_sz; ++j)
                    if (i != j && dist(rng) < p_S) D.add_arc(i, j);
            for (int i = 0; i < s_sz; ++i)
                for (int j = s_sz; j < n; ++j) {
                    if (dist(rng) < p_SR) D.add_arc(i, j);
                    if (dist(rng) < p_RS) D.add_arc(j, i);
                }
        }
        if (D.is_source_free()) return D;
    }
}

int main() {
    mt19937 rng(42);

    cout << "=== TEST 1: General random source-free digraphs (n=6..12) ===" << endl;
    int fail_H_Y = 0, fail_H_YU = 0, fail_Z_safe_Y = 0, fail_Z_safe_YU = 0;
    int fail_Z_rep_Y = 0, fail_Z_rep_YU = 0, fail_all = 0;
    int total_k1_qw_fail = 0, total_tested = 0;

    for (int n = 6; n <= 12; ++n) {
        int half = n / 2;
        for (int oriented = 0; oriented <= 1; ++oriented) {
            for (int trial = 0; trial < 300; ++trial) {
                double p = 0.25 + 0.5 * (trial % 5) / 4.0;
                Digraph D = random_sf_digraph(n, p, oriented, rng);
                uint32_t B = find_maximal_acyclic(D, rng);
                EvalResult r = eval_B(D, B);
                total_tested++;
                int base = min(r.k1_sz, r.min_qw_sz);
                if (base > half) {
                    total_k1_qw_fail++;
                    if (r.min_qy_H_Y > half) fail_H_Y++;
                    if (r.min_qy_H_YU > half) fail_H_YU++;
                    if (r.min_qy_Z_safe_Y > half) fail_Z_safe_Y++;
                    if (r.min_qy_Z_safe_YU > half) fail_Z_safe_YU++;
                    if (r.min_qy_Z_rep_Y > half) fail_Z_rep_Y++;
                    if (r.min_qy_Z_rep_YU > half) fail_Z_rep_YU++;
                    int best = min({base, r.min_qy_H_Y, r.min_qy_H_YU, r.min_qy_Z_safe_Y, r.min_qy_Z_safe_YU, r.min_qy_Z_rep_Y, r.min_qy_Z_rep_YU});
                    if (best > half) fail_all++;
                }
            }
        }
    }
    cout << "Tested=" << total_tested << " (K1&QW fail=" << total_k1_qw_fail << ")\n";
    cout << "  fail_H_Y=" << fail_H_Y << " fail_H_YU=" << fail_H_YU
         << " fail_Z_safe_Y=" << fail_Z_safe_Y << " fail_Z_safe_YU=" << fail_Z_safe_YU
         << " fail_Z_rep_Y=" << fail_Z_rep_Y << " fail_Z_rep_YU=" << fail_Z_rep_YU
         << " fail_ALL=" << fail_all << endl;

    cout << "\n=== TEST 2: Planted large independent set R (|R| > n/2, n=7..14) ===" << endl;
    int t2_tested = 0, t2_k1_qw_fail = 0;
    int t2_H_Y = 0, t2_H_YU = 0, t2_Z_safe_Y = 0, t2_Z_safe_YU = 0;
    int t2_Z_rep_Y = 0, t2_Z_rep_YU = 0, t2_pure_YU = 0, t2_all = 0;
    int t2_S_pure = 0, t2_S_safe = 0, t2_S_rep = 0, t2_S_H = 0;

    for (int n = 7; n <= 14; ++n) {
        int half = n / 2;
        int r_sz = half + 1;
        for (int oriented = 0; oriented <= 1; ++oriented) {
            for (int trial = 0; trial < 400; ++trial) {
                double p_S = 0.4 + 0.4 * (trial % 3) / 2.0;
                double p_SR = 0.25 + 0.3 * ((trial / 3) % 3) / 2.0;
                double p_RS = 0.2 + 0.4 * ((trial / 9) % 3) / 2.0;
                if (oriented && p_SR + p_RS > 0.95) p_RS = 0.95 - p_SR;
                Digraph D = random_large_indep_sf(n, r_sz, p_S, p_SR, p_RS, oriented, rng);
                t2_tested++;

                uint32_t all = (1u << n) - 1;
                uint32_t S = (1u << (n - r_sz)) - 1;
                vector<uint32_t> qS;
                enum_qks(D, S, qS);
                int best_pure = 1e9, best_safe = 1e9, best_rep = 1e9, best_H = 1e9;
                for (uint32_t Q0 : qS) {
                    uint32_t Z = all & ~D.Npp_closed(Q0);
                    if (Z == 0) best_pure = min(best_pure, __builtin_popcount(Q0));
                    if ((D.Nplus(Z) & Q0) == 0) best_safe = min(best_safe, __builtin_popcount(Q0 | Z));
                    uint32_t Qrep = Z | (Q0 & ~D.Nplus(Z));
                    if (D.is_qk_full(Qrep)) best_rep = min(best_rep, __builtin_popcount(Qrep));
                    uint32_t H = all & ~D.Nplus_closed(Q0);
                    vector<uint32_t> qH;
                    enum_qks(D, H, qH);
                    for (uint32_t QH : qH) {
                        uint32_t QY = QH | (Q0 & ~D.Nplus(QH));
                        best_H = min(best_H, __builtin_popcount(QY));
                    }
                }
                if (best_pure > half) t2_S_pure++;
                if (best_safe > half) t2_S_safe++;
                if (best_rep > half) t2_S_rep++;
                if (best_H > half) t2_S_H++;

                uint32_t B = all & ~S;
                vector<int> perm(n - r_sz);
                iota(perm.begin(), perm.end(), 0);
                shuffle(perm.begin(), perm.end(), rng);
                uint32_t Rtmp = 0;
                for (int v : perm) {
                    if (is_acyclic_and_kernel(D, B | (1u << v), Rtmp)) B |= (1u << v);
                }
                EvalResult r = eval_B(D, B);
                int base = min(r.k1_sz, r.min_qw_sz);
                if (base > half) {
                    t2_k1_qw_fail++;
                    if (r.min_qy_H_Y > half) t2_H_Y++;
                    if (r.min_qy_H_YU > half) t2_H_YU++;
                    if (r.min_qy_Z_safe_Y > half) t2_Z_safe_Y++;
                    if (r.min_qy_Z_safe_YU > half) t2_Z_safe_YU++;
                    if (r.min_qy_Z_rep_Y > half) t2_Z_rep_Y++;
                    if (r.min_qy_Z_rep_YU > half) t2_Z_rep_YU++;
                    if (r.min_pure_YU > half) t2_pure_YU++;
                    int best = min({base, r.min_qy_H_Y, r.min_qy_H_YU, r.min_qy_Z_safe_Y, r.min_qy_Z_safe_YU, r.min_qy_Z_rep_Y, r.min_qy_Z_rep_YU});
                    if (best > half) t2_all++;
                }
            }
        }
    }
    cout << "Tested=" << t2_tested << " (Direct S fails: pure=" << t2_S_pure
         << " safe=" << t2_S_safe << " rep=" << t2_S_rep << " H=" << t2_S_H << ")\n";
    cout << "KLS B>=R (K1&QW fail=" << t2_k1_qw_fail << "):\n";
    cout << "  fail_H_Y=" << t2_H_Y << " fail_H_YU=" << t2_H_YU
         << " fail_Z_safe_Y=" << t2_Z_safe_Y << " fail_Z_safe_YU=" << t2_Z_safe_YU
         << " fail_Z_rep_Y=" << t2_Z_rep_Y << " fail_Z_rep_YU=" << t2_Z_rep_YU
         << " fail_pure_YU=" << t2_pure_YU << " fail_ALL=" << t2_all << endl;
    return 0;
}
