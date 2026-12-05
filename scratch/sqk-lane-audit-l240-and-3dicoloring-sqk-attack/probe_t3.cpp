#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t next = 0;
        uint32_t m = rem;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((D.in[v] & rem) == 0) next |= (1u << v);
        }
        if (next == 0) return false;
        rem &= ~next;
    }
    return true;
}

uint32_t dag_out_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t srcs = 0;
        uint32_t m = rem;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (srcs == 0) return 0;
        K |= srcs;
        uint32_t dom = srcs;
        m = srcs;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            dom |= (D.out[v] & rem);
        }
        rem &= ~dom;
    }
    return K;
}

void enum_qks(const Digraph& D, uint32_t all_mask, vector<uint32_t>& qks) {
    int n = D.n;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden) {
        if (idx == n) {
            uint32_t d1 = cur, m = cur;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; d1 |= D.out[v]; }
            uint32_t d2 = d1; m = d1;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; d2 |= D.out[v]; }
            if (d2 == all_mask) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, forbidden);
        if (!(forbidden & (1u << idx))) {
            uint32_t nforb = forbidden | (1u << idx) | D.out[idx] | D.in[idx];
            dfs(idx + 1, cur | (1u << idx), nforb);
        }
    };
    dfs(0, 0, 0);
}

bool has_kernel(const Digraph& D, uint32_t mask) {
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if (mask & (1u << i)) verts.push_back(i);
    int k = verts.size();
    bool found = false;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
        if (found) return;
        if (cov == mask) { found = true; return; }
        if (idx == k) return;
        int v = verts[idx];
        if (!(forb & (1u << v))) {
            dfs(idx + 1, cur | (1u << v), forb | (1u << v) | D.out[v] | D.in[v], cov | (1u << v) | (D.out[v] & mask));
        }
        dfs(idx + 1, cur, forb, cov);
    };
    dfs(0, 0, 0, 0);
    return found;
}

bool has_disjoint_qks(const Digraph& D, bool require_strong_p = false) {
    vector<uint32_t> qks;
    uint32_t all_mask = (1u << D.n) - 1;
    enum_qks(D, all_mask, qks);
    int m = qks.size();
    vector<uint32_t> cov1(m);
    if (require_strong_p) {
        for (int i = 0; i < m; i++) {
            uint32_t c = qks[i], x = qks[i];
            while (x) { int v = __builtin_ctz(x); x &= x - 1; c |= D.out[v]; }
            cov1[i] = c;
        }
    }
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if ((qks[i] & qks[j]) == 0) {
                if (!require_strong_p || (cov1[i] | cov1[j]) == all_mask) return true;
            }
        }
    }
    return false;
}

struct T3AResult {
    uint32_t Kk, W;
    int steps;
    bool ok;
};

T3AResult run_thm3A(const Digraph& D, vector<uint32_t> V) {
    int k = V.size();
    int n = D.n;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < k - 1; i++) {
            uint32_t m = V[i];
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((D.in[v] & V[k - 1]) == 0) {
                    V[i] &= ~(1u << v);
                    V[k - 1] |= (1u << v);
                    changed = true;
                }
            }
        }
    }
    int steps = 0;
    while (true) {
        uint32_t U = 0;
        for (int i = 0; i < k - 1; i++) U |= V[i];
        uint32_t Kk = dag_out_kernel(D, V[k - 1]);
        uint32_t U_out = U, m = U;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; U_out |= D.out[v]; }
        uint32_t X = V[k - 1] & ~U_out;
        uint32_t srcX = 0; m = X;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & X) == 0) srcX |= (1u << v);
        }
        uint32_t P = Kk & srcX;
        if (P == 0) {
            uint32_t W = U | (X & ~Kk);
            return {Kk, W, steps, true};
        }
        uint32_t cum = V[k - 1];
        vector<uint32_t> S(k - 1, 0);
        for (int i = 0; i < k - 1; i++) {
            uint32_t mi = V[i];
            while (mi) {
                int v = __builtin_ctz(mi); mi &= mi - 1;
                if (((D.in[v] & cum) & ~P) == 0) S[i] |= (1u << v);
            }
            cum |= S[i];
        }
        uint32_t allS = 0;
        for (int i = 0; i < k - 1; i++) {
            V[i] &= ~S[i];
            allS |= S[i];
        }
        V[0] |= P;
        V[k - 1] = (V[k - 1] & ~P) | allS;
        steps++;
        if (steps > n + 2) return {0, 0, steps, false};
    }
}

Digraph rand_3dic(int n, mt19937& rng, double p_in, double p_cross, bool V2_indep, vector<uint32_t>& V) {
    Digraph D(n);
    V.assign(3, 0);
    vector<int> col(n);
    for (int i = 0; i < n; i++) {
        col[i] = i % 3;
        if (i >= 3) col[i] = rng() % 3;
        V[col[i]] |= (1u << i);
    }
    uniform_real_distribution<double> uni(0.0, 1.0);
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            if (i == j) continue;
            if (col[i] == col[j]) {
                if (col[i] == 2 && V2_indep) continue;
                if (i < j && uni(rng) < p_in) D.add(i, j);
            } else {
                if (uni(rng) < p_cross) D.add(i, j);
            }
        }
    }
    for (int v = 0; v < n; v++) {
        if (D.in[v] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; u++) if (col[u] != col[v]) cands.push_back(u);
            if (!cands.empty()) D.add(cands[rng() % cands.size()], v);
        }
    }
    return D;
}

int main() {
    mt19937 rng(42);
    int d2_fails = 0, sp_12_fails = 0, d2_12_fails = 0;
    int rot3_all_bad = 0, rot3_all_bigK = 0;
    int total_3dic = 0, total_12dic = 0;

    for (int trial = 0; trial < 20000; trial++) {
        int n = 6 + (rng() % 8);
        double p_in = 0.2 + 0.5 * (rng() % 100) / 100.0;
        double p_cross = 0.1 + 0.35 * (rng() % 100) / 100.0;
        vector<uint32_t> V;
        Digraph D = rand_3dic(n, rng, p_in, p_cross, false, V);
        if (!D.is_sf()) continue;
        total_3dic++;

        bool all_big = true, all_bad = true;
        for (int rot = 0; rot < 3; rot++) {
            vector<uint32_t> Vr = {V[(rot+1)%3], V[(rot+2)%3], V[rot]};
            auto res = run_thm3A(D, Vr);
            if (!res.ok) { cout << "THM 3.A FAILED!\n"; return 1; }
            int szK = __builtin_popcount(res.Kk);
            if (2 * szK <= n) {
                all_big = false;
                all_bad = false;
            } else if (has_kernel(D, res.W)) {
                all_bad = false;
            }
        }
        if (all_big) rot3_all_bigK++;
        if (all_bad) {
            rot3_all_bad++;
            if (rot3_all_bad <= 2) {
                cout << "FOUND 3-ROTATION ALL-BAD WITNESS! n=" << n << "\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << " (c=" << ((V[0]&(1u<<i))?0:((V[1]&(1u<<i))?1:2)) << ") ->";
                    for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
            }
        }

        if (n <= 11 && trial < 8000) {
            if (!has_disjoint_qks(D, false)) {
                d2_fails++;
                cout << "FOUND D2 FAIL IN 3-DIC! n=" << n << "\n";
            }
        }
    }

    for (int trial = 0; trial < 15000; trial++) {
        int n = 6 + (rng() % 6);
        double p_in = 0.2 + 0.5 * (rng() % 100) / 100.0;
        double p_cross = 0.1 + 0.35 * (rng() % 100) / 100.0;
        vector<uint32_t> V;
        Digraph D = rand_3dic(n, rng, p_in, p_cross, true, V);
        if (!D.is_sf()) continue;
        total_12dic++;
        if (!has_disjoint_qks(D, true)) {
            sp_12_fails++;
            if (sp_12_fails <= 2) {
                cout << "FOUND (1,2)-DIC STRONG-P FAIL! n=" << n << "\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << " (c=" << ((V[0]&(1u<<i))?0:((V[1]&(1u<<i))?1:2)) << ") ->";
                    for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
            }
        }
        if (!has_disjoint_qks(D, false)) {
            d2_12_fails++;
            cout << "FOUND (1,2)-DIC D2 FAIL! n=" << n << "\n";
        }
    }

    cout << "Summary:\n";
    cout << "  total_3dic=" << total_3dic << " rot3_all_bigK=" << rot3_all_bigK << " rot3_all_bad=" << rot3_all_bad << " d2_fails=" << d2_fails << "\n";
    cout << "  total_12dic=" << total_12dic << " sp_12_fails=" << sp_12_fails << " d2_12_fails=" << d2_12_fails << "\n";
    return 0;
}
