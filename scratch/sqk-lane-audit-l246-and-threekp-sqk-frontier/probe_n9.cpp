#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
};

bool has_out_kernel(const Digraph& D, u64 mask) {
    if (mask == 0) return true;
    vector<int> vs;
    for (u64 m = mask; m; m &= m - 1) vs.push_back(__builtin_ctzll(m));
    int k = vs.size();
    function<bool(int, u64, u64, u64)> dfs = [&](int idx, u64 cur, u64 blocked, u64 cov) -> bool {
        if (cov == mask) return true;
        if (idx == k) return false;
        int v = vs[idx];
        if (!((blocked >> v) & 1))
            if (dfs(idx + 1, cur | (1ULL << v), blocked | D.out[v] | D.in[v] | (1ULL << v), cov | (1ULL << v) | (D.out[v] & mask)))
                return true;
        return dfs(idx + 1, cur, blocked, cov);
    };
    return dfs(0, 0, 0, 0);
}

bool is_okp(const Digraph& D, u64 mask) {
    for (u64 sub = mask; sub; sub = (sub - 1) & mask) {
        if (__builtin_popcountll(sub) < 3) continue;
        bool sf = true;
        for (u64 m = sub; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            if ((D.in[v] & sub) == 0) { sf = false; break; }
        }
        if (!sf) continue;
        if (!has_out_kernel(D, sub)) return false;
    }
    return true;
}

// Check if there exists a 3-subset I (OKP) leaving H=V\I SF with I subset N+(H)
bool has_size3_thm2A(const Digraph& D) {
    int n = D.n; // 9
    u64 all = (1ULL << n) - 1;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++) {
                u64 I = (1ULL << a) | (1ULL << b) | (1ULL << c);
                u64 H = all ^ I;
                bool ok = true;
                for (int v = 0; v < n; v++) if ((D.in[v] & H) == 0) { ok = false; break; }
                if (!ok) continue;
                if (is_okp(D, I)) return true;
            }
    return false;
}

bool is_two_kp(const Digraph& D, u64 mask) {
    int k = __builtin_popcountll(mask);
    if (k <= 6) return true;
    vector<int> vs;
    for (u64 m = mask; m; m &= m - 1) vs.push_back(__builtin_ctzll(m));
    int half = 1 << (k - 1);
    for (int s = 0; s < half; s++) {
        u64 U = 0;
        for (int i = 0; i < k - 1; i++) if ((s >> i) & 1) U |= (1ULL << vs[i]);
        if (is_okp(D, U) && is_okp(D, mask ^ U)) return true;
    }
    return false;
}

bool covered_by_thm2A(const Digraph& D) {
    if (has_size3_thm2A(D)) return true;
    int n = D.n;
    u64 all = (1ULL << n) - 1;
    if (is_two_kp(D, all)) return true;
    for (u64 I = 1; I < (1ULL << n); I++) {
        int sz = __builtin_popcountll(I);
        if (sz == 3 || sz >= n) continue;
        u64 H = all ^ I;
        bool ok = true;
        for (int v = 0; v < n; v++) if ((D.in[v] & H) == 0) { ok = false; break; }
        if (!ok) continue;
        if (!is_okp(D, I)) continue;
        if (is_two_kp(D, H)) return true;
    }
    return false;
}

int main() {
    mt19937_64 rng(20261205);
    int tested = 0, no_sz3 = 0, no_2a = 0;
    // Mix of random sparse, dense, low-indegree, and P7+2
    for (int t = 0; t < 4000; t++) {
        Digraph D(9);
        int mode = t % 4;
        if (mode == 0) {
            // sparse: each vertex gets 1..3 random in-neighbors
            for (int v = 0; v < 9; v++) {
                int d = 1 + (rng() % 3);
                for (int k = 0; k < d; k++) {
                    int u = rng() % 9;
                    if (u != v) D.add_arc(u, v);
                }
            }
        } else if (mode == 1) {
            // random tournament
            for (int u = 0; u < 9; u++)
                for (int v = u + 1; v < 9; v++)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        } else if (mode == 2) {
            // heavy low-indegree: 4..6 vertices have d^-=1 or 2, rest dense
            int low = 3 + (rng() % 5);
            for (int v = 0; v < low; v++) {
                int d = 1 + (rng() % 2);
                for (int k = 0; k < d; k++) {
                    int u = rng() % 9;
                    if (u != v) D.add_arc(u, v);
                }
            }
            for (int v = low; v < 9; v++)
                for (int u = 0; u < 9; u++)
                    if (u != v && (rng() % 2 == 0)) D.add_arc(u, v);
        } else {
            // P7 + 2 vertices with d^- = 1 or 2
            for (int i = 0; i < 7; i++)
                for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
            for (int v : {7, 8}) {
                D.add_arc(rng() % 7, v);
                if (rng() & 1) D.add_arc(rng() % 9, v);
                if (rng() & 1) D.add_arc(v, rng() % 7);
            }
        }
        if (!D.is_sf()) continue;
        tested++;
        if (!has_size3_thm2A(D)) {
            no_sz3++;
            if (!covered_by_thm2A(D)) {
                no_2a++;
                cout << "FOUND n=9 NOT COVERED BY THM 2.A! mode=" << mode << "\n";
            }
        }
    }
    cout << "n=9 SF tested=" << tested << " no_sz3=" << no_sz3 << " no_Thm2A=" << no_2a << "\n";
    return 0;
}
