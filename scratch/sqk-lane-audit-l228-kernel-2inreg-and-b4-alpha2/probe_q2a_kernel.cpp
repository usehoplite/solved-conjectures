#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_indep(uint32_t S) const {
        uint32_t s = S;
        while (s) {
            int u = __builtin_ctz(s);
            s &= s - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S, s = S;
        while (s) {
            int u = __builtin_ctz(s);
            s &= s - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_qk(uint32_t S) const {
        if (!is_indep(S)) return false;
        uint32_t c1 = nplus_closed(S);
        return nplus_closed(c1) == ((1u << n) - 1u);
    }
    bool is_kernel_of(uint32_t S, uint32_t mask) const {
        if ((S & ~mask) != 0) return false;
        if (!is_indep(S)) return false;
        return (nplus_closed(S) & mask) == mask;
    }
};

void enum_qks(const Digraph& D, vector<uint32_t>& qks) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; ++i) adj[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t avail) {
        if (avail == 0) {
            if (D.nplus_closed(D.nplus_closed(cur)) == full) qks.push_back(cur);
            return;
        }
        int u = __builtin_ctz(avail);
        uint32_t next_avail = avail & ~(1u << u);
        dfs(cur, next_avail);
        dfs(cur | (1u << u), next_avail & ~adj[u]);
    };
    dfs(0, full);
}

bool has_q2a(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks(D, qks);
    uint32_t full = (1u << D.n) - 1u;
    for (uint32_t q1 : qks) {
        uint32_t rem = full & ~q1;
        for (uint32_t q0 : qks) {
            if ((q0 & q1) == 0 && D.is_kernel_of(q0, rem)) return true;
        }
    }
    return false;
}

int main() {
    // 1. D18 (3 C3s + K33, 2-in-reg, 0 sinks)
    {
        Digraph D(18);
        for (int c = 0; c < 3; ++c) {
            int b = 3*c;
            D.add_arc(b, b+1); D.add_arc(b+1, b+2); D.add_arc(b+2, b);
        }
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) {
                int q = 9 + 3*i + j;
                D.add_arc(i, q); D.add_arc(3+j, q);
            }
        for (int v = 0; v < 9; ++v) D.add_arc(9+v, v);
        cout << "D18 has_q2a = " << has_q2a(D) << "\n";
    }

    // 2. Test 1 (18v 2-in-reg with 3 hanging vertices)
    {
        Digraph D(18);
        D.add_arc(0,1); D.add_arc(1,2); D.add_arc(2,0);
        D.add_arc(3,4); D.add_arc(4,5); D.add_arc(5,3);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) {
                int q = 6 + 3*i + j;
                D.add_arc(i, q); D.add_arc(3+j, q);
            }
        for (int v = 0; v < 6; ++v) D.add_arc(6+v, v);
        D.add_arc(0, 15); D.add_arc(12, 15);
        D.add_arc(0, 16); D.add_arc(13, 16);
        D.add_arc(0, 17); D.add_arc(14, 17);
        cout << "T1 has_q2a = " << has_q2a(D) << "\n";
    }

    // 3. 5000 random kernel-admitting Delta^-<=2 SF (n=6..14)
    mt19937 rng(999230);
    int q2a_fails = 0, tested = 0;
    for (int t = 0; t < 5000; ++t) {
        int r = 1 + (rng() % 3);
        int mH = 3 * r + (rng() % 3);
        int mK = 2 + (rng() % 5);
        int n = mH + mK;
        if (n > 14) continue;
        tested++;
        Digraph D(n);
        for (int c = 0; c < r; ++c) {
            int b = 3*c;
            D.add_arc(b, b+1); D.add_arc(b+1, b+2); D.add_arc(b+2, b);
        }
        for (int v = 3*r; v < mH; ++v) {
            if (rng() % 2 == 0) D.add_arc(rng() % v, v);
        }
        for (int v = 0; v < mH; ++v) {
            int q = mH + (rng() % mK);
            D.add_arc(q, v);
            if (D.in[v] == (1u << q) && (rng() % 2 == 0)) D.add_arc(mH + (rng() % mK), v);
        }
        for (int q = mH; q < n; ++q) {
            D.add_arc(rng() % mH, q);
            if (rng() % 2 == 0) D.add_arc(rng() % mH, q);
        }
        if (!has_q2a(D)) q2a_fails++;
    }
    cout << "Random kernel-admitting Delta^-<=2 SF: tested=" << tested << " q2a_fails=" << q2a_fails << "\n";
    return 0;
}
