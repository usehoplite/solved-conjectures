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
        uint32_t c2 = nplus_closed(c1);
        return c2 == ((1u << n) - 1u);
    }
    bool is_kernel(uint32_t S) const {
        if (!is_indep(S)) return false;
        return nplus_closed(S) == ((1u << n) - 1u);
    }
};

void enum_qks(const Digraph& D, vector<uint32_t>& qks) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; ++i) adj[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t avail) {
        if (avail == 0) {
            uint32_t c1 = D.nplus_closed(cur);
            if (D.nplus_closed(c1) == full) qks.push_back(cur);
            return;
        }
        int u = __builtin_ctz(avail);
        uint32_t next_avail = avail & ~(1u << u);
        dfs(cur, next_avail);
        dfs(cur | (1u << u), next_avail & ~adj[u]);
    };
    dfs(0, full);
}

pair<uint32_t, uint32_t> find_strong_p(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks(D, qks);
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> np(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) np[i] = D.nplus_closed(qks[i]);
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == full) {
                return {qks[i], qks[j]};
            }
        }
    }
    return {0, 0};
}

int main() {
    mt19937 rng(2302026);

    // Test 1: 18v 2-in-reg K_{3,3} with NO sinks in K
    {
        Digraph D(18);
        D.add_arc(0,1); D.add_arc(1,2); D.add_arc(2,0);
        D.add_arc(3,4); D.add_arc(4,5); D.add_arc(5,3);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) {
                int q = 6 + 3*i + j;
                D.add_arc(i, q);
                D.add_arc(3+j, q);
            }
        for (int v = 0; v < 6; ++v) D.add_arc(6+v, v);
        D.add_arc(0, 15); D.add_arc(12, 15);
        D.add_arc(0, 16); D.add_arc(13, 16);
        D.add_arc(0, 17); D.add_arc(14, 17);

        uint32_t K = 0;
        for (int q = 6; q <= 14; ++q) K |= (1u << q);
        bool ok_2in = true;
        for (int v = 0; v < 18; ++v) if (__builtin_popcount(D.in[v]) != 2) ok_2in = false;
        cout << "[Test 1: 18v 2-in-reg K_{3,3} with NO sinks in K] 2-in-reg=" << ok_2in
             << " K_is_kernel=" << D.is_kernel(K) << "\n";
        vector<uint32_t> qks;
        enum_qks(D, qks);
        int fixed_K_mates = 0;
        for (uint32_t q : qks) if ((q & K) == 0) fixed_K_mates++;
        cout << "  Total QKs=" << qks.size() << ", fixed-K mates=" << fixed_K_mates << "\n";
        auto sp = find_strong_p(D);
        cout << "  Strong-P found: (" << sp.first << ", " << sp.second << ")\n";
        if (sp.first) {
            cout << "    Q0 = {";
            for (int i = 0; i < 18; ++i) if (sp.first & (1u << i)) cout << i << ",";
            cout << "} Q1 = {";
            for (int i = 0; i < 18; ++i) if (sp.second & (1u << i)) cout << i << ",";
            cout << "}\n";
        }
    }

    // Test 2: 5000 random 12v TWO fully 1-blocked C3's
    {
        int n = 12;
        int fails = 0, total = 5000;
        for (int t = 0; t < total; ++t) {
            Digraph D(n);
            D.add_arc(0,1); D.add_arc(1,2); D.add_arc(2,0);
            D.add_arc(3,4); D.add_arc(4,5); D.add_arc(5,3);
            for (int v = 0; v < 6; ++v) D.add_arc(v, 6+v);
            for (int v = 0; v < 6; ++v) {
                int q = 6 + (rng() % 6);
                D.add_arc(q, v);
            }
            auto sp = find_strong_p(D);
            if (sp.first == 0 && sp.second == 0) fails++;
        }
        cout << "[Test 2: 5000 random 12v TWO fully 1-blocked C3's] Strong-P fails=" << fails << "/" << total << "\n";
    }

    // Test 3: 5000 multi-C3 fully 1-blocked + extra K
    {
        int fails = 0, total = 5000, tested = 0;
        for (int t = 0; t < total; ++t) {
            int r = 2 + (rng() % 2);
            int mH = 3 * r;
            int mK = mH + (rng() % 4);
            int n = mH + mK;
            if (n > 15) continue;
            tested++;
            Digraph D(n);
            for (int c = 0; c < r; ++c) {
                int b = 3 * c;
                D.add_arc(b, b+1); D.add_arc(b+1, b+2); D.add_arc(b+2, b);
            }
            for (int v = 0; v < mH; ++v) {
                int q = mH + (rng() % mK);
                D.add_arc(q, v);
            }
            for (int v = 0; v < mH; ++v) D.add_arc(v, mH + v);
            for (int q = mH + mH; q < n; ++q) {
                int u1 = rng() % mH;
                int u2 = rng() % mH;
                D.add_arc(u1, q);
                D.add_arc(u2, q);
            }
            auto sp = find_strong_p(D);
            if (sp.first == 0 && sp.second == 0) {
                fails++;
                cout << "  FOUND FAIL at n=" << n << "!\n";
                break;
            }
        }
        cout << "[Test 3: multi-C3 fully 1-blocked + extra K] tested=" << tested << " fails=" << fails << "\n";
    }
    return 0;
}
