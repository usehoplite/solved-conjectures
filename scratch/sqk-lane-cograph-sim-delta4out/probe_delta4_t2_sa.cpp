#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool is_sf_sinkfree_delta4(bool ori) const {
        for (int i = 0; i < n; i++) {
            if (in[i] == 0 || out[i] == 0) return false;
            if (__builtin_popcountll(out[i]) > 4) return false;
            if (ori && (out[i] & in[i])) return false;
        }
        return true;
    }
};

struct T2Res { int t1, t2_is, t2_arc, best_all; };

T2Res eval_t2(const Digraph& D) {
    int n = D.n;
    int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
    for (int v = 0; v < n; v++) {
        uint64_t np = (1ULL << v) | D.out[v];
        uint64_t S = 0;
        for (int u = 0; u < n; u++)
            if (!((np >> u) & 1ULL) && (D.in[u] & ~np) == 0) S |= (1ULL << u);
        uint64_t nps = 0, tmp = S;
        while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
        uint64_t U = np | S | nps;
        int a = ((nps >> v) & 1ULL) ? 0 : 1;
        best_t1 = max(best_t1, __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a));
    }
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            bool uv = (D.out[u] >> v) & 1ULL;
            bool vu = (D.out[v] >> u) & 1ULL;
            uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
            uint64_t S = 0;
            for (int w = 0; w < n; w++)
                if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
            uint64_t nps = 0, tmp = S;
            while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
            uint64_t U = np | S | nps;
            int sc = __builtin_popcountll(S), uc = __builtin_popcountll(U);
            if (!uv && !vu) {
                int a = (((nps >> u) & 1ULL) ? 0 : 1) + (((nps >> v) & 1ULL) ? 0 : 1);
                best_t2_is = max(best_t2_is, uc - 2 * (sc + a));
            } else {
                int a = (((nps >> u) & 1ULL) && ((nps >> v) & 1ULL)) ? 0 : 1;
                best_t2_arc = max(best_t2_arc, uc - 2 * (sc + a));
            }
        }
    }
    return {best_t1, best_t2_is, best_t2_arc, max({best_t1, best_t2_is, best_t2_arc})};
}

// Also search for smallest oriented t1 < 0 at Delta^+ <= 4 (n=9..17)
void sa_t1_and_t2(bool ori, int n, int restarts, int steps, bool target_t2, mt19937& rng) {
    int global_min = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        for (int i = 0; i < n; i++) {
            D.add_arc(i, (i + 1) % n);
            int deg = 1 + (rng() % 4); // allow d+=1 leaves!
            int tries = 0;
            while (__builtin_popcountll(D.out[i]) < deg && tries++ < 50) {
                int j = rng() % n;
                if (j == i || ((D.out[i] >> j) & 1ULL)) continue;
                if (ori && ((D.out[j] >> i) & 1ULL)) continue;
                D.add_arc(i, j);
            }
        }
        if (!D.is_sf_sinkfree_delta4(ori)) continue;
        auto cur = eval_t2(D);
        double cur_obj = target_t2 ? (cur.best_all * 100.0 + cur.t1 * 5.0) : (cur.t1 * 100.0 + cur.best_all * 2.0);
        for (int st = 0; st < steps; st++) {
            double temp = 30.0 * pow(0.02, (double)st / steps);
            int u = rng() % n;
            int du = __builtin_popcountll(D.out[u]);
            int op = rng() % 3;
            Digraph D2 = D;
            if (op == 0 && du >= 1) {
                vector<int> outs;
                for (int j = 0; j < n; j++) if ((D.out[u] >> j) & 1ULL) outs.push_back(j);
                int v = outs[rng() % outs.size()];
                int w = rng() % n;
                if (w == u || w == v || ((D.out[u] >> w) & 1ULL)) continue;
                if (ori && ((D.out[w] >> u) & 1ULL)) continue;
                D2.out[u] ^= (1ULL << v) | (1ULL << w);
                D2.in[v] ^= (1ULL << u); D2.in[w] |= (1ULL << u);
            } else if (op == 1 && du < 4) {
                int w = rng() % n;
                if (w == u || ((D.out[u] >> w) & 1ULL)) continue;
                if (ori && ((D.out[w] >> u) & 1ULL)) continue;
                D2.add_arc(u, w);
            } else if (op == 2 && du > 1) {
                vector<int> outs;
                for (int j = 0; j < n; j++) if ((D.out[u] >> j) & 1ULL) outs.push_back(j);
                int v = outs[rng() % outs.size()];
                D2.out[u] ^= (1ULL << v); D2.in[v] ^= (1ULL << u);
            } else continue;
            if (!D2.is_sf_sinkfree_delta4(ori)) continue;
            auto nxt = eval_t2(D2);
            double nxt_obj = target_t2 ? (nxt.best_all * 100.0 + nxt.t1 * 5.0) : (nxt.t1 * 100.0 + nxt.best_all * 2.0);
            if (nxt_obj <= cur_obj || (double)(rng() % 10000) / 10000.0 < exp((cur_obj - nxt_obj) / temp)) {
                D = D2; cur = nxt; cur_obj = nxt_obj;
                int val = target_t2 ? cur.best_all : cur.t1;
                if (val < global_min) { global_min = val; bestD = D; }
            }
        }
    }
    if (bestD.n > 0) {
        auto res = eval_t2(bestD);
        cout << (target_t2 ? "SA_t2" : "SA_t1") << " ori=" << ori << " n=" << n
             << ": t1=" << res.t1 << " t2_is=" << res.t2_is << " t2_arc=" << res.t2_arc
             << " best_all=" << res.best_all << "\n";
        if ((target_t2 && res.best_all < 0) || (!target_t2 && res.t1 < 0)) {
            cout << "  FOUND! out=[";
            for (int i = 0; i < n; i++) cout << bestD.out[i] << (i + 1 < n ? "," : "");
            cout << "]\n";
        }
    }
}

int main() {
    mt19937 rng(31415);
    cout << "=== SA for smallest oriented t1 < 0 at Delta^+ <= 4 ===\n";
    for (int n : {10, 12, 14, 15, 16, 17}) sa_t1_and_t2(true, n, 15, 5000, false, rng);
    cout << "=== SA for t<=2 < 0 at Delta^+ <= 4 ===\n";
    for (int ori : {1, 0}) {
        for (int n : {9, 12, 15, 18, 21, 24}) sa_t1_and_t2(ori == 1, n, 10, 4000, true, rng);
    }
    return 0;
}
