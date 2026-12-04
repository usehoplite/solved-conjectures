#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; i++) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_alpha2() const {
        for (int i = 0; i < n; i++) {
            uint32_t non_i = ((1u << n) - 1) & ~adj[i] & ~(1u << i);
            uint32_t m = non_i & ~((1u << (i + 1)) - 1);
            while (m) {
                int j = __builtin_ctz(m); m &= m - 1;
                if (non_i & ~adj[j] & ~((1u << (j + 1)) - 1)) return false;
            }
        }
        return true;
    }
    uint32_t Npp_closed(int u) const {
        uint32_t r = out[u] | (1u << u);
        uint32_t o = out[u];
        while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
        return r;
    }
    uint32_t M(int u) const { return ((1u << n) - 1) & ~adj[u] & ~(1u << u); }
};

int count_valid_canon(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t npp[32], npl[32], Mset[32];
    for (int u = 0; u < n; u++) {
        npp[u] = D.Npp_closed(u);
        npl[u] = D.out[u] | (1u << u);
        Mset[u] = D.M(u);
    }
    auto weight = [&](uint32_t mask) {
        double s = 0;
        while (mask) { s += w[__builtin_ctz(mask)]; mask &= mask - 1; }
        return s;
    };
    int valid = 0;
    for (int u = 0; u < n; u++) {
        uint32_t mu = Mset[u];
        if (mu == 0) {
            if (npp[u] == all) valid++;
        } else {
            int best_x = -1, best_cnt = -1;
            double best_wx = -1;
            uint32_t m = mu;
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                uint32_t cov = npl[x] & mu;
                double wx = weight(cov);
                int cnt = __builtin_popcount(cov);
                if (wx > best_wx + 1e-12 || (fabs(wx - best_wx) <= 1e-12 && cnt > best_cnt)) {
                    best_wx = wx; best_cnt = cnt; best_x = x;
                }
            }
            if ((npp[u] | npp[best_x]) == all) valid++;
        }
    }
    return valid;
}

int main() {
    mt19937_64 rng(2026);
    int min_valid = 999;
    int found = 0;
    for (int trial = 0; trial < 300; trial++) {
        int nn = 5 + (trial % 10); // n=5..14
        bool digons = (trial % 2 == 1);
        Digraph D; D.init(nn);
        for (int i = 0; i < nn; i++) for (int j = i + 1; j < nn; j++) {
            int r = rng() % (digons ? 3 : 2);
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
            else { D.add_arc(i, j); D.add_arc(j, i); }
        }
        for (int k = 0; k < nn * 3; k++) {
            int u = rng() % nn, v = rng() % nn;
            if (u == v) continue;
            Digraph D2 = D;
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (D2.is_alpha2()) D = D2;
        }
        vector<double> w(nn);
        double sw = 0;
        for (int i = 0; i < nn; i++) { w[i] = (rng() % 100) + 1; sw += w[i]; }
        for (int i = 0; i < nn; i++) w[i] /= sw;

        int cur = count_valid_canon(D, w);
        for (int step = 0; step < 3000; step++) {
            double temp = 1.5 * pow(0.01, (double)step / 3000.0);
            Digraph D2 = D;
            vector<double> w2 = w;
            if (rng() % 3 == 0) {
                int u = rng() % nn;
                w2[u] = max(1e-4, w2[u] + ((double)(rng() % 2001) / 1000.0 - 1.0) * 0.25);
                double s = 0; for (double x : w2) s += x;
                for (double& x : w2) x /= s;
            } else {
                int u = rng() % nn, v = rng() % nn;
                if (u == v) continue;
                int state = rng() % (digons ? 4 : 3);
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                if (state == 1) D2.add_arc(u, v);
                else if (state == 2) D2.add_arc(v, u);
                else if (state == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
                if (!D2.is_alpha2()) continue;
            }
            int nxt = count_valid_canon(D2, w2);
            if (nxt <= cur || ((double)rng() / rng.max()) < exp((cur - nxt) / temp)) {
                D = D2; w = w2; cur = nxt;
            }
            if (cur < min_valid) min_valid = cur;
            if (cur == 0) {
                found++;
                cout << "FOUND ZERO VALID CANONICAL S_u! n=" << nn << " digons=" << digons << "\n";
                for (int i = 0; i < nn; i++) {
                    cout << "  " << i << " (w=" << fixed << setprecision(5) << w[i] << "):";
                    for (int j = 0; j < nn; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
                break;
            }
        }
        if (found >= 2) break;
    }
    cout << "Done: found_zero=" << found << " min_valid=" << min_valid << "\n";
    return 0;
}
