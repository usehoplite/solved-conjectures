#include <bits/stdc++.h>
using namespace std;

// Search for ANY digraph G (n = 5..12, oriented or digons) with M-Completion(G) == empty!
struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20];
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
    uint32_t npp_sub(int u, uint32_t sub) const {
        uint32_t o = out[u] & sub;
        uint32_t r = o | (1u << u);
        uint32_t m = o;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= (out[v] & sub); }
        return r;
    }
    int count_mcomp_qks() const {
        uint32_t all = (1u << n) - 1;
        uint32_t npp[20];
        for (int u = 0; u < n; u++) npp[u] = npp_sub(u, all);
        unordered_set<uint32_t> seen;
        for (int u = 0; u < n; u++) {
            uint32_t mu = all & ~adj[u] & ~(1u << u);
            if (mu == 0) {
                if (npp[u] == all) seen.insert(1u << u);
                continue;
            }
            vector<int> verts;
            uint32_t m = mu;
            while (m) { verts.push_back(__builtin_ctz(m)); m &= m - 1; }
            int k = verts.size();
            uint32_t npp_v[20];
            for (int i = 0; i < k; i++) npp_v[i] = npp_sub(verts[i], mu);
            function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
                if (cov == mu) {
                    uint32_t q = cur | (1u << u);
                    uint32_t gcov = npp[u], mm = cur;
                    while (mm) { gcov |= npp[__builtin_ctz(mm)]; mm &= mm - 1; }
                    if (gcov == all) seen.insert(q);
                }
                for (int i = idx; i < k; i++) {
                    int v = verts[i];
                    if (forb & (1u << v)) continue;
                    dfs(i + 1, cur | (1u << v), forb | adj[v] | (1u << v), cov | npp_v[i]);
                }
            };
            dfs(0, 0, 0, 0);
        }
        return (int)seen.size();
    }
};

int main() {
    mt19937_64 rng(424242);
    int min_cnt = 999, found = 0;
    for (int trial = 0; trial < 400; trial++) {
        int n = 5 + (trial % 8); // n = 5..12
        bool digons = (trial % 2 == 1);
        Digraph D; D.init(n);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int r = rng() % (digons ? 4 : 3);
            if (r == 1) D.add_arc(i, j);
            else if (r == 2) D.add_arc(j, i);
            else if (r == 3 && digons) { D.add_arc(i, j); D.add_arc(j, i); }
        }
        int cur = D.count_mcomp_qks();
        for (int step = 0; step < 500; step++) {
            double temp = 1.5 * pow(0.01, (double)step / 500.0);
            Digraph D2 = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            int state = rng() % (digons ? 4 : 3);
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (state == 1) D2.add_arc(u, v);
            else if (state == 2) D2.add_arc(v, u);
            else if (state == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
            int nxt = D2.count_mcomp_qks();
            if (nxt <= cur || ((double)rng() / rng.max()) < exp((cur - nxt) / temp)) {
                D = D2; cur = nxt;
            }
            if (cur < min_cnt) min_cnt = cur;
            if (cur == 0) {
                found++;
                cout << "FOUND EMPTY M-COMPLETION! n=" << n << " digons=" << digons << "\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
                break;
            }
        }
        if (found >= 2) break;
    }
    cout << "Done: found_empty=" << found << " min_mcomp_size=" << min_cnt << "\n";
    return 0;
}
