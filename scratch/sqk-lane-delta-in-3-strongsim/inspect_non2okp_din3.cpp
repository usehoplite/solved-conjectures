#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t src = 0, m = rem;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & rem) == 0) src |= (1u << u); }
            if (!src) return false;
            rem &= ~src;
        }
        return true;
    }
    // Count how many 2-colorings (up to swap) are valid 2-acyclic partitions
    int count_2acyclic() const {
        uint32_t all = (1u << n) - 1u;
        int half = 1 << (n - 1), cnt = 0;
        for (int s = 0; s < half; s++) {
            uint32_t a1 = (s << 1) | 1u, a2 = all ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) cnt++;
        }
        return cnt;
    }
    bool is_2acyclic(uint32_t mask) const {
        if (mask == 0) return true;
        int first = __builtin_ctz(mask);
        uint32_t rest = mask ^ (1u << first);
        for (uint32_t sub = rest; ; sub = (sub - 1) & rest) {
            uint32_t a1 = sub | (1u << first);
            uint32_t a2 = mask ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
            if (sub == 0) break;
        }
        return false;
    }
    void get_all_qks(vector<pair<uint32_t, uint32_t>>& qks, int limit = 50000) const {
        qks.clear();
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t reach2[32], rev2[32];
        memset(rev2, 0, sizeof(rev2));
        for (int i = 0; i < n; i++) {
            uint32_t r = (1u << i) | out[i];
            uint32_t m = out[i];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
            reach2[i] = r;
            uint32_t mm = r;
            while (mm) { int v = __builtin_ctz(mm); mm &= mm - 1; rev2[v] |= (1u << i); }
        }
        function<void(uint32_t, uint32_t, uint32_t)> enum_indep =
            [&](uint32_t Q, uint32_t cov1, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            qks.push_back({Q, cov1});
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                enum_indep(Q | (1u << v), cov1 | (1u << v) | out[v], avail & ~(out[v] | in[v]));
            }
        };
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t Q, uint32_t cov1, uint32_t cov2, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            uint32_t uncov = all & ~cov2;
            if (!uncov) { enum_indep(Q, cov1, avail); return; }
            int best_cnt = 100; uint32_t best_cands = 0, m = uncov;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                uint32_t cands = avail & rev2[u];
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
            }
            uint32_t rem_avail = avail;
            while (best_cands) {
                int v = __builtin_ctz(best_cands); best_cands &= best_cands - 1;
                dfs(Q | (1u << v), cov1 | (1u << v) | out[v], cov2 | reach2[v],
                    rem_avail & ~((1u << v) | out[v] | in[v]));
                rem_avail &= ~(1u << v);
            }
        };
        dfs(0, 0, 0, all);
    }
    int count_2covers(const vector<pair<uint32_t, uint32_t>>& qks) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        int cnt = 0, m = (int)qks.size();
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++)
                if ((qks[i].first & qks[j].first) == 0 && ((qks[i].second | qks[j].second) == all)) cnt++;
        return cnt;
    }
};

// SA to find non-2-acyclic oriented SC Delta^-<=3 digraphs at n=8..13
int main() {
    mt19937 rng(2026);
    cout << "=== SA FOR NON-2-ACYCLIC ORIENTED SC Delta^-<=3 (n=8..13) ===" << endl;
    for (int n = 8; n <= 13; n++) {
        int found = 0, no_2cover = 0, not_plus1 = 0, min_c2 = 1e9;
        int min_2acyc_cnt = 1e9;
        Digraph sample;
        int restarts = (n <= 11 ? 80 : 30);
        int steps = (n <= 11 ? 400 : 200);
        for (int r = 0; r < restarts; r++) {
            Digraph D(n);
            bool init_ok = false;
            for (int tries = 0; tries < 100; tries++) {
                D = Digraph(n);
                vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
                bool okb = true;
                for (int v = 0; v < n; v++) {
                    shuffle(perm.begin(), perm.end(), rng);
                    int deg = 0;
                    for (int u : perm) {
                        if (u == v || D.has_arc(v, u) || D.has_arc(u, v)) continue;
                        D.add_arc(u, v);
                        if (++deg == 3) break;
                    }
                    if (deg < 3) { okb = false; break; }
                }
                if (okb && D.is_sc()) { init_ok = true; break; }
            }
            if (!init_ok) continue;
            int cur = D.count_2acyclic();
            if (cur < min_2acyc_cnt) min_2acyc_cnt = cur;
            for (int s = 0; s < steps && cur > 0; s++) {
                Digraph cand = D;
                int v = rng() % n;
                vector<int> ins;
                uint32_t m = cand.in[v];
                while (m) { ins.push_back(__builtin_ctz(m)); m &= m - 1; }
                int w = ins[rng() % ins.size()];
                int u = rng() % n;
                if (u == v || cand.has_arc(u, v) || cand.has_arc(v, u)) continue;
                cand.del_arc(w, v); cand.add_arc(u, v);
                if (!cand.is_sc()) continue;
                int nc = cand.count_2acyclic();
                if (nc < min_2acyc_cnt) min_2acyc_cnt = nc;
                double temp = max(0.3, 5.0 * (1.0 - (double)s / steps));
                if (nc <= cur || exp((cur - nc) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand; cur = nc;
                }
            }
            if (cur == 0) {
                found++;
                sample = D;
                vector<pair<uint32_t, uint32_t>> qks;
                D.get_all_qks(qks, 30000);
                int c2 = D.count_2covers(qks);
                if (c2 == 0) no_2cover++;
                if (c2 < min_c2) min_c2 = c2;
                // Check if 2-acyclic + 1v
                uint32_t all = (1u << n) - 1u;
                bool p1 = false;
                for (int v = 0; v < n; v++) if (D.is_2acyclic(all ^ (1u << v))) { p1 = true; break; }
                if (!p1) not_plus1++;
            }
        }
        cout << "  n=" << n << ": non2acyc_found=" << found << "/" << restarts
             << " (min_2acyc_colorings=" << min_2acyc_cnt << ")";
        if (found > 0) {
            cout << ", no_2cover=" << no_2cover << ", min_#2covers=" << min_c2
                 << ", not_2acyc+1v=" << not_plus1;
            // Print out-deg sequence of sample
            vector<int> od(n);
            for (int i = 0; i < n; i++) od[i] = __builtin_popcount(sample.out[i]);
            sort(od.begin(), od.end());
            cout << ", sample_outdegs=[";
            for (int i = 0; i < n; i++) cout << od[i] << (i+1<n?",":"");
            cout << "]";
        }
        cout << endl;
    }
    return 0;
}
